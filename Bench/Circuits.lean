import Epoch.Check.Export
import Epoch.Gadgets.Route
import Epoch.Examples.ValueBalance
import Epoch.Examples.Chains

/-!
# Circuits measured against the reference prover

Circuits with no relation and no theorem: they are here to measure what the builder emits
against ShieldedLabs/epoch-joinsplit's own circuits, and to run the exporter on more shapes than
the examples have. They are outside the `Epoch` library, which holds only what is proved or is
part of what a proof is about.

`lake exe export-bench chain DIR N [inline|private]` writes a chain of `N` BLAKE3 compressions,
as calls of the compression chip, inline, or with a private block of each call's own in the
chip's columns. `export-bench mix DIR node|swapchip|onechip COMPRESSIONS PATHS DEPTH [ACTIONS]`
writes a circuit shaped like a transaction, and `export-bench signatures DIR COUNT` the chains
example `COUNT` times in one circuit, which is large enough for the reference prover where the
example alone is not; `export-bench nested DIR COUNT` writes chips that call chips. Each is
written as `Check.Export.writeCircuit`
writes the examples.
-/

open Arithmetization R1CS

namespace Bench

/-! ## Chains of compressions -/

/-- A chain of `n` compressions of one private block, from a private chaining value, whose last
chaining value is public. `asChip` calls the compression chip; otherwise each compression is
written inline, in the program's own frame. -/
def chain (n : Nat) (asChip : Bool) (publics : Vector (Value 64) 4) : CircuitM Unit := do
  let cv ← privateInputs 8 32
  let block ← privateInputs 16 32
  let step := fun (cv : Vector (Value 32) 8) =>
    let inputs : Gadgets.Blake3.Inputs :=
      (cv, block, Value.constant 64 0, Value.constant 32 64, Value.constant 32 0)
    if asChip then call Gadgets.Blake3.compression inputs else Gadgets.Blake3.compress inputs
  let out ← (List.range n).foldlM (fun cv _ => step cv) cv
  Gadgets.assertPublicWords out publics

/-- The chaining value after `n` compressions, by the specification. -/
def expected (n : Nat) (cv : Vector Blake3.Word 8) (block : Vector Blake3.Word 16) :
    Vector Blake3.Word 8 :=
  (List.range n).foldl (fun cv _ => Blake3.chainingValue cv block 0 64 0) cv

/-- Compiles the chain, computes its witness and writes both. -/
def runChain (dir : System.FilePath) (n : Nat) (asChip : Bool) : IO UInt32 := do
  let cv : Vector Blake3.Word 8 := Vector.ofFn fun i => BitVec.ofNat 32 (0x9E3779B9 * (i.val + 1))
  let block : Vector Blake3.Word 16 :=
    Vector.ofFn fun i => BitVec.ofNat 32 (0x85EBCA6B * (i.val + 3))
  Check.Export.writeCircuit dir "chain" (Circuit.of 4 (chain n asChip))
    (Check.publicWords ((expected n cv block).toList.map (·.toNat)))
    (cv.toList.map (·.toNat) ++ block.toList.map (·.toNat))

/-- A chain of `n` calls of the compression chip from a private chaining value, each with a
private block of its own that lives in the chip's columns (`callWhere`), whose last chaining
value is public. -/
def privateChain (n : Nat) (publics : Vector (Value 64) 4) : CircuitM Unit := do
  let cv ← privateInputs 8 32
  let out ← (List.range n).foldlM (fun cv _ => do
    let (_, out) ← callWhere Gadgets.Blake3.compression fun own =>
      (cv, own.2.1, Value.constant 64 0, Value.constant 32 64, Value.constant 32 0)
    return out) cv
  Gadgets.assertPublicWords out publics

/-- `privateChain n` to test with: the circuit, and its public and private inputs, the last
chaining value by the specification, and the first chaining value then each call's block. -/
def privateChainCase (n : Nat) : Circuit × Array Nat × List Nat :=
  let cv : Vector Blake3.Word 8 := Vector.ofFn fun i => BitVec.ofNat 32 (0x9E3779B9 * (i.val + 1))
  let block (call : Nat) : Vector Blake3.Word 16 :=
    Vector.ofFn fun i => BitVec.ofNat 32 (0x85EBCA6B * (i.val + 3) + 0x27D4EB2F * call)
  let last := (List.range n).foldl (fun cv call => Blake3.chainingValue cv (block call) 0 64 0) cv
  (Circuit.of 4 (privateChain n), Check.publicWords (last.toList.map (·.toNat)),
    cv.toList.map (·.toNat) ++ (List.range n).flatMap fun call => (block call).toList.map (·.toNat))

/-! ## A circuit shaped like a transaction

Compressions and Merkle paths in one circuit, in the proportions of the transaction: a layout
that is fastest in a circuit of Merkle paths alone need not be fastest here, because each
distinct chip of a compression's size has a cost of its own in the prover, whatever its number
of calls. Three placements of the conditional swap are compared. -/

namespace Mix

open Gadgets Gadgets.Blake3

/-- The inputs of a compression with a swap of its block's halves built in. -/
abbrev SwapCompressInputs :=
  Vector (Value 32) 8 × Vector (Value 32) 8 × Vector (Value 32) 8 × Value 64 × Value 32 ×
    Value 32 × Value 1

/-- One chip for every compression: it swaps the halves of its block if its bit is set. -/
def swapCompress : Template SwapCompressInputs (Vector (Value 32) 8) :=
  Template.of "swap and compress" fun (key, x, y, counter, len, flags, bit) => do
    let (left, right) ← swap bit x y
    compress (key, halves left right, counter, len, flags)

/-- One layer of a path, with the swap where `variant` puts it: `node` (the Merkle node chip),
`swapchip` (the switch chip, `Gadgets.switch`, then the compression chip) or `onechip` (`swapCompress`). The sibling
and the bit are private inputs of the chip that swaps. -/
def layer (variant : String) (key child : Vector (Value 32) 8) :
    CircuitM (Vector (Value 32) 8) := do
  let flags := Value.constant 32 nodeFlags
  match variant with
  | "node" =>
    let (_, out) ← merkleStep key child
    return out
  | "onechip" =>
    let (_, out) ← callWhere swapCompress fun (_, _, sibling, _, _, _, bit) =>
      (key, child, sibling, Value.constant 64 0, Value.constant 32 64, flags, bit)
    return out
  | _ =>
    let (_, (left, right)) ← callWhere (switch 8) fun (_, layer) => (child, layer)
    call compression (key, halves left right, Value.constant 64 0, Value.constant 32 64, flags)

/-- `compressions` compressions of one private block in a chain, then `paths` Merkle paths of
depth `depth` from private leaves, then, if `actions` is not zero, the value balance of that
many actions. The last chaining value and each root are public, and then the balance and the
word of flags. -/
def program (variant : String) (compressions paths depth actions : Nat) {n : Nat}
    (publics : Vector (Value 64) n) : CircuitM (List (Vector (Value 32) 8)) := do
  let word (j : Nat) := publics.toArray.getD j (Value.constant 64 0)
  let cv ← privateInputs 8 32
  let block ← privateInputs 16 32
  let last ← (List.range compressions).foldlM (fun cv _ =>
    if variant == "onechip" then
      call swapCompress (cv, Vector.ofFn fun i : Fin 8 => block[i.val],
        Vector.ofFn fun i : Fin 8 => block[i.val + 8], Value.constant 64 0,
        Value.constant 32 64,
        Value.constant 32 0, Value.constant 1 0)
    else call compression (cv, block, Value.constant 64 0, Value.constant 32 64, Value.constant 32 0)) cv
  let roots ← (List.range paths).mapM fun _ => do
    let leaf ← privateInputs 8 32
    (List.range depth).foldlM (fun node l =>
      layer variant (domainKeyValues (_root_.Transaction.nodeDomain l)) node) leaf
  if actions ≠ 0 then
    let _ ← Examples.ValueBalance.program actions
      #v[word (4 * (paths + 1)), word (4 * (paths + 1) + 1)]
  let outs := last :: roots
  let _ ← outs.zipIdx.mapM fun (out, k) =>
    assertPublicWords out (Vector.ofFn fun j : Fin 4 => word (4 * k + j.val))
  return outs

/-- Writes the circuit and a witness of it, from arbitrary private inputs. -/
def run (dir : System.FilePath) (variant : String) (compressions paths depth actions : Nat) :
    IO UInt32 := do
  let n := 4 * (paths + 1) + (if actions = 0 then 0 else 2)
  let prog := program variant compressions paths depth actions (n := n)
  let circuit := Circuit.of n prog
  let outs := ((prog (publicValues n)).run (Circuit.start n)).1
  let many := (List.range (30 * (compressions + paths * (depth + 1) + actions) + 64)).map fun i =>
    (0x9E3779B9 * (i + 1) + 0x85EBCA6B * (i / 7)) % 2 ^ 32
  -- Run the generator once to count the private inputs taken and to read the public values.
  let s := Check.Witness.entries 0 { privates := many } circuit.log
  let privates := many.take (many.length - s.privates.length)
  let publics := outs.flatMap fun out => (Check.publicWords
    (out.toList.map fun word => Check.Witness.eval s 0 word.term)).toList
  -- The balance of the values, which are the last private inputs taken, and both flags.
  let values := privates.drop (privates.length - 2 * actions)
  let side (k : Nat) := (values.zipIdx.filter fun (_, i) => i % 2 == k).foldl (· + ·.1) 0
  let balance := (2 ^ 64 + side 0 - side 1) % 2 ^ 64
  let publics := if actions = 0 then publics else publics ++ [balance, 3]
  Check.Export.writeCircuit dir "mix" circuit publics.toArray privates

end Mix

/-! ## The chains example, many times

The reference prover does not take a circuit of fewer than 4,096 copy checks, and the chains
example has a few hundred. This is its program `count` times, each with public words of its
own, so that the prover runs the example's chips: the tweaked hash with private inputs, the
digit sum and the routing network's switch. -/

/-- The chains example's program `count` times, the `i`th on public words `8 i` to `8 i + 7`. -/
def signatures (count : Nat) (publics : Vector (Value 64) (8 * count)) : CircuitM Unit := do
  for i in List.range count do
    let _ ← Examples.Chains.program (Vector.ofFn fun j : Fin 8 =>
      publics.toArray.getD (8 * i + j.val) (Value.constant 64 0))

/-- Writes `signatures count` and a witness of it: the example's test signature each time. -/
def runSignatures (dir : System.FilePath) (count : Nat) : IO UInt32 := do
  let some (x, w) := Check.chainsCase 0 | do
    IO.eprintln "no counter gives digits of the sum wanted"
    return 1
  let publics := List.ofFn fun j : Fin 8 => (Examples.Chains.encodePublic x j).toNat
  Check.Export.writeCircuit dir "signatures" (Circuit.of (8 * count) (signatures count))
    ((List.replicate count publics).flatten.toArray)
    ((List.replicate count (Examples.Chains.inputNumbers x w)).flatten)

/-! ## Chips that call chips

A chip that calls a chip and returns what it called returns, a caller that uses two calls'
results in rows of its own, and an argument made of two calls' results and a constant. The
examples' chips call none, so this is where a value's way from a called chip to its caller is
run: the caller stores it (`own`), which the reference's generator writes as the call returns
(`Check.Export.returnsOf`). -/

namespace Nested

open Gadgets Gadgets.Blake3

/-- `words`, each stored in the caller's frame if it reads a call's. -/
def owned (words : Vector (Value 32) 8) : CircuitM (Vector (Value 32) 8) :=
  Vector.ofFnM fun i : Fin 8 => own words[i]

/-- One compression of `block` from `cv`. -/
def once (cv : Vector (Value 32) 8) (block : Vector (Value 32) 16) :
    CircuitM (Vector (Value 32) 8) :=
  call compression (cv, block, Value.constant 64 0, Value.constant 32 64, Value.constant 32 0)

/-- A chip that calls a chip twice: two compressions in a chain. It returns the second's
result from its own frame. -/
def twice : Template (Vector (Value 32) 8 × Vector (Value 32) 16) (Vector (Value 32) 8) :=
  Template.of "two compressions" fun (cv, block) => do
    let middle ← once cv block
    owned (← once middle block)

/-- A chip that calls `twice`, a chip that calls a chip, and combines what it returns with its
own input in a row of its own. -/
def outer : Template (Vector (Value 32) 8 × Vector (Value 32) 16) (Vector (Value 32) 8) :=
  Template.of "two compressions, masked" fun (cv, block) => do
    let inner ← owned (← call twice (cv, block))
    Vector.ofFnM fun i : Fin 8 => and inner[i] (cv[i].xor (Value.constant 32 0xFFFF0000))

/-- `count` times: two calls of chips that call chips, the second on the first's result; their
results in rows of the root's own; and a compression from the XOR of the two and a constant.
The last chaining value is public. -/
def program (count : Nat) (publics : Vector (Value 64) 4) : CircuitM (Vector (Value 32) 8) := do
  let cv ← privateInputs 8 32
  let block ← privateInputs 16 32
  let last ← (List.range count).foldlM (fun cv _ => do
    let first ← call twice (cv, block)
    let second ← call outer (first, block)
    let first ← owned first
    let second ← owned second
    let both ← Vector.ofFnM fun i : Fin 8 => and first[i] second[i]
    once (Vector.ofFn fun i : Fin 8 =>
      (first[i].xor second[i]).xor (both[i].xor (Value.constant 32 0x5A5A5A5A))) block) cv
  assertPublicWords last publics
  return last

/-- Writes the circuit and a witness of it, from arbitrary private inputs. -/
def run (dir : System.FilePath) (count : Nat) : IO UInt32 := do
  let circuit := Circuit.of 4 (program count)
  let out := ((program count (publicValues 4)).run (Circuit.start 4)).1
  let privates := (List.range 24).map fun i =>
    (0x9E3779B9 * (i + 1) + 0x85EBCA6B * (i / 7)) % 2 ^ 32
  -- Run the generator once to read the public value.
  let s := Check.Witness.entries 0 { privates } circuit.log
  let publics := Check.publicWords (out.toList.map fun word => Check.Witness.eval s 0 word.term)
  Check.Export.writeCircuit dir "nested" circuit publics privates

end Nested

/-! ## A message of several blocks

The examples hash one block. A message of more is a chain of the same chip's calls, each from
the chaining value before it, with the flags of its place: nothing of the builder is particular
to one block. The public value is checked here, as the circuit is written, to be the
specification's hash of the message (`Blake3.hashWords`). No theorem is about this circuit. -/

namespace Blocks

open Gadgets Gadgets.Blake3

/-- The flags of block `j` of `count`, in one chunk that is the whole message. -/
def flags (count j : Nat) : Nat :=
  (if j = 0 then 1 else 0) + (if j + 1 = count then 2 + 8 else 0)

/-- The hash of a private message of `count` whole blocks, at most 16: a compression for each
block. The hash is public. -/
def program (count : Nat) (publics : Vector (Value 64) 4) : CircuitM (Vector (Value 32) 8) := do
  let blocks ← (List.range count).mapM fun _ => privateInputs 16 32
  let start : Vector (Value 32) 8 := Vector.ofFn fun i => Value.constant 32 (_root_.Blake3.IV[i]).toNat
  let last ← blocks.zipIdx.foldlM (fun cv (block, j) =>
    call compression (cv, block, Value.constant 64 0, Value.constant 32 64,
      Value.constant 32 (flags count j))) start
  assertPublicWords last publics
  return last

/-- Writes the circuit and a witness of it, from an arbitrary message, if the hash the circuit
computes is the specification's. -/
def run (dir : System.FilePath) (count : Nat) : IO UInt32 := do
  let circuit := Circuit.of 4 (program count)
  let out := ((program count (publicValues 4)).run (Circuit.start 4)).1
  let privates := (List.range (16 * count)).map fun i =>
    (0x9E3779B9 * (i + 1) + 0x85EBCA6B * (i / 7)) % 2 ^ 32
  let s := Check.Witness.entries 0 { privates } circuit.log
  let hash := out.toList.map fun word => Check.Witness.eval s 0 word.term
  let wanted := (_root_.Blake3.hashWords _root_.Blake3.IV 0
    (privates.map (BitVec.ofNat 32)) (64 * count)).toList.map (·.toNat)
  if hash != wanted then
    IO.eprintln s!"the circuit's hash is not the specification's: {hash}, {wanted}"
    return 1
  IO.println s!"the hash of {64 * count} bytes is the specification's"
  Check.Export.writeCircuit dir "blocks" circuit (Check.publicWords hash) privates

end Blocks

/-! ## A routing network of `n log n` switches

The chains example routes with a triangle, whose switches are quadratic in the items; the
transaction routes more items than that allows. `Gadgets.route` takes any network, and what is
proved of routing that soundness uses is proved of any network. So another network is a list
of switches and the settings that route with it: here a Beneš network on `2 ^ k` positions, of
`(2 k - 1) 2 ^ (k - 1)` switches, with settings found by the usual walk around the cycles. What
this does not have is the proof that the walk's settings route every order, which completeness
needs: the settings are checked here, as the circuit is written, to make the order wanted. -/

namespace Benes

open Gadgets Gadgets.Blake3

/-- The Beneš network on the `2 ^ k` positions from `base`: a switch of each position of the
lower half with its place in the upper, the network on each half, and those switches again;
on two positions, one switch. -/
def switches : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | 1, base => [(base, base + 1)]
  | k + 2, base =>
    let h := 2 ^ (k + 1)
    let column := (List.range h).map fun i => (base + i, base + h + i)
    column ++ switches (k + 1) base ++ switches (k + 1) (base + h) ++ column

/-- The network on `2 ^ k` positions, as `route` takes it. -/
def network (k : Nat) : Network (2 ^ k) :=
  (switches k 0).filterMap fun (a, b) =>
    if h : a < 2 ^ k ∧ b < 2 ^ k then some (⟨a, h.1⟩, ⟨b, h.2⟩) else none

/-- Which half each position's item crosses by, for `source`, the position each place's item
comes from: `true` is the upper. The two items of a first switch cross by different halves, and
so do the two a last switch takes: a walk around each cycle of those pairs gives the halves. -/
def halves (h : Nat) (source : Array Nat) : Array Bool := Id.run do
  let n := 2 * h
  let mut place := Array.replicate n 0
  for (s, p) in source.zipIdx do place := place.set! s p
  let mut upper : Array (Option Bool) := Array.replicate n none
  for start in [0:n] do
    let mut a := start
    for _ in [0:n] do
      if (upper.getD a none).isNone then
        let pair := (a + h) % n
        upper := (upper.set! a (some false)).set! pair (some true)
        -- The item beside the pair's, at the last switch, crosses by the lower half.
        a := source.getD ((place.getD pair 0 + h) % n) 0
  return upper.map (·.getD false)

/-- The settings with which the network on `2 ^ k` positions puts at each place the item from
the position `source` gives, in the order of `switches`. -/
def settings : Nat → Array Nat → List Bool
  | 0, _ => []
  | 1, source => [source.getD 0 0 == 1]
  | k + 2, source =>
    let h := 2 ^ (k + 1)
    let upper := halves h source
    let through (half : Bool) := (Array.range h).map fun p =>
      (if upper.getD (source.getD p 0) false == half then source.getD p 0
        else source.getD (p + h) 0) % h
    ((List.range h).map fun i => upper.getD i false) ++ settings (k + 1) (through false) ++
      settings (k + 1) (through true) ++ (List.range h).map fun p => upper.getD (source.getD p 0) false

/-- An order of `n` positions to test with: the position each place's item comes from. -/
def order (n : Nat) : Array Nat := Id.run do
  let mut source := Array.range n
  for i in [0:n] do
    let j := i + (0x9E3779B9 * (i + 1) / 16) % (n - i)
    let (x, y) := (source.getD i 0, source.getD j 0)
    source := (source.set! i y).set! j x
  return source

/-- Routes `items` through `net` with the switches' rows in this frame, as the reference writes
a swap: with `keep` the right result of each is committed, and otherwise it is left the form
`x ⊕ y ⊕ left`. -/
def inlineRoute {n w : Nat} (keep : Bool) :
    Network n → List (Value 1) → Vector (Vector (Value 32) w) n →
      CircuitM (Vector (Vector (Value 32) w) n)
  | (i, j) :: net, bit :: bits, items => do
    let (left, right) ← swap bit items[i] items[j]
    let right ← if keep then Vector.ofFnM fun t : Fin w => materialize right[t] else pure right
    inlineRoute keep net bits ((items.set i left).set j right)
  | _, _, items => pure items

/-- The whole network on `2 ^ k` items of `w` words as one chip: its inputs are the items and
the settings. -/
def networkChip (k w : Nat) (keep : Bool) :
    Template (Vector (Vector (Value 32) w) (2 ^ k) × Vector (Value 1) (network k).length)
      (Vector (Vector (Value 32) w) (2 ^ k)) :=
  Template.of s!"network {k} {w} {keep}" fun (items, bits) =>
    inlineRoute keep (network k) bits.toList items

/-- `2 ^ k` private items of `w` words, routed through the network `layers` times, each
asserted to be the private item wanted at its place. A hash of the first routed is public.
`layout` is `switch`, a chip for each switch; `network`, one chip for each layer with right
results left as forms; or `kept`, the same with them committed. -/
def program (k w layers : Nat) (layout : String) (publics : Vector (Value 64) 4) :
    CircuitM (Vector (Value 32) 8) := do
  let items ← Vector.ofFnM fun _ : Fin (2 ^ k) => privateInputs w 32
  let wanted ← Vector.ofFnM fun _ : Fin (2 ^ k) => privateInputs w 32
  let routed ← (List.range layers).foldlM (fun items _ =>
    if layout == "switch" then route (network k) items
    else do
      let (_, out) ← callWhere (networkChip k w (layout == "kept")) fun (_, bits) => (items, bits)
      -- The exporter writes a call's value read by another call only once it is stored.
      Vector.ofFnM fun i : Fin (2 ^ k) => Vector.ofFnM fun j : Fin w => own out[i][j]) items
  let _ ← Vector.ofFnM fun i : Fin (2 ^ k) => Vector.ofFnM fun j : Fin w =>
    assertEqual routed[i][j] wanted[i][j]
  let block : Vector (Value 32) 16 := Vector.ofFn fun i =>
    ((routed.toList.getD (i.val / w) (Vector.replicate w (Value.constant 32 0))).toList.getD
      (i.val % w) (Value.constant 32 0))
  let start : Vector (Value 32) 8 := Vector.ofFn fun i => Value.constant 32 (_root_.Blake3.IV[i]).toNat
  let hash ← call compression
    (start, block, Value.constant 64 0, Value.constant 32 64, Value.constant 32 11)
  assertPublicWords hash publics
  return hash

/-- Writes the circuit and a witness of it, for an arbitrary order made and then undone
`layers / 2` times, if the settings found make that order. -/
def run (dir : System.FilePath) (k w layers : Nat) (layout : String) : IO UInt32 := do
  let n := 2 ^ k
  let source := order n
  let back := Id.run do
    let mut place := Array.replicate n 0
    for (s, p) in source.zipIdx do place := place.set! s p
    return place
  let bits := settings k source
  let places : Vector Nat (2 ^ k) := Vector.ofFn fun i => i.val
  if (Network.apply (network k) bits places).toArray != source then
    IO.eprintln "the settings found do not make the order wanted"
    return 1
  IO.println s!"{n} items, {bits.length} switches: the settings make the order wanted"
  let item (i : Nat) := (List.range w).map fun j => (0x9E3779B9 * (w * i + j + 1)) % 2 ^ 32
  let last := if layers % 2 == 1 then source.toList else List.range n
  let set (bits : List Bool) := bits.map fun bit => if bit then 1 else 0
  let privates := (List.range n).flatMap item ++ last.flatMap item ++
    (List.range layers).flatMap fun l => set (if l % 2 == 0 then bits else settings k back)
  let circuit := Circuit.of 4 (program k w layers layout)
  let out := ((program k w layers layout (publicValues 4)).run (Circuit.start 4)).1
  let s := Check.Witness.entries 0 { privates } circuit.log
  let publics := Check.publicWords (out.toList.map fun word => Check.Witness.eval s 0 word.term)
  Check.Export.writeCircuit dir "benes" circuit publics privates

end Benes

/-- `export-bench chain DIR N [inline|private]`, `export-bench signatures DIR COUNT`,
`export-bench nested DIR COUNT`, `export-bench blocks DIR COUNT`, `export-bench benes DIR K [WIDTH LAYERS switch|network|kept]`,
`export-bench mix DIR node|swapchip|onechip COMPRESSIONS PATHS DEPTH [ACTIONS]`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "mix" :: dir :: variant :: compressions :: paths :: depth :: rest =>
    if ["node", "swapchip", "onechip"].contains variant && rest.length ≤ 1 then
      Mix.run dir variant compressions.toNat! paths.toNat! depth.toNat!
        ((rest.head?.bind String.toNat?).getD 0)
    else do IO.eprintln s!"mix: unknown variant {variant}, or too many arguments"; return 2
  | ["signatures", dir, count] => runSignatures dir count.toNat!
  | ["nested", dir, count] => Nested.run dir count.toNat!
  | ["blocks", dir, count] => Blocks.run dir count.toNat!
  | ["benes", dir, k] => Benes.run dir k.toNat! 4 1 "switch"
  | ["benes", dir, k, w, layers, layout] =>
    if ["switch", "network", "kept"].contains layout then
      Benes.run dir k.toNat! w.toNat! layers.toNat! layout
    else do IO.eprintln "the layout is switch, network or kept"; return 2
  | ["chain", dir, n] => runChain dir n.toNat! true
  | ["chain", dir, n, "inline"] => runChain dir n.toNat! false
  | ["chain", dir, n, "private"] =>
    let (circuit, publics, privates) := privateChainCase n.toNat!
    Check.Export.writeCircuit dir "private" circuit publics privates
  | _ => do
    IO.eprintln "usage: export-bench chain DIR N [inline|private] | signatures DIR COUNT | nested DIR COUNT | \
      mix DIR node|swapchip|onechip COMPRESSIONS PATHS DEPTH [ACTIONS]"
    return 2

end Bench
