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

/-- `export-bench chain DIR N [inline|private]`, `export-bench signatures DIR COUNT`,
`export-bench nested DIR COUNT`,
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
