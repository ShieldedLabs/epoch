import Epoch.Arithmetization.Log
import Epoch.Arithmetization.Lowering
import Std.Data.HashMap

/-!
# Encoding a witness

What witness generation computes, as definitions a reduction can use: from bits for a program's
private inputs and for the public values it reads (its public inputs), the environment its log
computes call by call (`computedEnv`), the assignment that gives the assembled circuit's invocations
their calls' vectors (`assignmentOf`), and the witness and public input that hold it where
lowering's layout puts each bit (`Circuit.encodeWitness`, `encodePublicBits`).
`Epoch/Proofs/Arithmetization/AssemblyCompleteness.lean` proves that they satisfy the lowered
circuit (`assemble_complete`). These define the witness a reduction encodes, and the check programs
compute it, as words, with each value computed once (`assembledWords`, proved equal by
`assembledWords_eq`).
-/

namespace Arithmetization

open R1CS

/-! ## The computed environment -/

/-- The bits a call with `inputs` passes for its input vector `id`, in `env`. -/
def inputBits (env : Env) (segments : List Segment) (inputs : Values segments) : Nat → Bits :=
  fun id => match ((Segment.flatten segments).zip inputs.terms).find? (·.1.1 == id) with
    | some (_, t) => t.eval env
    | none => fun _ => false

mutual
/-- `env` after entry `e`: a call's vectors are what its chip computes from what it passes. -/
def Entry.compute (env : Env) : Entry → Env
  | .privateInput .. => env
  | .call T k inputs => fun
    | .call k' id =>
      if k' = k then T.chip.compute (inputBits env T.interface.inputs inputs) id
      else env (.call k' id)
    | .privateInput id => env (.privateInput id)
    | .publicValue id => env (.publicValue id)
  | .assertZero _ => env
  | .composite _ entries => Entry.computeAll env entries

/-- `env` after `entries`, in order. -/
def Entry.computeAll (env : Env) : List Entry → Env
  | [] => env
  | e :: es => Entry.computeAll (e.compute env) es
end

/-- The environment of private inputs `privates` and public values `publicValues`, with no calls
yet. A program reads public value `j` as `publicValues j`: a public input, made public as itself,
whose bits the statement gives. -/
def privatesEnv (privates publicValues : Nat → Bits) : Env
  | .privateInput id => privates id
  | .call .. => fun _ => false
  | .publicValue id => publicValues id

/-- The environment witness generation computes for program `program` from private inputs
`privates` and public values `publicValues`. -/
def computedEnv {α : Type} (program : CircuitM α) (privates publicValues : Nat → Bits) : Env :=
  Entry.computeAll (privatesEnv privates publicValues) (program {}).2.2

/-! ## Computing each value once

Read as programs, the definitions above recompute a value each time one of its bits is read. The
witness is computed instead with each value computed once: a vector's bits below its width, and
below 64, as a word (`Memo`), a chip's expressions in order (`Chip.computeTable`), and a log's
calls in order (`Entry.computeCalls`). The environment they give is `computedEnv`
(`callsEnv_computeCallsAll`). A word holds only the bits below its value's width, since bits above
it are read from further up an operand (a slice of the operand's top reads past 64), where only
the definition, uncomputed, holds them.
-/

/-- A vector's bits with those below `width` and 64 computed once, as a word, and the rest read
from `rest`. The bits a program reads are below its values' widths, so only its word is read. -/
structure Memo where
  /-- The width below which `word` holds the vector's bits. -/
  width : Nat
  /-- The vector's bits below `width` and 64, computed once. -/
  word  : BitVec 64
  /-- The vector's bits, read wherever `word` does not hold them. -/
  rest  : Bits

/-- Bits `f`, their low 64 computed. -/
def Memo.of (f : Bits) : Memo := ⟨64, toWord 64 f, f⟩

/-- The bits a `Memo` holds. -/
def Memo.bits (m : Memo) : Bits := fun i =>
  if i < m.width ∧ i < 64 then m.word.getLsbD i else m.rest i

/-- The bits below `w` and 64 of what source `source` computes (`WitnessSource.compute`) for a
vector of width `w`, a sum computed once rather than once per bit. -/
def WitnessSource.word (val : Nat → Bits) (w : Nat) (input : Bits) : WitnessSource → BitVec 64
  | .sum x y mask => ((toWord w (val x) + toWord w (val y)) ^^^
      ((mask.map fun m => toWord w (val m)).getD 0)).setWidth 64
  | .sumWithCarry x y c =>
    (toWord w (val x) + toWord w (val y) + BitVec.ofNat w (val c 0).toNat).setWidth 64
  | .carryOut x y c width =>
    if ((toWord width (val x)).toNat + (toWord width (val y)).toNat +
      (val c 0).toNat).testBit width then 1 else 0
  | source => toWord 64 fun i => decide (i < w) && source.compute val w input i

/-- Entry `i` of `table`, or `default` past its end. -/
def Memo.lookup (table : Array Memo) (i : Nat) (default : Bits) : Bits :=
  match table[i]? with
  | some m => m.bits
  | none => default

/-- The positions of a list of expressions given in reverse, each computed once from the ones
before it, as `computeRev` gives them, with the sources and widths read from arrays. An entry
holds its bits below its width, a committed vector's or the expression's, as a word; its bits past
those are `computeRev`'s, so that no entry holds the table, which is then extended in place. -/
def computeTableRev (sources : Array WitnessSource) (widths : Array Nat) (inputs : Nat → Bits) :
    List Expression → Array Memo
  | [] => #[]
  | e :: rest =>
    let table := computeTableRev sources widths inputs rest
    let prior := fun j => Memo.lookup table j fun _ => false
    let high := fun i => computeRev sources.toList widths.toList inputs (e :: rest) rest.length i
    match e.op with
    | .committed id => table.push ⟨widths.getD id 0,
        (sources.getD id .input).word prior (widths.getD id 0) (inputs id), high⟩
    | op => table.push ⟨e.width,
        toWord 64 (fun i => decide (i < e.width) && op.eval (fun _ _ => false) prior e.width i),
        high⟩

/-- The committed vectors `chip` computes with inputs `inputs`, as `Chip.compute` gives them, each
computed once. Their bits past their words are `Chip.compute`'s, so that none holds the table of
the chip's positions. -/
def Chip.computeTable (chip : Chip) (inputs : Nat → Bits) : Array Memo :=
  let ids := Array.range chip.committedWidths.length
  let given := ids.map fun id => Memo.of (inputs id)
  let input := fun id => Memo.lookup given id (inputs id)
  let sources := chip.witnessSources.toArray
  let widths := chip.committedWidths.toArray
  let table := computeTableRev sources widths input chip.expressions.reverse
  let prior := fun j => Memo.lookup table j fun _ => false
  ids.map fun id => ⟨widths.getD id 0,
    (sources.getD id .input).word prior (widths.getD id 0) (input id), chip.compute inputs id⟩

/-- The environment of private inputs `privates`, public values `publicValues` and calls `calls`:
call `k`'s vectors are its table's, or past it its function's. -/
def callsEnv (privates publicValues : Nat → Bits) (calls : Array (Array Memo × (Nat → Bits))) :
    Env
  | .privateInput id => privates id
  | .call k id => match calls[k]? with
    | some (table, f) => Memo.lookup table id (f id)
    | none => fun _ => false
  | .publicValue id => publicValues id

mutual
/-- `calls` after entry `e`, with private inputs `privates` and public values `publicValues`: a
call adds its chip's computed vectors. -/
def Entry.computeCalls (privates publicValues : Nat → Bits)
    (calls : Array (Array Memo × (Nat → Bits))) : Entry → Array (Array Memo × (Nat → Bits))
  | .privateInput .. => calls
  | .call T _ inputs =>
    let given := inputBits (callsEnv privates publicValues calls) T.interface.inputs inputs
    calls.push (T.chip.computeTable given, T.chip.compute given)
  | .assertZero _ => calls
  | .composite _ entries => Entry.computeCallsAll privates publicValues calls entries

/-- `calls` after `entries`, in order. -/
def Entry.computeCallsAll (privates publicValues : Nat → Bits)
    (calls : Array (Array Memo × (Nat → Bits))) : List Entry → Array (Array Memo × (Nat → Bits))
  | [] => calls
  | e :: es =>
    Entry.computeCallsAll privates publicValues (e.computeCalls privates publicValues calls) es
end

/-! ## Encoding an assignment -/

/-- The region and invocation of `C` whose words hold word `u`, the first if any. -/
def ownerOf (C : ChipSystem) (u : Nat) : Option (Nat × Nat) :=
  (List.range C.regions.size).findSome? fun r =>
    match C.regions[r]? with
    | some reg =>
      if reg.wordBase ≤ u ∧ u < reg.wordEnd then some (r, (u - reg.wordBase) / reg.chip.numWords)
      else none
    | none => none

/-- The bit an invocation's column `q` holds under assignment `a`, where its chip's committed
vectors have columns `columns` and widths `widths`: the bit of the vector whose columns hold it, if
any. -/
def columnValue (columns widths : Array Nat) (a : Assignment) (r inv q : Nat) : Bool :=
  ((List.range widths.size).findSome? fun id =>
    if columns.getD id 0 ≤ q ∧ q < columns.getD id 0 + widths.getD id 0 then
      some (a.vec ⟨r, inv, id⟩ (q - columns.getD id 0))
    else none).getD false

/-- The word whose bit `k` is `lane k`, as `pack64` gives it, computed as a number: bit by bit,
from the top, without a word of each width in between. -/
def packWord (lane : Lane → Bool) : Word :=
  BitVec.ofNat 64 ((List.finRange 64).foldr (fun k n => n * 2 + (lane k).toNat) 0)

/-- The witness of `C`, lowered from `S`, holding assignment `a`: each invocation vector's bits at
its columns. A word's chip's columns and widths are read from arrays, computed once per word. -/
def Circuit.encodeWitness (S : Circuit) (C : ChipSystem) (a : Assignment) : Witness C.wordLog :=
  fun u => match ownerOf C u.val with
    | some (r, inv) => match C.regions[r]? with
      | some reg =>
        let chip := (S.regions[r]!).chip
        let columns := chip.columns.toArray
        let widths := chip.committedWidths.toArray
        packWord fun lane => columnValue columns widths a r inv
          ((u.val - reg.wordBase - inv * reg.chip.numWords) * 64 + lane.val)
      | none => pack64 fun _ => false
    | none => pack64 fun _ => false

/-- The public input of `C` holding assignment `a`'s public bits. -/
def encodePublicBits (C : ChipSystem) (a : Assignment) : PublicInput C.publicWords :=
  fun j => pack64 fun i => a.pubBits j i

/-- The assignment of environment `env` to the assembled circuit `F`: each invocation vector holds
its call's bits, except that one a private input lives in holds the private input's, and each
public value holds its term's bits below its width. -/
def assignmentOf (F : CircuitBuilder) (H : Homes) (env : Env) (ts : List Term) : Assignment where
  vec v := match (List.range F.privateInputs.size).find? (fun pid => F.home? pid == some v) with
    | some pid => env (.privateInput pid)
    | none => match H.toList.findIdx? (· == (v.region, v.invocation)) with
      | some k => env (.call k v.committed)
      | none => fun _ => false
  pubBits j := fun i => match ts[j]? with
    | some t => decide (i < t.width) && t.eval env i
    | none => false

/-- The witness of a program's lowered circuit, from private inputs `privates` and public values
`publicValues`: the environment witness generation computes, as the assembled circuit's
assignment, encoded. -/
def assembledWitness {α : Type} (program : CircuitM α) (publics : α → List Term)
    (C : R1CS.ChipSystem) (privates publicValues : Nat → Bits) : R1CS.Witness C.wordLog :=
  (assemble program publics).encodeWitness C
    (assignmentOf (assembled program publics).1 (assembled program publics).2
      (computedEnv program privates publicValues) (publics (program {}).1))

/-- The public input of a program's lowered circuit, from private inputs `privates` and public
values `publicValues`: each public term's bits in the environment witness generation computes.
A public input, public value `j` made public as itself, holds `publicValues j` below its width. -/
def assembledPublic {α : Type} (program : CircuitM α) (publics : α → List Term)
    (C : R1CS.ChipSystem) (privates publicValues : Nat → Bits) : R1CS.PublicInput C.publicWords :=
  encodePublicBits C
    (assignmentOf (assembled program publics).1 (assembled program publics).2
      (computedEnv program privates publicValues) (publics (program {}).1))

/-! ## The witness as words

A witness and a public input are functions of their word positions, and a definition whose value
is a function is compiled as one that takes the position too, so every word read would compute
the environment again. These compute it once, as an assignment, and give every word of the witness
and of the public input from it: what the check programs run. `assembledWords_eq` and
`assembledPublicWords_eq` prove them `assembledWitness` and `assembledPublic`. -/

/-- `assignmentOf`, with the private input and the call each invocation vector holds read from
maps computed once, rather than found by a search at each bit: a private input's vector by its
region, invocation and committed vector, and a call by its region and invocation. Each map keeps
the first private input or call to live there, as the searches find it. -/
def assignmentOfMaps (F : CircuitBuilder) (H : Homes) (env : Env) (ts : List Term) :
    Assignment :=
  let privateHomes : Std.HashMap (Nat × Nat × Nat) Nat :=
    (List.range F.privateInputs.size).foldr (fun pid m =>
      (F.home? pid).elim m fun v => m.insert (v.region, v.invocation, v.committed) pid) ∅
  let callHomes : Std.HashMap (Nat × Nat) Nat :=
    H.toList.zipIdx.foldr (fun home m => m.insert home.1 home.2) ∅
  { vec := fun v => match privateHomes[(v.region, v.invocation, v.committed)]? with
      | some pid => env (.privateInput pid)
      | none => match callHomes[(v.region, v.invocation)]? with
        | some k => env (.call k v.committed)
        | none => fun _ => false
    pubBits := (assignmentOf F H env ts).pubBits }

/-- The assignment of a program's assembled circuit, from private inputs `privates` and public
values `publicValues`, with each value computed once. -/
def assembledAssignment {α : Type} (program : CircuitM α) (publics : α → List Term)
    (privates publicValues : Nat → Bits) : Assignment :=
  let calls := Entry.computeCallsAll privates publicValues #[] (program {}).2.2
  assignmentOfMaps (assembled program publics).1 (assembled program publics).2
    (callsEnv privates publicValues calls) (publics (program {}).1)

/-- The words of the witness holding assignment `a`: of `assembledWitness`, each computed once,
for the assignment `assembledAssignment` computes. -/
def assembledWords {α : Type} (program : CircuitM α) (publics : α → List Term)
    (C : R1CS.ChipSystem) (a : Assignment) : Array R1CS.Word :=
  Array.ofFn ((assemble program publics).encodeWitness C a)

/-- The words of the public input holding assignment `a`: of `assembledPublic`, for the
assignment `assembledAssignment` computes. -/
def assembledPublicWords (C : R1CS.ChipSystem) (a : Assignment) : Array R1CS.Word :=
  Array.ofFn (encodePublicBits C a)

end Arithmetization
