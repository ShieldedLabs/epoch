import Std.Data.HashMap
import Epoch.Check.Statement
import Epoch.Examples.MerklePath
import Epoch.Tests.TreeVector

/-!
# Check that the Merkle path system is satisfiable

`lake exe check-merkle-path <depth>` lowers the statement at depth `n` to its chip system `C`,
and checks, exiting non-zero on any failure:

- that `C` exists, which is what the soundness theorem `Examples.MerklePath.sound` assumes;
- for the leaf and path of the tree test vector (`Epoch/Tests/TreeVector.lean`), cut to depth
  `n`, that the witness Lean generates (`Arithmetization.Witness.generate`) satisfies `C`, as
  `System.check` decides, on the public input `encodePublic` gives for the specification's root.

The second shows `C` is satisfiable, so the soundness theorem is not vacuous, and that the
circuit computes the specification's root on one input. At depth 32 the specification's root is
also checked against the test vector's, which an independent implementation computed.

This program and Lean's compiler are trusted: they run outside the kernel. Witness generation is
not part of soundness, which holds for every witness.
-/

open Arithmetization R1CS Examples Transaction

namespace Check

/-- The private input `v` is, if it is one, whole. -/
def privateId {w : Nat} (v : Value w) : Out Nat :=
  match v.expr.asWholePrivate with
  | some id => pure id
  | none => throw "a handle is not a private input"

/-- Check the depth-`n` statement on the test vector cut to depth `n`. -/
def merklePath (n : Nat) : Out Unit := do
  let some C := (MerklePath.statement n).lower
    | throw "the statement does not lower to a chip system"
  let leaf := TreeVector.leaf
  let siblings := TreeVector.siblings.take n
  let position := TreeVector.position % 2 ^ n
  let root := merkleRoot leaf position siblings
  if n = 32 && root != TreeVector.root then
    fail "the specification's root is not the test vector's"
  let rootDigest : Digest := Vector.ofFn fun i => root.getD i 0
  -- The private inputs: the leaf's words, and each layer's sibling's words and position bit.
  let h := MerklePath.handles n
  let mut assigned : Array (Nat × UInt64) := #[]
  let leafWords := Blake3.keyWords leaf
  for k in List.finRange 8 do
    assigned := assigned.push (← privateId h.leaf[k], leafWords[k].toNat.toUInt64)
  for l in List.finRange n do
    let sibling := Blake3.keyWords siblings[l.val]!
    for k in List.finRange 8 do
      assigned := assigned.push (← privateId h.path[l].1[k], sibling[k].toNat.toUInt64)
    let bit := if position.testBit l.val then 1 else 0
    assigned := assigned.push (← privateId h.path[l].2, bit)
  let byId : Std.HashMap Nat UInt64 := .ofList assigned.toList
  let privates := fun id => byId[id]?
  let (words, publics) ← match Witness.generate (MerklePath.built n) C privates with
    | .ok r => pure r
    | .error e => throw e
  let pub := publicInput C publics
  if (List.finRange C.publicWords).any fun j => pub j != MerklePath.encodePublic C rootDigest j then
    fail "the generated public values are not the specification's root"
  checkWitness C (MerklePath.encodePublic C rootDigest) words

end Check

def main (args : List String) : IO UInt32 := do
  let usage := "usage: check-merkle-path <depth>"
  let [depthArg] := args | do IO.eprintln usage; return 2
  let some depth := depthArg.toNat? | do IO.eprintln usage; return 2
  if 32 < depth then IO.eprintln "the test vector has depth 32"; return 2
  Check.report (Check.merklePath depth)
