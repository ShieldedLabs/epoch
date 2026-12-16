import Epoch.Check.Circuit
import Epoch.Examples.MerklePath
import Epoch.Tests.TreeVector
import Epoch.Arithmetization.Description

/-!
# Check that the Merkle path system is satisfiable

`lake exe check-merkle-path <depth>` lowers the circuit at depth `n` to its chip system `C`,
and checks, exiting non-zero on any failure:

- that `C` exists, which is what the soundness theorem `Examples.MerklePath.sound` assumes;
- that the circuit has a nested description (`Arithmetization.describe`), which then expands to
  exactly its copy constraints;
- for the leaf and path of the tree test vector (`Epoch/Tests/TreeVector.lean`), cut to depth
  `n`, that the witness the reduction encodes (`assembledWitness`, computed as
  `assembledWords`, which `assembledWords_eq` proves equal), from the private inputs it encodes
  the statement's witness as (`MerklePath.privatesOf`), satisfies `C`, as `System.check` decides,
  on the public input `encodePublic` gives for the specification's root;
- that the same witness does not satisfy `C` on any public input with one word changed, in its
  lowest or highest bit (`checkRejectsChangedPublic`), so every public word is bound.

The second shows `C` is satisfiable, so the soundness theorem is not vacuous, and that the
circuit computes the specification's root on one input. At depth 32 the specification's root is
also checked against the test vector's, which an independent implementation computed.

This program and Lean's compiler are trusted: they run outside the kernel. The witness it checks
is the one `Examples.MerklePath.complete` proves satisfies `C`; soundness holds for every
witness.
-/

open Arithmetization R1CS Examples Transaction

namespace Check

/-- Check the depth-`n` circuit on the test vector cut to depth `n`. -/
def merklePath (n : Nat) : Out Unit := do
  let some C := (MerklePath.circuit n).lower
    | let c := MerklePath.circuit n
      let reasons := c.errors ++
        (if c.privatesHomed then [] else ["a private input lives in no call input"])
      throw s!"the circuit does not lower to a chip system: {reasons}"
  if let .error e := describe (MerklePath.program n) MerklePath.publics then
    fail s!"the circuit has no nested description: {e}"
  let leaf := TreeVector.leaf
  let siblings := TreeVector.siblings.take n
  let position := TreeVector.position % 2 ^ n
  let root := merkleRoot leaf position siblings
  if n = 32 && root != TreeVector.root then
    fail "the specification's root is not the test vector's"
  -- The private inputs, as the reduction encodes the statement's witness (`privatesOf`).
  let w : MerklePath.PathWitness n :=
    { leaf, bits := Vector.ofFn fun l => position.testBit l.val
      sib := Vector.ofFn fun l => siblings[l.val]! }
  let privates := MerklePath.privatesOf w
  let a := assembledAssignment (MerklePath.program n) MerklePath.publics privates fun _ _ => false
  let words := assembledWords (MerklePath.program n) MerklePath.publics C a
  let pub := publicInput C (assembledPublicWords C a)
  if (List.finRange C.publicWords).any fun j => pub j != MerklePath.encodePublic C root j then
    fail "the generated public values are not the specification's root"
  checkWitness C (MerklePath.encodePublic C root) words
  checkRejectsChangedPublic C (MerklePath.encodePublic C root) words

end Check

/-- Checks the Merkle path circuit at the depth its one argument gives, up to 32; exits non-zero on
any failure, and with 2 on bad usage. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: check-merkle-path <depth>"
  let [depthArg] := args | do IO.eprintln usage; return 2
  let some depth := depthArg.toNat? | do IO.eprintln usage; return 2
  if 32 < depth then IO.eprintln "the test vector has depth 32"; return 2
  Check.report (Check.merklePath depth)
