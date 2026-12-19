import Epoch.Spec.Orchard
import Epoch.Arithmetization.IR

/-!
# The statement's formulas, with a multiple that can be evaluated

The specification's `Point.multiple` adds a point `n` times, so `keys`, `openNote` and
`openInput` cannot be run on real scalars. These are the same formulas with the multiple by
doubling and adding (`Arithmetization.multiplyPoint`), in the parts that published test vectors
reach: the keys; a note's commitment for a given randomness; a nullifier for a given commitment.

`curve/EpochCurve/FastMultiple.lean` proves each equal to the specification's on points of the
curve, so a test of these is a test of the specification. Nothing here is part of the
specification.
-/

namespace RecoveryJoinSplit

open Pallas

/-- `[n] P`, by doubling and adding. -/
def fastMultiple (P : Point) (n : Nat) : Point :=
  let coordinates := Arithmetization.pointCoordinates P
  Arithmetization.multiplyPoint coordinates.1 coordinates.2 n

/-- `keys`, with `fastMultiple`. -/
def fastKeys (p : Parameters) (sk : Vector Byte 32) : Keys :=
  let ak := fastMultiple p.spendGenerator (scalar (expandSeed sk 0x06))
  let nk := field (expandSeed sk 0x07)
  let external := scalar (expandSeed sk 0x08)
  let internal := scalar (expandSeed (littleEndian 32 external) 0x83
    ((littleEndian 32 (extract ak).val).toList ++ (littleEndian 32 nk.val).toList))
  let h := sinsemillaHash p p.qIvk (bits (extract ak).val 255 ++ bits nk.val 255)
  let ivk := fun r => extract (h.add (fastMultiple p.ivkBlinder r))
  ⟨ak, nk, ivk external, ivk internal⟩

/-- The randomness `openNote` blinds a note's commitment with. -/
def noteRandomness (o : Opening) (pk : Point) (rho : Base) : Nat :=
  scalar (expandSeed o.seed 0x0b (noteFields o pk ++ (littleEndian 32 rho.val).toList ++
    (littleEndian 32 (notePsi o rho).val).toList))

/-- A note's commitment as `openNote` has it, for a given randomness `rcm`. -/
def commitmentWith (p : Parameters) (o : Opening) (pk : Point) (rho : Base) (rcm : Nat) :
    Point :=
  (sinsemillaHash p p.qNote (noteBits o pk rho)).add (fastMultiple p.noteBlinder rcm)

/-- A nullifier as `openInput` has it, for a given commitment and `psi`. -/
def nullifierWith (p : Parameters) (nk rho psi : Base) (commitment : Point) : Base :=
  extract (commitment.add
    (fastMultiple p.nullifierGenerator (scalar (Poseidon.hash nk rho + psi).val)))

end RecoveryJoinSplit
