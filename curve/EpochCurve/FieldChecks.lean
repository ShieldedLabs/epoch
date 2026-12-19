import EpochCurve.ChordAddition
import Epoch.Proofs.Gadgets.FieldChecks

/-!
# A checked point is a point of the curve, or the point at infinity

`checkPointOrInfinity_sound`: where the check's constraints hold, the values hold a point of
the Pallas curve or the point at infinity.
-/

namespace Gadgets.FieldChecks

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Pallas Pallas.Addition

/-- **The check of a point that may be the point at infinity is sound.** -/
theorem checkPointOrInfinity_sound (point : PointValue) :
    Spec (checkPointOrInfinity point) (fun _ env => ∃ P : Point, P.onCurve ∧
      Encodes env point P) :=
  (checkPointOrInfinity_spec point).mono fun _ env ⟨hX, hY, hcurve, hzero⟩ => by
    have hprime : prime = baseModulus := rfl
    rw [hprime] at hX hY hcurve
    by_cases h0 : point.y.value env = 0
    · exact ⟨.identity, trivial, by rw [hzero h0]; exact ZMod.val_zero.symm,
        by rw [h0]; exact ZMod.val_zero.symm⟩
    · have hx : point.x.value env = ((point.x.value env : Nat) : F).val :=
        (ZMod.val_natCast_of_lt hX).symm
      have hy : point.y.value env = ((point.y.value env : Nat) : F).val :=
        (ZMod.val_natCast_of_lt hY).symm
      refine ⟨.affine ((point.x.value env : Nat) : F) ((point.y.value env : Nat) : F), ?_,
        ⟨hx, hy⟩⟩
      have h := congrArg (Nat.cast : Nat → F) (hcurve h0).symm
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add] at h
      exact h

end Gadgets.FieldChecks
