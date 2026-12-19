import EpochCurve.ChordAddition
import Epoch.Proofs.Gadgets.CurvePoint

/-!
# A checked point is a point of the curve

`checkPoint_sound`: where the check's constraints hold, the values hold a point of the Pallas
curve that is not the point at infinity, and what the check gives out holds the square of its
`x` and its negation's `y`.
-/

namespace Gadgets.CurvePoint

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Pallas Pallas.Addition

/-- **The check of a curve point is sound.** -/
theorem checkPoint_sound (point : PointValue) :
    Spec (checkPoint point) (fun r env => ∃ x y : F, (Point.affine x y).onCurve ∧
      Encodes env point (.affine x y) ∧ Encodes env ⟨point.x, r.negatedY⟩ (.affine x (-y)) ∧
      r.square.value env = (x * x).val) :=
  (checkPoint_spec point).mono fun r env ⟨hX, hY, hcurve, hsquare, hnegated⟩ => by
    have hprime : prime = baseModulus := rfl
    rw [hprime] at hX hY hcurve hsquare hnegated
    have hx : point.x.value env = ((point.x.value env : Nat) : F).val :=
      (ZMod.val_natCast_of_lt hX).symm
    have hy : point.y.value env = ((point.y.value env : Nat) : F).val :=
      (ZMod.val_natCast_of_lt hY).symm
    have hpos : 0 < baseModulus := by decide
    refine ⟨(point.x.value env : Nat), (point.y.value env : Nat), ?_, ⟨hx, hy⟩, ⟨hx, ?_⟩, ?_⟩
    · have h := congrArg (Nat.cast : Nat → F) hcurve
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add] at h
      exact h
    · refine eq_val_of_cast (by rw [hnegated]; exact Nat.mod_lt _ hpos) ?_
      rw [hnegated, cast_sub_mod _ _ hY, Nat.cast_zero, zero_sub]
      rfl
    · refine eq_val_of_cast (by rw [hsquare]; exact Nat.mod_lt _ hpos) ?_
      rw [hsquare, ZMod.natCast_mod, Nat.cast_mul]

end Gadgets.CurvePoint
