import EpochCurve.Pallas.Field
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# The Pallas group

The specification's complete addition in affine coordinates is the group law of the Pallas
curve: so the sum of two points of the curve is a point of the curve, and addition is commutative
and associative on the curve.

The statements and proofs follow ShieldedLabs/epoch-joinsplit's `lean/Proofs/Curve/Group.lean`.
-/

namespace Pallas.Group

noncomputable section

def curve : WeierstrassCurve.Affine F := ⟨0,0,0,0,5⟩
abbrev G := curve.Point

private theorem delta : curve.Δ ≠ 0 := by decide

theorem nonsingular (x y : F) : curve.Nonsingular x y ↔ (Point.affine x y).onCurve := by
  rw [← curve.equation_iff_nonsingular_of_Δ_ne_zero delta,curve.equation_iff]
  change _ ↔ y*y = x*x*x + 5
  simp [curve,pow_succ]

def forget : G → Point
  | .zero => .identity
  | .some x y _ => .affine x y

def lift : (a : Point) → a.onCurve → G
  | .identity, _ => .zero
  | .affine x y, h => .some x y ((nonsingular x y).mpr h)

@[simp] theorem forget_lift (a : Point) (h : a.onCurve) : forget (lift a h) = a := by
  cases a <;> rfl

theorem forget_onCurve (p : G) : (forget p).onCurve := by
  cases p with
  | zero => trivial
  | some x y h => exact (nonsingular x y).mp h

private def rawSlope (x y u v : F) : F :=
  if x = u then 3*x*x*powInv (2*y) else (v-y)*powInv (u-x)

private theorem slope_eq (x y u v : F) (h : ¬(x = u ∧ y = -v)) :
    rawSlope x y u v = curve.slope x u y v := by
  by_cases hx : x = u
  · have hy : y ≠ curve.negY u v := by
      simpa [curve, WeierstrassCurve.Affine.negY] using (fun hy => h ⟨hx,hy⟩ : y ≠ -v)
    rw [curve.slope_of_Y_ne hx hy]
    simp [rawSlope,hx,powInv_eq,curve,WeierstrassCurve.Affine.negY,div_eq_mul_inv,
      pow_two,two_mul,mul_assoc]
  · rw [curve.slope_of_X_ne hx]
    simp only [rawSlope,hx,ite_false,powInv_eq,← div_eq_mul_inv]
    rw [← neg_sub y v,← neg_sub x u,neg_div_neg_eq]

/-- The full affine formula agrees with Pallas group addition. -/
theorem forget_add (a b : G) : forget (a+b) = (forget a).add (forget b) := by
  cases a with
  | zero => rfl
  | some x y ha =>
    cases b with
    | zero => rfl
    | some u v hb =>
      change forget (.some x y ha + .some u v hb) =
        (if (decide (x = u) && decide (y+v = 0)) then .identity else
          let s := rawSlope x y u v
          let xx := s*s-x-u
          .affine xx (s*(x-xx)-y))
      by_cases h : x = u ∧ y = -v
      · have hy : y = curve.negY u v := by simpa [curve,WeierstrassCurve.Affine.negY] using h.2
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq h.1 hy]
        simp [h.1,h.2,forget]
      · have hv : ¬(x = u ∧ y = curve.negY u v) := by
          simpa [curve,WeierstrassCurve.Affine.negY] using h
        rw [WeierstrassCurve.Affine.Point.add_some hv]
        simp only [Bool.and_eq_true,decide_eq_true_eq,add_eq_zero_iff_eq_neg,h,ite_false,
          forget,slope_eq x y u v h]
        generalize curve.slope x u y v = s
        change Point.affine (curve.addX x u s) (curve.addY x u y s) =
          Point.affine (s*s-x-u : F) (s*(x-(s*s-x-u))-y : F)
        apply congrArg₂ (fun (a b : F) => Point.affine a b)
        all_goals simp [curve,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negY,pow_two]
        ring

theorem add_onCurve (a b : Point) (ha : a.onCurve) (hb : b.onCurve) : (a.add b).onCurve := by
  simpa only [forget_add,forget_lift] using forget_onCurve (lift a ha + lift b hb)

theorem add_comm (a b : Point) (ha : a.onCurve) (hb : b.onCurve) : a.add b = b.add a := by
  simpa only [forget_add,forget_lift] using congrArg forget (_root_.add_comm (lift a ha) (lift b
    hb))

theorem add_assoc (a b c : Point) (ha : a.onCurve) (hb : b.onCurve) (hc : c.onCurve) :
    (a.add b).add c = a.add (b.add c) := by
  simpa only [forget_add,forget_lift] using
    congrArg forget (_root_.add_assoc (lift a ha) (lift b hb) (lift c hc))


end

end Pallas.Group
