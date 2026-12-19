import EpochCurve.Pallas.ScalarPrime
import EpochCurve.Pallas.OrderTrace
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The order of the Pallas group

The curve's group has as many points as the scalar modulus, a prime: so every point but the
point at infinity has that order.

The statements and proofs follow ShieldedLabs/epoch-joinsplit's `lean/Proofs/Curve/Order.lean`.
-/

namespace Pallas.Group
noncomputable section
private def compressed : G → Option (F × Bool)
  | .zero => none
  | .some x y _ => some (x,decide (y.val % 2 = 1))

private theorem compressed_injective : Function.Injective compressed := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) eqn
  · rfl
  · change none = some _ at eqn
    cases eqn
  · change some _ = none at eqn
    cases eqn
  · change some (x, decide (y.val % 2 = 1)) = some (u, decide (v.val % 2 = 1)) at eqn
    obtain ⟨rfl,parity⟩ := Prod.mk.inj (Option.some.inj eqn)
    have hy := (nonsingular x y).mp h
    have hv := (nonsingular x v).mp k
    change y*y = x*x*x + 5 at hy
    change v*v = x*x*x + 5 at hv
    have squares : y^2 = v^2 := by simpa only [pow_two] using hy.trans hv.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with e | e
    · subst v; rfl
    · have nz := affine_y_ne_zero ((nonsingular x v).mp k)
      have lt := v.val_lt
      have odd : baseModulus % 2 = 1 := by decide
      rw [e,ZMod.neg_val,ite_eq_right nz] at parity
      simp only [decide_eq_decide] at parity
      omega

instance finiteGroup : Finite G := Finite.of_injective compressed compressed_injective

private theorem compressed_size (K : Type) [Fintype K] :
    Nat.card (Option (K × Bool)) = 2*Nat.card K+1 := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
  rw [Nat.mul_comm]

/-- One identity and at most two choices of y per x. Since the scalar modulus
is greater than the base modulus this is strictly below two scalar moduli. -/
theorem card_lt_twice_scalar : Nat.card G < 2*scalarModulus := by
  have bound := Nat.card_le_card_of_injective compressed compressed_injective
  rw [compressed_size F, Nat.card_zmod] at bound
  exact Nat.lt_of_le_of_lt bound (by decide)

/-- The scalar modulus is the cardinality of the entire affine Pallas group. -/
theorem card_eq_scalar : Nat.card G = scalarModulus := by
  let _ : Fact scalarModulus.Prime := ⟨scalarPrime⟩
  obtain ⟨g,nonzero,annihilated⟩ := OrderTrace.exists_annihilated
  have dvd := addOrderOf_dvd_natCard g
  rw [addOrderOf_eq_prime annihilated nonzero] at dvd
  exact Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' dvd card_lt_twice_scalar

/-- In particular, each nonidentity input has full prime order. -/
theorem order_of_nonzero (g : G) (nonzero : g ≠ 0) : addOrderOf g = scalarModulus := by
  have dvd := addOrderOf_dvd_natCard g
  rw [card_eq_scalar] at dvd
  exact (Nat.dvd_prime scalarPrime |>.mp dvd).resolve_left fun one =>
    nonzero (AddMonoid.addOrderOf_eq_one_iff.mp one)

end
end Pallas.Group
