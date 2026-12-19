import EpochCurve.Pallas.Endomorphism

/-!
# The four-way check of a scalar multiple

For small integers `a b c d` with `a + b * lambda ≡ k * (c + d * lambda)` modulo the group's
order and `(c, d) ≠ (0, 0)`: `a P + b φ(P) = c Q + d φ(Q)` exactly when `Q = k P` (`fourWay`),
`φ` being the endomorphism. No such `c + d * lambda` is zero modulo the order (`Split.ne_zero`).

The statements and proofs follow ShieldedLabs/epoch-joinsplit's
`lean/Proofs/Curve/ScalarSplit.lean` and
`lean/Circuit/JoinSplit/Group.lean`.
-/

namespace Pallas.Group.Split

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sq_pos (x : Int) (h : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

/-- The norm form of Z[ω] factors through a + bl whenever l² + l + 1 vanishes. -/
theorem norm_factor (a b l : Int) :
    a * a - a * b + b * b = (a + b * l) * (a - b - b * l) + b * b * (l * l + l + 1) := by
  grind

theorem norm_pos (a b : Int) (h : ¬(a = 0 ∧ b = 0)) : 0 < a * a - a * b + b * b := by
  have e : 4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by grind
  have h1 := sq_nonneg (2 * a - b)
  have h2 := sq_nonneg b
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => h ⟨ha, hb⟩
    have := sq_pos a ha
    subst hb
    simp at *
    omega
  · have := sq_pos b hb
    omega

theorem norm_le (a b c : Int) (ha : -c ≤ a ∧ a ≤ c) (hb : -c ≤ b ∧ b ≤ c) :
    a * a - a * b + b * b ≤ 3 * (c * c) := by
  have e1 : (c - a) * (c + a) = c * c - a * a := by grind
  have e2 : (c - b) * (c + b) = c * c - b * b := by grind
  have e3 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by grind
  have h1 := Int.mul_nonneg (by omega : 0 ≤ c - a) (by omega : 0 ≤ c + a)
  have h2 := Int.mul_nonneg (by omega : 0 ≤ c - b) (by omega : 0 ≤ c + b)
  have h3 := sq_nonneg (a + b)
  omega

/-- No nonzero pair in the sub-scalar range maps to zero: q divides the norm
a² - ab + b², which is positive and below q. -/
theorem ne_zero (a b : Int) (ha : -2^65 ≤ a ∧ a ≤ 2^65) (hb : -2^65 ≤ b ∧ b ≤ 2^65)
    (hab : ¬(a = 0 ∧ b = 0)) : (a + b * lambda) % scalarModulus ≠ 0 := by
  intro h
  have hroot : ((scalarModulus : Nat) : Int) ∣ (lambda : Int) * lambda + lambda + 1 :=
    Int.dvd_of_emod_eq_zero (by decide)
  have hdvd : ((scalarModulus : Nat) : Int) ∣ a * a - a * b + b * b := by
    rw [norm_factor a b lambda]
    exact Int.dvd_add (Int.dvd_trans (Int.dvd_of_emod_eq_zero h) (Int.dvd_mul_right _ _))
      (Int.dvd_trans hroot (Int.dvd_mul_left _ _))
  have hpos := norm_pos a b hab
  have hle := norm_le a b (2^65) ha hb
  have hq := Int.le_of_dvd hpos hdvd
  have : (3 : Int) * (2^65 * 2^65) < ((scalarModulus : Nat) : Int) := by decide
  omega

end Pallas.Group.Split

namespace Pallas.Group.ScalarSplit
open Endomorphism
attribute [local irreducible] lambda

theorem smul_congr {a b : Int} (same : a ≡ b [ZMOD (scalarModulus : Int)]) (p : G) :
    a • p = b • p := by
  by_cases hp : p = 0
  · simp only [hp,zsmul_zero]
  apply zsmul_eq_zsmul_iff_modEq.mpr
  rwa [order_of_nonzero p hp]

def image (p : G) : G :=
  lift (transform (forget p))
    (Eq.mpr (congrArg Point.onCurve (eigenvalue p)) (forget_onCurve (lambda • p)))

private theorem forget_injective : Function.Injective forget := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) eqn <;> cases eqn <;> rfl

theorem image_eq (p : G) : image p = (lambda : Int) • p := by
  have eqn : forget (image p) = forget (lambda • p) := (forget_lift ..).trans (eigenvalue p)
  exact (forget_injective eqn).trans (natCast_zsmul p lambda).symm

def coefficient (a b : Int) := a + b * lambda

def combine (a b : Int) (p : G) := a • p + b • image p

theorem combine_eq (a b : Int) (p : G) : combine a b p = coefficient a b • p := by
  rw [combine,image_eq,← mul_smul,← add_zsmul,coefficient]

/-- The four-way equality accepts precisely the true product, including
zero scalars. Denominator nonvanishing follows from the split frame's
signed bounds and its exclusion of the all-zero denominator. -/
theorem fourWay (a b c d k : Int) (p q : G)
    (hc : -2^65 ≤ c ∧ c ≤ 2^65) (hd : -2^65 ≤ d ∧ d ≤ 2^65)
    (nonzero : ¬(c = 0 ∧ d = 0))
    (scalar : coefficient a b ≡ k * coefficient c d [ZMOD (scalarModulus : Int)]) :
    combine a b p = combine c d q ↔ q = k • p := by
  have congruence := smul_congr scalar p
  rw [mul_comm k, mul_smul] at congruence
  rw [combine_eq,combine_eq,congruence]
  refine ⟨fun eqn => ?_,fun h => h ▸ rfl⟩
  by_contra bad
  let dif := q - k • p
  have hdif : dif ≠ 0 := sub_ne_zero.mpr bad
  have kills : coefficient c d • dif = (0 : Int) • dif := by
    simp [dif,zsmul_sub,eqn]
  have modZero := zsmul_eq_zsmul_iff_modEq.mp kills
  rw [order_of_nonzero dif hdif] at modZero
  exact Split.ne_zero c d hc hd nonzero
    ((show coefficient c d % (scalarModulus : Int) = 0 % (scalarModulus : Int) from
      modZero).trans (Int.zero_emod _))

end Pallas.Group.ScalarSplit
