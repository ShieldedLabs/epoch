import EpochCurve.Pallas.ScalarSplit

/-!
# A scalar multiple, checked by a sum of signed digits

A hinted `q` is `k p` when, for a split of `k` into small `w₁` to `w₄`,
`w₁ p + w₂ φ(p) + w₃ n + w₄ φ(n) = 0` for `n = -q`. A circuit adds that sum up from signed
digits: each of the 65 bits of `Eᵢ` is a digit `1` or `-1` of `wᵢ + eᵢ`, a digit of the four
together is one of a table of eight sums or its negation, and each step doubles the sum so far
and adds a digit. The sum is then compared with `e₁ p + e₂ φ(p) + e₃ n + e₄ φ(n)`.

The argument follows ShieldedLabs/epoch-joinsplit's
`lean/Proofs/Curve/VariableBase/Loop/Windows.lean`.
-/

namespace Pallas.Group.SignedSum

open ScalarSplit

/-- The digit a bit stands for: `1` or `-1`. -/
def sign (b : Bool) : Int := 2 * (b.toNat : Int) - 1

/-- One digit of the four sub-scalars together, over `p` and `n`. -/
def digitSum (p n : G) (s₁ s₂ s₃ s₄ : Bool) : G :=
  combine (sign s₁) (sign s₂) p + combine (sign s₃) (sign s₄) n

theorem image_neg (q : G) : image (-q) = -image q := by
  rw [image_eq, image_eq, zsmul_neg]

/-- **A digit from the table**: the entry for a first sign of `1`, named by the other three
signs; or, for a first sign of `-1`, the negation of the entry the other three name flipped. -/
theorem selected (p n : G) (s₁ s₂ s₃ s₄ : Bool) :
    (if s₁ then digitSum p n true (s₂ ^^ !s₁) (s₃ ^^ !s₁) (s₄ ^^ !s₁)
      else -digitSum p n true (s₂ ^^ !s₁) (s₃ ^^ !s₁) (s₄ ^^ !s₁)) =
      digitSum p n s₁ s₂ s₃ s₄ := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;>
    norm_num [digitSum, sign, combine] <;> abel

/-- **The table's entries**, as a circuit adds them: `p` plus or minus its image, plus one of
the four sums of `q` or `-q` with the image of `q` or of `-q`. -/
theorem entry_eq (p q : G) (b₂ b₃ b₄ : Bool) :
    digitSum p (-q) true b₂ b₃ b₄ =
      (p + image (if b₂ then p else -p)) +
        ((if b₃ then -q else q) + image (if b₄ then -q else q)) := by
  cases b₂ <;> cases b₃ <;> cases b₄ <;>
    norm_num [digitSum, sign, combine, image_neg]

/-- The low `n` bits of `E` as signed digits: bit `j` is the digit of weight `2^j`. -/
def signedValue (E : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => 2 * signedValue (E / 2) n + sign (E.testBit 0)

theorem signedValue_eq : ∀ (n E : Nat),
    signedValue E n = 2 * ((E % 2 ^ n : Nat) : Int) - (2 ^ n - 1)
  | 0, E => by simp [signedValue, Nat.mod_one]
  | n + 1, E => by
    rw [signedValue, signedValue_eq n (E / 2), sign, Nat.testBit_zero]
    have h : E % 2 ^ (n + 1) = 2 * (E / 2 % 2 ^ n) + E % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n), Nat.mod_mul, Nat.add_comm]
    rw [h, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one E with h₀ | h₀ <;> simp [h₀] <;> ring

/-- The digits of weight `2^m` and above, of `E` below `2^65`: the sum after `65 - m` steps. -/
def partialValue (E m : Nat) : Int := signedValue (E / 2 ^ m) (65 - m)

theorem partialValue_step (E : Nat) {m : Nat} (hm : m < 65) :
    partialValue E m = 2 * partialValue E (m + 1) + sign (E.testBit m) := by
  unfold partialValue
  rw [show 65 - m = (65 - (m + 1)) + 1 by omega, signedValue, Nat.div_div_eq_div_mul,
    ← Nat.pow_succ, Nat.testBit_div_two_pow, Nat.zero_add]

/-- The sum of the digits of weight `2^m` and above, with their weights over `2^m`. -/
def partialSum (p n : G) (E : Fin 4 → Nat) (m : Nat) : G :=
  combine (partialValue (E 0) m) (partialValue (E 1) m) p +
    combine (partialValue (E 2) m) (partialValue (E 3) m) n

/-- The digit of weight `2^m`. -/
def digitAt (p n : G) (E : Fin 4 → Nat) (m : Nat) : G :=
  digitSum p n ((E 0).testBit m) ((E 1).testBit m) ((E 2).testBit m) ((E 3).testBit m)

/-- The first digit is the first sum. -/
theorem partialSum_start (p n : G) (E : Fin 4 → Nat) :
    partialSum p n E 64 = digitAt p n E 64 := by
  have h : ∀ E : Nat, partialValue E 64 = sign (E.testBit 64) := fun E => by
    show 2 * 0 + sign ((E / 2 ^ 64).testBit 0) = _
    rw [Nat.testBit_div_two_pow, Nat.zero_add, mul_zero, zero_add]
  unfold partialSum digitAt digitSum
  rw [h, h, h, h]

/-- **A step**: the sum so far, plus the next digit, plus the sum so far. -/
theorem partialSum_step (p n : G) (E : Fin 4 → Nat) {m : Nat} (hm : m < 65) :
    partialSum p n E m =
      (partialSum p n E (m + 1) + digitAt p n E m) + partialSum p n E (m + 1) := by
  unfold partialSum digitAt digitSum
  simp only [partialValue_step _ hm, combine, add_zsmul, mul_zsmul]
  abel

/-- **The check gives the multiple.** With `wᵢ + eᵢ` the signed digits of `Eᵢ`, a split
`w₁ + λ w₂ = k (w₃ + λ w₄)` modulo the group's order with `w₃` and `w₄` small and not both zero,
and the digits' sum over `p` and `-q` equal to `e₁ p + e₂ φ(p) + e₃ (-q) + e₄ φ(-q)`: `q` is
`k p`. -/
theorem multiple (p q : G) (k : Int) (E : Fin 4 → Nat) (e w : Fin 4 → Int)
    (hw : ∀ i, partialValue (E i) 0 = w i + e i)
    (h₃ : -2 ^ 65 ≤ w 2 ∧ w 2 ≤ 2 ^ 65) (h₄ : -2 ^ 65 ≤ w 3 ∧ w 3 ≤ 2 ^ 65)
    (hnonzero : ¬(w 2 = 0 ∧ w 3 = 0))
    (hsplit :
      coefficient (w 0) (w 1) ≡ k * coefficient (w 2) (w 3) [ZMOD (scalarModulus : Int)])
    (hcheck : partialSum p (-q) E 0 = combine (e 0) (e 1) p + combine (e 2) (e 3) (-q)) :
    q = k • p := by
  refine (fourWay (w 0) (w 1) (w 2) (w 3) k p q h₃ h₄ hnonzero hsplit).mp ?_
  apply sub_eq_zero.mp
  have h := sub_eq_zero.mpr hcheck
  unfold partialSum at h
  rw [hw 0, hw 1, hw 2, hw 3] at h
  rw [← h]
  simp only [combine, add_zsmul, zsmul_neg, image_neg]
  abel

end Pallas.Group.SignedSum
