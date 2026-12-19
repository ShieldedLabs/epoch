import EpochCurve.Pallas.ScalarSplit
import Epoch.Proofs.Gadgets.ScalarSplit

/-!
# A split in a circuit is a split of integers

`splitHolds_integers`: the sub-scalars a circuit's split holds modulo the group's order are the
small signed integers `2 E - (2^65 - 1) - e`, and the split's check is the congruence the
four-way check of a scalar multiple takes (`Pallas.Group.ScalarSplit.fourWay`), with its bounds
and with the third and fourth not both zero.
-/

namespace Gadgets.ScalarSplit

open Pallas Pallas.Group

/-- A sub-scalar, as an integer: `2 E - (2^65 - 1) - e`. -/
def subInteger (E e : Nat) : Int := 2 * E - (2 ^ 65 - 1) - e

theorem subInteger_range {E e : Nat} (hE : E < 2 ^ 65) (he : e ≤ 1) :
    -2 ^ 65 ≤ subInteger E e ∧ subInteger E e ≤ 2 ^ 65 := by
  unfold subInteger
  omega

/-- A difference modulo `q`, as the circuit computes it, is the integers' modulo `q`. -/
theorem cast_sub_modEq {q a c : Nat} (h : c ≤ a + q) :
    (((a + q - c) % q : Nat) : Int) ≡ (a : Int) - c [ZMOD q] := by
  rw [Int.natCast_mod, Nat.cast_sub h, Nat.cast_add]
  exact (Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

/-- The sub-scalar a circuit holds is its integer, modulo `q`. -/
theorem subValue_modEq {q E e : Nat} (hq : 2 ^ 254 ≤ q) (he : e ≤ 1) :
    ((subValue q E e : Nat) : Int) ≡ subInteger E e [ZMOD q] := by
  unfold subValue subInteger
  have h₁ : (((E + E) % q : Nat) : Int) ≡ 2 * E [ZMOD q] := by
    rw [Int.natCast_mod, Nat.cast_add, ← two_mul]
    exact Int.mod_modEq _ _
  have h₂ := cast_sub_modEq (q := q) (a := (E + E) % q) (c := 2 ^ 65 - 1) (by omega)
  have h₃ := cast_sub_modEq (q := q) (a := ((E + E) % q + q - (2 ^ 65 - 1)) % q) (c := e)
    (by omega)
  refine h₃.trans ((h₂.trans (h₁.sub_right _)).sub_right _ |>.trans ?_)
  rw [Nat.cast_sub (by decide)]
  norm_num

/-- The sub-scalar a circuit holds is zero exactly when its integer is. -/
theorem subValue_eq_zero {q E e : Nat} (hq : 2 ^ 254 ≤ q) (hE : E < 2 ^ 65) (he : e ≤ 1) :
    subValue q E e = 0 ↔ subInteger E e = 0 := by
  have hmod := subValue_modEq (E := E) hq he
  have hrange := subInteger_range hE he
  have hlt : subValue q E e < q := Nat.mod_lt _ (by omega)
  constructor
  · intro h
    rw [h] at hmod
    have hdvd : (q : Int) ∣ subInteger E e := by simpa using hmod.dvd
    exact Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
  · intro h
    rw [h] at hmod
    have hdvd : (q : Int) ∣ (subValue q E e : Nat) := by simpa using hmod.symm.dvd
    exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp hdvd) hlt

/-- **A split in a circuit is a split of integers.** For sub-scalars from 65-bit `E` and bits
`e`: the integers `wᵢ = 2 Eᵢ - (2^65 - 1) - eᵢ` satisfy `w₁ + λ w₂ = k (w₃ + λ w₄)` modulo the
group's order, and `w₃` and `w₄` are not both zero. -/
theorem splitHolds_integers {k : Nat} {E e : Fin 4 → Nat} (hE : ∀ i, E i < 2 ^ 65)
    (he : ∀ i, e i ≤ 1)
    (h : SplitHolds scalarModulus (lambda % 2 ^ 255) k (subValue scalarModulus (E 0) (e 0))
      (subValue scalarModulus (E 1) (e 1)) (subValue scalarModulus (E 2) (e 2))
      (subValue scalarModulus (E 3) (e 3))) :
    ScalarSplit.coefficient (subInteger (E 0) (e 0)) (subInteger (E 1) (e 1)) ≡
        k * ScalarSplit.coefficient (subInteger (E 2) (e 2)) (subInteger (E 3) (e 3))
        [ZMOD (scalarModulus : Int)] ∧
      ¬(subInteger (E 2) (e 2) = 0 ∧ subInteger (E 3) (e 3) = 0) := by
  obtain ⟨hsplit, hnonzero⟩ := h
  have hq : 2 ^ 254 ≤ scalarModulus := by decide
  have hlambda : lambda % 2 ^ 255 = lambda := by decide
  rw [hlambda] at hsplit
  refine ⟨?_, fun ⟨h₃, h₄⟩ => hnonzero
    ⟨(subValue_eq_zero hq (hE 2) (he 2)).mpr h₃, (subValue_eq_zero hq (hE 3) (he 3)).mpr h₄⟩⟩
  have m₁ := subValue_modEq (E := E 0) hq (he 0)
  have m₂ := subValue_modEq (E := E 1) hq (he 1)
  have m₃ := subValue_modEq (E := E 2) hq (he 2)
  have m₄ := subValue_modEq (E := E 3) hq (he 3)
  generalize subValue scalarModulus (E 0) (e 0) = w₁ at hsplit m₁
  generalize subValue scalarModulus (E 1) (e 1) = w₂ at hsplit m₂
  generalize subValue scalarModulus (E 2) (e 2) = w₃ at hsplit m₃
  generalize subValue scalarModulus (E 3) (e 3) = w₄ at hsplit m₄
  have hnat : w₁ + lambda * w₂ ≡ k * (w₃ + lambda * w₄) [MOD scalarModulus] :=
    ((Nat.ModEq.add_left w₁ (Nat.mod_modEq _ _)).symm.trans hsplit).trans
      (Nat.ModEq.mul_left k
        ((Nat.mod_modEq _ _).trans (Nat.ModEq.add_left w₃ (Nat.mod_modEq _ _))))
  have hint := Int.natCast_modEq_iff.mpr hnat
  push_cast at hint
  unfold ScalarSplit.coefficient
  calc subInteger (E 0) (e 0) + subInteger (E 1) (e 1) * (lambda : Int)
      ≡ w₁ + lambda * w₂ [ZMOD (scalarModulus : Int)] := by
        rw [mul_comm (lambda : Int)]
        exact (m₁.add (m₂.mul_right _)).symm
    _ ≡ k * (w₃ + lambda * w₄) [ZMOD (scalarModulus : Int)] := hint
    _ ≡ k * (subInteger (E 2) (e 2) + subInteger (E 3) (e 3) * (lambda : Int))
        [ZMOD (scalarModulus : Int)] := by
        rw [mul_comm (lambda : Int)]
        exact (m₃.add (m₄.mul_right _)).mul_left _

end Gadgets.ScalarSplit
