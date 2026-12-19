import Epoch.Gadgets.FixedBase
import Epoch.Proofs.Gadgets.TableAddition
import Epoch.Proofs.Gadgets.CompleteAddition

/-!
# Windows of a scalar

`windowDigit_value`: the digit a window of a scalar gives a table is the scalar's eight bits
from `8 w`, as a number. That the windows' entries sum to the scalar's multiple of the fixed
point is a fact about the curve, proved with the curve's.
-/

namespace Gadgets.FixedBase

open Arithmetization Gadgets.FieldProduct Gadgets.TableAddition

/-- A digit's bits are the value's from `low`, `width` of them, and zero above. -/
theorem eval_digitOf (env : Env) {n : Nat} (value : Value n) (low width row : Nat) :
    (digitOf value low width).term.eval env row =
      (decide (row < width) && value.term.eval env (low + row)) :=
  eval_slice env value low width row

/-- A field value's bits are its number's. -/
theorem FieldValue.testBit_value (env : Env) (x : FieldValue) {i : Nat} (hi : i < 255) :
    (x.value env).testBit i =
      (match i / 64 with
        | 0 => x.low[0].term.eval env
        | 1 => x.low[1].term.eval env
        | 2 => x.low[2].term.eval env
        | _ => x.top[0].term.eval env) (i % 64) := by
  have hlt : x.value env < 2 ^ 255 := number_lt _ 255
  have hnumber : number (fun i => (x.value env).testBit i) 255 = x.value env := by
    rw [number_testBit, Nat.mod_eq_of_lt hlt]
  have hbits := (number_eq_iff _ _ 255).mp hnumber i hi
  rw [hbits]
  simp only [limbsBits, hi, decide_true, Bool.true_and]
  have hlimb : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  rcases hlimb with h | h | h | h <;> rw [h] <;> rfl

/-- **A window's digit** is the scalar's eight bits from `8 w`. -/
theorem windowDigit_value (env : Env) (scalar : FieldValue) {w : Nat} (hw : w < 32) :
    digitIn env (windowDigit scalar w) = scalar.value env / 2 ^ (8 * w) % 2 ^ 8 := by
  have hlt : scalar.value env < 2 ^ 255 := number_lt _ 255
  have hsmall : scalar.value env / 2 ^ (8 * w) % 2 ^ 8 < 2 ^ 10 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 8)) (by decide)
  have hgoal : number (fun row => (scalar.value env / 2 ^ (8 * w) % 2 ^ 8).testBit row) 10 =
      scalar.value env / 2 ^ (8 * w) % 2 ^ 8 := by
    rw [number_testBit, Nat.mod_eq_of_lt hsmall]
  have hlimb : w / 8 = 0 ∨ w / 8 = 1 ∨ w / 8 = 2 ∨ w / 8 = 3 := by omega
  rw [← hgoal]
  refine number_congr 10 fun row _ => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hrow : row < 8
  · by_cases hin : 8 * w + row < 255
    · rw [Nat.add_comm row, FieldValue.testBit_value env scalar hin,
        show (8 * w + row) / 64 = w / 8 by omega,
        show (8 * w + row) % 64 = 8 * (w % 8) + row by omega]
      unfold windowDigit
      rcases hlimb with h | h | h | h <;>
        simp only [h, eval_digitOf, hrow, decide_true, Bool.true_and]
      have hwidth : row < (if w % 8 = 7 then 7 else 8) := by split <;> omega
      simp [hwidth]
    · have hhigh : (scalar.value env).testBit (row + 8 * w) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide)
          (by omega)))
      have h3 : w / 8 = 3 := by omega
      have hwidth : ¬ row < (if w % 8 = 7 then 7 else 8) := by split <;> omega
      unfold windowDigit
      simp only [h3, eval_digitOf, hwidth, hrow, hhigh, decide_true, decide_false,
        Bool.false_and, Bool.and_false]
  · unfold windowDigit
    have hwidth : ¬ row < (if w % 8 = 7 then 7 else 8) := by split <;> omega
    rcases hlimb with h | h | h | h <;>
      simp only [h, eval_digitOf, hrow, hwidth, decide_false, Bool.false_and]

end Gadgets.FixedBase
