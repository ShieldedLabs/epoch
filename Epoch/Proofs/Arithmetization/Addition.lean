import Epoch.Arithmetization.Term

/-!
# Addition rows

The rows the circuit uses for addition modulo `2 ^ w`, and the theorem that they hold exactly
when the committed sum is the sum. With `s` committed and `carry = x ⊕ y ⊕ s`, the rows are

```text
carry[0] = 0
(x ⊕ y)[i] ∧ (y ⊕ s)[i] = x[i] ⊕ carry[i + 1]      for i + 1 < w
```
-/

namespace Arithmetization

open BitVec

@[simp] theorem getLsbD_toWord (w : Nat) (f : Bits) (i : Nat) :
    (toWord w f).getLsbD i = (decide (i < w) && f i) := by
  unfold toWord
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < w
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

@[simp] theorem getElem_toWord (w : Nat) (f : Bits) (i : Nat) (h : i < w) :
    (toWord w f)[i] = f i := by
  rw [← BitVec.getLsbD_eq_getElem h, getLsbD_toWord]; simp [h]

theorem toWord_congr {w : Nat} {f g : Bits} (h : ∀ i < w, f i = g i) : toWord w f = toWord w g :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, h i hi]

theorem toWord_eq_iff {w : Nat} (f : Bits) (b : BitVec w) :
    toWord w f = b ↔ ∀ i < w, f i = b.getLsbD i := by
  constructor
  · intro h i hi
    have := congrArg (·.getLsbD i) h
    simpa [getLsbD_toWord, hi] using this
  · exact fun h => BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, h i hi]

/-- The addition rows on bits `x`, `y` and `s` of width `w`, with `carry = x ⊕ y ⊕ s`: the
carry into bit 0 is zero, and each other row gives the next carry. -/
def AdditionRows (w : Nat) (x y s : Bits) : Prop :=
  (x 0 ^^ y 0 ^^ s 0) = false ∧
    ∀ i, i + 1 < w →
      ((x i ^^ y i) && (y i ^^ s i)) = (x i ^^ (x (i + 1) ^^ y (i + 1) ^^ s (i + 1)))

private theorem carry_step (a b c : Bool) :
    (a ^^ ((a ^^ b) && (b ^^ (a ^^ b ^^ c)))) = a.atLeastTwo b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The addition rows hold exactly when `s` is `x + y` modulo `2 ^ w`. -/
theorem additionRows_iff {w : Nat} (hw : 2 ≤ w) (x y s : Bits) :
    AdditionRows w x y s ↔ ∀ i < w, s i = (toWord w x + toWord w y).getLsbD i := by
  -- `carry i` is the true carry into position `i`.
  let c (i : Nat) := BitVec.carry i (toWord w x) (toWord w y) false
  have hsum : ∀ i < w, (toWord w x + toWord w y).getLsbD i = (x i ^^ (y i ^^ c i)) := by
    intro i hi
    rw [BitVec.getLsbD_add hi]
    simp [hi, c]
  have hcarry : ∀ i < w, c (i + 1) = (x i).atLeastTwo (y i) (c i) := by
    intro i hi
    simp only [c, BitVec.carry_succ, getLsbD_toWord, hi, decide_true, Bool.true_and]
  have hc0 : c 0 = false := BitVec.carry_zero
  constructor
  · rintro ⟨top, rows⟩
    -- The first row says `carry[0] = 0`; each other row gives the next carry.
    have key : ∀ i < w, (x i ^^ y i ^^ s i) = c i := by
      intro i
      induction i with
      | zero => intro _; rw [hc0]; exact top
      | succ i ih =>
        intro hi
        have prev := ih (by omega)
        have row := rows i hi
        rw [hcarry i (by omega)]
        have hs : s i = (x i ^^ y i ^^ c i) := by
          rw [← prev]; cases x i <;> cases y i <;> cases s i <;> rfl
        rw [hs] at row
        rw [← carry_step]
        cases hx : x i <;> cases hy : y i <;> cases hci : c i <;>
          cases hx1 : x (i + 1) <;> cases hy1 : y (i + 1) <;> cases hs1 : s (i + 1) <;>
          simp_all
    intro i hi
    rw [hsum i hi, ← key i hi]
    cases x i <;> cases y i <;> cases s i <;> rfl
  · intro hs
    have bit : ∀ j < w, (x j ^^ y j ^^ s j) = c j := by
      intro j hj
      rw [hs j hj, hsum j hj]
      cases x j <;> cases y j <;> cases c j <;> rfl
    refine ⟨by rw [bit 0 (by omega), hc0], fun i hi => ?_⟩
    rw [bit (i + 1) hi, hcarry i (by omega), ← carry_step, hs i (by omega), hsum i (by omega)]
    cases x i <;> cases y i <;> cases c i <;> rfl

end Arithmetization
