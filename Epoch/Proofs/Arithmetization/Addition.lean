import Epoch.Arithmetization.IR

/-!
# Addition rows

The rows the circuit uses for addition modulo `2 ^ w`, and the theorem that they hold exactly
when the committed sum is the sum. With `s` committed and `carry = x ⊕ y ⊕ s`, the rows are

```text
(x ⊕ y)[i] ∧ (y ⊕ s)[i] = carry[i + 1] ⊕ x[i]      for i < w - 1
(x ⊕ y)[w-1] ∧ 0       = carry[0]                  (the top row)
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

/-- The addition rows on bits `x`, `y` and `s` of width `w`. -/
def AdditionRows (w : Nat) (x y s : Bits) : Prop :=
  ∀ i < w, ((x i ^^ y i) && (if i < w - 1 then y i ^^ s i else false)) =
    ((x ((i + 1) % w) ^^ y ((i + 1) % w) ^^ s ((i + 1) % w)) ^^
      (if i < w - 1 then x i else false))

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
  · intro rows
    -- The top row says `carry[0] = 0`; each other row gives the next carry.
    have key : ∀ i < w, (x i ^^ y i ^^ s i) = c i := by
      intro i
      induction i with
      | zero =>
        intro h0
        have top := rows (w - 1) (by omega)
        have hmod : (w - 1 + 1) % w = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod, show ¬ (w - 1 < w - 1) from by omega, ite_false, Bool.and_false,
          Bool.xor_false] at top
        rw [hc0]
        exact top.symm
      | succ i ih =>
        intro hi
        have prev := ih (by omega)
        have row := rows i (by omega)
        have hmod : (i + 1) % w = i + 1 := Nat.mod_eq_of_lt hi
        simp only [hmod, show i < w - 1 from by omega, ite_true] at row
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
  · intro hs i hi
    have bit : ∀ j < w, (x j ^^ y j ^^ s j) = c j := by
      intro j hj
      rw [hs j hj, hsum j hj]
      cases x j <;> cases y j <;> cases c j <;> rfl
    by_cases htop : i < w - 1
    · have hmod : (i + 1) % w = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [htop, ite_true, hmod]
      rw [bit (i + 1) (by omega), hcarry i hi, ← carry_step, hs i hi, hsum i hi]
      cases x i <;> cases y i <;> cases c i <;> rfl
    · have hi' : i = w - 1 := by omega
      have hmod : (i + 1) % w = 0 := by rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [htop, ite_false, Bool.and_false, Bool.xor_false, hmod]
      rw [bit 0 (by omega), hc0]

/-! ## Addition with a carry in -/

/-- The addition rows of `s = x + y + c` on bits of width `w`, with carry `c` into position 0:
the top row says `carry[0] = c`. -/
def AdditionRowsCarry (w : Nat) (x y s : Bits) (c : Bool) : Prop :=
  ∀ i < w, ((x i ^^ y i) && (if i < w - 1 then y i ^^ s i else false)) =
    ((x ((i + 1) % w) ^^ y ((i + 1) % w) ^^ s ((i + 1) % w)) ^^
      (if i < w - 1 then x i else c))

theorem carry_step' (a b c : Bool) :
    (a ^^ ((a ^^ b) && (b ^^ (a ^^ b ^^ c)))) = a.atLeastTwo b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- If the addition rows with carry `c` hold, `x ⊕ y ⊕ s` is the carry into each position of
`x + y + c`. -/
theorem carries_of_additionRowsCarry {w : Nat} (hw : 2 ≤ w) (x y s : Bits) (c : Bool)
    (rows : AdditionRowsCarry w x y s c) :
    ∀ i < w, (x i ^^ y i ^^ s i) = BitVec.carry i (toWord w x) (toWord w y) c := by
  have hcarry : ∀ i < w, BitVec.carry (i + 1) (toWord w x) (toWord w y) c =
      (x i).atLeastTwo (y i) (BitVec.carry i (toWord w x) (toWord w y) c) := by
    intro i hi
    simp only [BitVec.carry_succ, getLsbD_toWord, hi, decide_true, Bool.true_and]
  intro i
  induction i with
  | zero =>
    intro h0
    have top := rows (w - 1) (by omega)
    have hmod : (w - 1 + 1) % w = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod, show ¬ (w - 1 < w - 1) from by omega, ite_false, Bool.and_false] at top
    rw [BitVec.carry_zero]
    revert top
    cases x 0 <;> cases y 0 <;> cases s 0 <;> cases c <;> decide
  | succ i ih =>
    intro hi
    have prev := ih (by omega)
    have row := rows i (by omega)
    have hmod : (i + 1) % w = i + 1 := Nat.mod_eq_of_lt hi
    simp only [hmod, show i < w - 1 from by omega, ite_true] at row
    rw [hcarry i (by omega)]
    have hs : s i = (x i ^^ y i ^^ BitVec.carry i (toWord w x) (toWord w y) c) := by
      rw [← prev]; cases x i <;> cases y i <;> cases s i <;> rfl
    rw [hs] at row
    rw [← carry_step']
    cases hx : x i <;> cases hy : y i <;>
      cases hci : BitVec.carry i (toWord w x) (toWord w y) c <;>
      cases hx1 : x (i + 1) <;> cases hy1 : y (i + 1) <;> cases hs1 : s (i + 1) <;>
      simp_all

/-- If the addition rows with carry `c` hold, `s` is `x + y + c` modulo `2 ^ w`, and the carry
out of the top position makes up the rest. -/
theorem toNat_of_additionRowsCarry {w : Nat} (hw : 2 ≤ w) (x y s : Bits) (c : Bool)
    (rows : AdditionRowsCarry w x y s c) :
    (toWord w s).toNat + 2 ^ w * (BitVec.carry w (toWord w x) (toWord w y) c).toNat =
      (toWord w x).toNat + (toWord w y).toNat + c.toNat := by
  have hc := carries_of_additionRowsCarry hw x y s c rows
  have hsum : toWord w s = toWord w x + toWord w y + BitVec.setWidth w (BitVec.ofBool c) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_add_add_bool hi, ← hc i hi]
    simp only [getLsbD_toWord, hi, decide_true, Bool.true_and]
    cases x i <;> cases y i <;> cases s i <;> rfl
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hcw : (BitVec.setWidth w (BitVec.ofBool c)).toNat = c.toNat := by
    cases c <;> simp [Nat.mod_eq_of_lt h1]
  rw [hsum, BitVec.toNat_add, BitVec.toNat_add, hcw, BitVec.carry_width]
  have hx := (toWord w x).isLt
  have hy := (toWord w y).isLt
  have hc1 : c.toNat ≤ 1 := by cases c <;> simp
  rw [Nat.mod_add_mod]
  by_cases hge : (toWord w x).toNat + (toWord w y).toNat + c.toNat ≥ 2 ^ w
  · simp only [hge, decide_true, Bool.toNat_true, Nat.mul_one]
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hge, decide_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)

end Arithmetization
