import Epoch.Gadgets.ScalarMultiplication
import Epoch.Proofs.Gadgets.CurvePoint
import Epoch.Proofs.Gadgets.DoubleAddStep
import Epoch.Proofs.Gadgets.MaskedPair
import Epoch.Proofs.Gadgets.ScalarSplit
import Epoch.Proofs.Gadgets.SignedDigit

/-!
# Multiplying a point by a scalar: the parts, over numbers

What the parts of `scalarMultiply` that are not additions of points say of the numbers their
values hold: the endomorphism's product, a digit from the table, the bits of a sub-scalar, and
the assertion that two field values are equal. The curve's part is in the `curve` package.
-/

namespace Gadgets.ScalarMultiplication

open Arithmetization Gadgets.FieldProduct Gadgets.Chord Gadgets.ChordAddition
  Gadgets.ScalarSplit Gadgets.SignedDigit

/-- **The endomorphism, in a circuit program**: `x` times `ζ` modulo the prime, and the same
`y`. -/
theorem endomorphism_spec (point : PointValue) :
    Spec (endomorphism point) (fun r env =>
      r.x.value env = Pallas.zeta % 2 ^ 255 * point.x.value env % prime ∧ r.y = point.y) := by
  unfold endomorphism
  refine Spec.seq (Spec.true _) fun x => ?_
  refine Spec.seq (assertProduct_spec _ point.x x) fun _ => ?_
  refine Spec.pure fun env h _ => ⟨?_, rfl⟩
  rw [FieldValue.constant_value] at h
  exact h

/-- Field values whose limbs agree hold the same number. -/
theorem value_congr {env : Env} {a b : FieldValue}
    (h0 : ∀ row < 64, a.low[0].term.eval env row = b.low[0].term.eval env row)
    (h1 : ∀ row < 64, a.low[1].term.eval env row = b.low[1].term.eval env row)
    (h2 : ∀ row < 64, a.low[2].term.eval env row = b.low[2].term.eval env row)
    (h3 : ∀ row < 63, a.top[0].term.eval env row = b.top[0].term.eval env row) :
    a.value env = b.value env := by
  refine number_congr 255 fun i hi => ?_
  have hrow : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcases : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  simp only [limbsBits, hi, decide_true, Bool.true_and]
  rcases hcases with hd | hd | hd | hd <;> rw [hd]
  · exact h0 _ hrow
  · exact h1 _ hrow
  · exact h2 _ hrow
  · exact h3 _ (by omega)

/-- **Equal field values, in a circuit program.** -/
theorem assertFieldEqual_spec (a b : FieldValue) :
    Spec (assertFieldEqual a b) (fun _ env => a.value env = b.value env) := by
  unfold assertFieldEqual
  refine Spec.seq (assertValueZero_spec _) fun _ => ?_
  refine Spec.seq (assertValueZero_spec _) fun _ => ?_
  refine Spec.seq (assertValueZero_spec _) fun _ => ?_
  refine (assertValueZero_spec _).mono fun _ env h3 h2 h1 h0 => ?_
  have hxor : ∀ {w : Nat} (x y : Value w) (row : Nat),
      (x.xor y).term.eval env row = false → x.term.eval env row = y.term.eval env row :=
    fun x y row h => by
      rw [eval_xor] at h
      generalize x.term.eval env row = p at h ⊢
      generalize y.term.eval env row = q at h ⊢
      cases p <;> cases q <;> simp_all
  exact value_congr (fun row hr => hxor _ _ _ (h0 row hr)) (fun row hr => hxor _ _ _ (h1 row hr))
    (fun row hr => hxor _ _ _ (h2 row hr)) (fun row hr => hxor _ _ _ (h3 row hr))

/-- The table's entry of a number. -/
def Table.entry (table : Table) : Fin 8 → TableEntry
  | 0 => table.e0 | 1 => table.e1 | 2 => table.e2 | 3 => table.e3
  | 4 => table.e4 | 5 => table.e5 | 6 => table.e6 | 7 => table.e7

/-- The outputs of a call of the signed digit chip, found by `id`: each holds the number in the
call's vectors of its name. -/
theorem digitOutputs_of_call (id : String → Nat) (env : Env) (k : Nat)
    (outs : Values (["x", "y", "t"].flatMap (limbSegments id))) (h : outs = Values.of _ k) :
    match outs with
    | (xLow, xTop, yLow, yTop, tLow, tTop, ()) =>
      chipValue (fun i => env (.call k i)) id "x" = FieldValue.value env ⟨xLow, xTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "y" = FieldValue.value env ⟨yLow, yTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "t" = FieldValue.value env ⟨tLow, tTop⟩ := by
  subst h
  have hout : ∀ name : String,
      chipValue (fun i => env (.call k i)) id name = FieldValue.value env
        ⟨Vector.ofFn fun i : Fin 3 => Value.whole 64 (.call k
            (#v[id (name ++ "0"), id (name ++ "1"), id (name ++ "2")])[i]),
          Vector.ofFn fun i : Fin 1 => Value.whole 63 (.call k (#v[id (name ++ "3")])[i])⟩ :=
    fun name => chipValue_of_values _
      (fun i row hrow => by
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        exact (Value.eval_whole env 64 _ hrow).symm)
      (fun i row hrow => by
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        exact (Value.eval_whole env 63 _ hrow).symm)
  exact ⟨hout "x", hout "y", hout "t"⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **A digit from the table, in a circuit program.** For entries with `y` and the square below
the prime, the digit and its tangent's numerator satisfy `DigitRelation`. -/
theorem signedDigit_spec (s₁ s₂ s₃ s₄ : Value 1) (table : Table) :
    Spec (signedDigit s₁ s₂ s₃ s₄ table) (fun r env =>
      (∀ i, (table.entry i).point.y.value env < prime) →
      (∀ i, (table.entry i).square.value env < prime) →
        DigitRelation prime (s₁.term.eval env 0) (s₂.term.eval env 0) (s₃.term.eval env 0)
          (s₄.term.eval env 0) (fun i => (table.entry i).point.x.value env)
          (fun i => (table.entry i).point.y.value env)
          (fun i => (table.entry i).square.value env) (r.1.x.value env) (r.1.y.value env)
          (r.2.value env)) := by
  unfold signedDigit
  dsimp only
  refine Spec.seq (callTyped_spec SignedDigit.digit _) fun outs => ?_
  obtain ⟨xLow, xTop, yLow, yTop, tLow, tTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.pure fun env ⟨k, houts, hholds, hinputs⟩ hY hS => ?_
  obtain ⟨h₁, h₂, h₃, h₄, x0, x0t, y0, y0t, q0, q0t, x1, x1t, y1, y1t, q1, q1t, x2, x2t, y2, y2t,
    q2, q2t, x3, x3t, y3, y3t, q3, q3t, x4, x4t, y4, y4t, q4, q4t, x5, x5t, y5, y5t, q5, q5t,
    x6, x6t, y6, y6t, q6, q6t, x7, x7t, y7, y7t, q7, q7t, -⟩ := hinputs
  have hx : (fun i => chipValue (fun id => env (.call k id)) digitChip.input (entryName "x" i)) =
      fun i => (table.entry i).point.x.value env :=
    funext (forall_fin8 (chipValue_of_values _ x0 x0t) (chipValue_of_values _ x1 x1t)
      (chipValue_of_values _ x2 x2t) (chipValue_of_values _ x3 x3t)
      (chipValue_of_values _ x4 x4t) (chipValue_of_values _ x5 x5t)
      (chipValue_of_values _ x6 x6t) (chipValue_of_values _ x7 x7t))
  have hy : (fun i => chipValue (fun id => env (.call k id)) digitChip.input (entryName "y" i)) =
      fun i => (table.entry i).point.y.value env :=
    funext (forall_fin8 (chipValue_of_values _ y0 y0t) (chipValue_of_values _ y1 y1t)
      (chipValue_of_values _ y2 y2t) (chipValue_of_values _ y3 y3t)
      (chipValue_of_values _ y4 y4t) (chipValue_of_values _ y5 y5t)
      (chipValue_of_values _ y6 y6t) (chipValue_of_values _ y7 y7t))
  have hs : (fun i => chipValue (fun id => env (.call k id)) digitChip.input (entryName "s" i)) =
      fun i => (table.entry i).square.value env :=
    funext (forall_fin8 (chipValue_of_values _ q0 q0t) (chipValue_of_values _ q1 q1t)
      (chipValue_of_values _ q2 q2t) (chipValue_of_values _ q3 q3t)
      (chipValue_of_values _ q4 q4t) (chipValue_of_values _ q5 q5t)
      (chipValue_of_values _ q6 q6t) (chipValue_of_values _ q7 q7t))
  have hrelation := digit_sound (fun id => env (.call k id)) hholds
    (fun i => by rw [congrFun hy i]; exact hY i) (fun i => by rw [congrFun hs i]; exact hS i)
  obtain ⟨ex, ey, et⟩ := digitOutputs_of_call digitChip.output env k
    (xLow, xTop, yLow, yTop, tLow, tTop, ()) houts
  have b₁ : env (.call k (digitChip.input "sign1")) 0 = s₁.term.eval env 0 := h₁ 0 0 (by decide)
  have b₂ : env (.call k (digitChip.input "sign2")) 0 = s₂.term.eval env 0 := h₂ 0 0 (by decide)
  have b₃ : env (.call k (digitChip.input "sign3")) 0 = s₃.term.eval env 0 := h₃ 0 0 (by decide)
  have b₄ : env (.call k (digitChip.input "sign4")) 0 = s₄.term.eval env 0 := h₄ 0 0 (by decide)
  rw [hx, hy, hs, ex, ey, et, b₁, b₂, b₃, b₄] at hrelation
  exact hrelation

/-! ## The bits of a sub-scalar -/

/-- A bit, as a number, has itself as bit 0 and no other. -/
theorem toNat_testBit_bit (b : Bool) (i : Nat) : b.toNat.testBit i = (decide (i = 0) && b) := by
  cases b
  · simp
  · cases i <;> simp [Nat.testBit_succ]

/-- The bits of the number bits hold. -/
theorem testBit_number (f : Bits) : ∀ n i : Nat, (number f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [number]
  | n + 1, i => by
    rw [number, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (number_lt f n),
      testBit_number f n, toNat_testBit_bit]
    by_cases h : i < n
    · simp [h, Nat.lt_succ_of_lt h]
    · by_cases h' : i = n
      · subst h'; simp
      · simp [h, show ¬ i < n + 1 from by omega, show ¬ i - n = 0 from by omega]

/-- The bits of a sub-scalar's `E`: its 64 `digits`, then bit 0 of its `ends`. -/
theorem testBit_bigOf (digits ends : Bits) {j : Nat} (hj : j ≤ 64) :
    (bigOf digits ends).testBit j = if j < 64 then digits j else ends 0 := by
  unfold bigOf
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (number_lt digits 64), testBit_number,
    toNat_testBit_bit]
  by_cases h : j < 64
  · simp [h]
  · simp [h, show j - 64 = 0 from by omega]

/-- A sign's bit is its bit of the sub-scalar's `E`. -/
theorem signBit_eval (env : Env) (sub : SubScalars) (i : Fin 4) {j : Nat} (hj : j ≤ 64) :
    (signBit sub i j).term.eval env 0 = (sub.big env i).testBit j := by
  unfold signBit SubScalars.big
  rw [testBit_bigOf _ _ hj]
  by_cases h : j < 64
  · rw [ite_eq_left h, ite_eq_left h, eval_slice]; simp
  · rw [ite_eq_right h, ite_eq_right h, eval_slice]; simp

theorem lowBit_eval (env : Env) (sub : SubScalars) (i : Fin 4) :
    (lowBit sub i).term.eval env 0 = sub.low env i := by
  unfold lowBit SubScalars.low
  rw [eval_slice]; simp

theorem SubScalars.big_lt (env : Env) (sub : SubScalars) (i : Fin 4) : sub.big env i < 2 ^ 65 := by
  unfold SubScalars.big bigOf
  have := number_lt (sub.digits[i].term.eval env) 64
  have := toNat_bit_le (sub.ends[i].term.eval env 0)
  omega

end Gadgets.ScalarMultiplication
