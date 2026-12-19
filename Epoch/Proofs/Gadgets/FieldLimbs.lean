import Epoch.Gadgets.FieldLimbs
import Epoch.Proofs.Gadgets.FieldSquare

/-!
# Pallas field values in limbs, proved

What `Gadgets/FieldLimbs.lean` builds, as statements about the numbers the limbs hold:
subtraction modulo the prime (`subtract_spec`), the test for zero (`isNonzero_spec`), and the
choices between values (`select_spec`, `keepWhere_spec`).
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

/-! ## Words and numbers -/

/-- A word's number is the number its bits hold. -/
theorem toNat_toWord (w : Nat) (f : Bits) : (toWord w f).toNat = number f w := by
  have h := number_testBit (toWord w f).toNat w
  rw [Nat.mod_eq_of_lt (toWord w f).isLt] at h
  rw [← h]
  exact number_congr w fun i hi => by
    show (toWord w f).getLsbD i = f i
    rw [getLsbD_toWord]; simp [hi]

theorem toNat_word (F : BuildState) (v : Nat → Bits) {w : Nat} (x : Vec w) :
    (F.word v x).toNat = valueOf F v x := toNat_toWord w _

/-- A value in limbs is its limbs' numbers, each at its place. -/
theorem Limbs.value_limbs (x : Limbs) (F : BuildState) (v : Nat → Bits) :
    x.value F v = valueOf F v x.limb0 + 2 ^ 64 * valueOf F v x.limb1 +
      2 ^ 128 * valueOf F v x.limb2 + 2 ^ 192 * valueOf F v x.limb3 := by
  have h₁ : number (x.bits F v) 255 = number (x.bits F v) 64 +
      2 ^ 64 * number (fun i => x.bits F v (i + 64)) 191 := number_add (x.bits F v) 64 191
  have h₂ : number (fun i => x.bits F v (i + 64)) 191 =
      number (fun i => x.bits F v (i + 64)) 64 +
        2 ^ 64 * number (fun i => x.bits F v (i + 64 + 64)) 127 :=
    number_add (fun i => x.bits F v (i + 64)) 64 127
  have h₃ : number (fun i => x.bits F v (i + 64 + 64)) 127 =
      number (fun i => x.bits F v (i + 64 + 64)) 64 +
        2 ^ 64 * number (fun i => x.bits F v (i + 64 + 64 + 64)) 63 :=
    number_add (fun i => x.bits F v (i + 64 + 64)) 64 63
  have e₀ : number (x.bits F v) 64 = valueOf F v x.limb0 :=
    number_congr 64 fun i hi => by
      simp [Limbs.bits, limbBit, hi, show ¬64 ≤ i from by omega, show ¬128 ≤ i from by omega,
        show ¬192 ≤ i from by omega]
  have e₁ : number (fun i => x.bits F v (i + 64)) 64 = valueOf F v x.limb1 :=
    number_congr 64 fun i hi => by
      simp [Limbs.bits, limbBit, show ¬i + 64 < 64 from by omega,
        show i + 64 < 64 + 64 from by omega, show ¬128 ≤ i + 64 from by omega,
        show ¬192 ≤ i + 64 from by omega]
  have e₂ : number (fun i => x.bits F v (i + 64 + 64)) 64 = valueOf F v x.limb2 :=
    number_congr 64 fun i hi => by
      simp [Limbs.bits, limbBit, show ¬i + 64 + 64 < 64 from by omega,
        show ¬i + 64 + 64 < 64 + 64 from by omega, show 128 ≤ i + 64 + 64 from by omega,
        show i + 64 + 64 < 128 + 64 from by omega, show ¬192 ≤ i + 64 + 64 from by omega,
        show i + 64 + 64 - 128 = i from by omega]
  have e₃ : number (fun i => x.bits F v (i + 64 + 64 + 64)) 63 = valueOf F v x.limb3 :=
    number_congr 63 fun i hi => by
      simp [Limbs.bits, limbBit, show ¬i + 64 + 64 + 64 < 64 from by omega,
        show ¬i + 64 + 64 + 64 < 64 + 64 from by omega,
        show ¬i + 64 + 64 + 64 < 128 + 64 from by omega,
        show 192 ≤ i + 64 + 64 + 64 from by omega, show i + 64 + 64 + 64 < 192 + 63 from by omega,
        show i + 64 + 64 + 64 - 192 = i from by omega]
  rw [e₀] at h₁
  rw [e₁, h₃, e₂, e₃] at h₂
  generalize number (fun i => x.bits F v (i + 64)) 191 = rest at h₁ h₂
  show number (x.bits F v) 255 = _
  rw [h₁, h₂]
  generalize valueOf F v x.limb0 = a
  generalize valueOf F v x.limb1 = b
  generalize valueOf F v x.limb2 = c
  generalize valueOf F v x.limb3 = d
  omega

/-- A word's bits, each ANDed with one bit, hold the word's number where the bit is set. -/
theorem number_and_bit' (b : Bool) (f g : Bits) (n : Nat) (h : ∀ i < n, g i = (f i && b)) :
    number g n = b.toNat * number f n := by
  cases b with
  | false => rw [number_zero n fun i hi => by rw [h i hi, Bool.and_false]]; simp
  | true => rw [number_congr n fun i hi => by rw [h i hi, Bool.and_true]]; simp

/-! ## Subtraction -/

theorem complement_spec {w : Nat} (x : Vec w) :
    ChipSpec (complement x) (fun r F v =>
      (F.word v r).toNat + (F.word v x).toNat = 2 ^ w - 1) := by
  unfold complement
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec w (2 ^ w - 1)) wf fun ones s wf => ?_
  refine ChipSpec.last (xor_spec x ones) wf fun r F v hones hr => ?_
  rw [toNat_word, toNat_word, valueOf, valueOf, hr, hones]
  exact number_inverted _ w

theorem complement_bits_spec {w : Nat} (x : Vec w) :
    ChipSpec (complement x) (fun r F v => ∀ i < w, F.val v r.expr i = !F.val v x.expr i) := by
  unfold complement
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec w (2 ^ w - 1)) wf fun ones s wf => ?_
  refine ChipSpec.last (xor_spec x ones) wf fun r F v hones hr i hi => ?_
  rw [hr, hones]
  dsimp only
  rw [Nat.testBit_two_pow_sub_one]
  simp [hi]

/-- The bits of a constant below `n`, each where `bit` is set, XORed into a word. -/
theorem scaledBits_spec (bit : Vec 1) (width value : Nat) : ∀ (n : Nat) (start : Vec width),
    ChipSpec ((List.range n).foldlM (fun word i =>
        if value.testBit i then do xor word (← place bit i width) else pure word) start)
      (fun r F v => ∀ i < width, F.val v r.expr i =
        (F.val v start.expr i ^^ (decide (i < n) && value.testBit i && F.val v bit.expr 0)))
  | 0, start => by
    simp only [List.range_zero, List.foldlM_nil]
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun F v i hi => by simp
  | n + 1, start => by
    rw [List.range_succ, List.foldlM_append]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (scaledBits_spec bit width value n start) wf fun word s wf => ?_
    by_cases hbit : value.testBit n
    · simp only [hbit, ↓reduceIte]
      refine ChipSpec.step (place_spec bit n width) wf fun placed s wf => ?_
      refine ChipSpec.last (xor_spec word placed) wf fun r F v hword hplaced hr i hi => ?_
      dsimp only at hword hplaced
      simp only [hr, hplaced, hword i hi]
      by_cases hlt : i < n
      · simp [hlt, show ¬n ≤ i from by omega, show i < n + 1 from by omega]
      · by_cases heq : i = n
        · subst heq; simp [hbit]
        · simp [hlt, show ¬i < n + 1 from by omega]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      refine ChipSpec.done wf fun F v hword i hi => ?_
      dsimp only at hword
      rw [hword i hi]
      by_cases hlt : i < n
      · simp [hlt, show i < n + 1 from by omega]
      · by_cases heq : i = n
        · subst heq; simp [hbit]
        · simp [hlt, show ¬i < n + 1 from by omega]

/-- `scaledConstant bit width value` holds the low `width` bits of `value` where `bit` is set, and
zero where it is not. -/
theorem scaledConstant_spec (bit : Vec 1) (width value : Nat) :
    ChipSpec (scaledConstant bit width value) (fun r F v =>
      (F.word v r).toNat = (F.val v bit.expr 0).toNat * (value % 2 ^ width)) := by
  unfold scaledConstant
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec width 0) wf fun zero s wf => ?_
  refine ChipSpec.last (scaledBits_spec bit width value width zero) wf fun r F v hzero hr => ?_
  rw [toNat_word, valueOf, ← number_testBit value width]
  exact number_and_bit' _ _ _ _ fun i hi => by rw [hr i hi, hzero]; simp [hi]

/-- A modulus, in the limbs `subtract` adds. -/
theorem modulus_limbs {p : Nat} (hp : p < 2 ^ 255) : p = p / 2 ^ (64 * 0) % 2 ^ 64 +
    2 ^ 64 * (p / 2 ^ (64 * 1) % 2 ^ 64) + 2 ^ 128 * (p / 2 ^ (64 * 2) % 2 ^ 64) +
    2 ^ 192 * (p / 2 ^ (64 * 3) % 2 ^ 63) := by
  omega

/-- `subtract`'s first row of additions: `x + ~y + 1`, with the carry out of the top. -/
theorem subtract_first {x0 x1 x2 x3 y0 y1 y2 y3 n0 n1 n2 n3 d0 d1 d2 d3 c0 c1 c2 c3 : Nat}
    (hn0 : n0 + y0 = 2 ^ 64 - 1) (hn1 : n1 + y1 = 2 ^ 64 - 1) (hn2 : n2 + y2 = 2 ^ 64 - 1)
    (hn3 : n3 + y3 = 2 ^ 63 - 1)
    (f0 : d0 + 2 ^ 64 * c0 = x0 + n0 + 1) (f1 : d1 + 2 ^ 64 * c1 = x1 + n1 + c0)
    (f2 : d2 + 2 ^ 64 * c2 = x2 + n2 + c1) (f3 : d3 + 2 ^ 63 * c3 = x3 + n3 + c2) :
    d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 + 2 ^ 192 * d3 + 2 ^ 255 * c3 +
        (y0 + 2 ^ 64 * y1 + 2 ^ 128 * y2 + 2 ^ 192 * y3) =
      x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 + 2 ^ 192 * x3 + 2 ^ 255 := by
  omega

/-- `subtract`'s second row of additions: the first row's sum plus `q`, modulo `2 ^ 255`. -/
theorem subtract_second {d0 d1 d2 d3 e0 e1 e2 e3 k0 k1 k2 q0 q1 q2 q3 : Nat}
    (he0 : e0 < 2 ^ 64) (he1 : e1 < 2 ^ 64) (he2 : e2 < 2 ^ 64)
    (g0 : e0 + 2 ^ 64 * k0 = d0 + q0 + 0) (g1 : e1 + 2 ^ 64 * k1 = d1 + q1 + k0)
    (g2 : e2 + 2 ^ 64 * k2 = d2 + q2 + k1) (g3 : e3 = (d3 + q3 + k2) % 2 ^ 63) :
    e0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 + 2 ^ 192 * e3 =
      (d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 + 2 ^ 192 * d3 +
        (q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3)) % 2 ^ 255 := by
  have hlow : e0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 + 2 ^ 192 * k2 =
      d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 + (q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2) := by omega
  have hbound : e0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 < 2 ^ 192 := by omega
  generalize e0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 = low at hlow hbound ⊢
  generalize d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 = dlow at hlow ⊢
  generalize q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 = qlow at hlow ⊢
  subst g3
  omega

/-- `subtract`, from its two rows: the sum is `x - y` modulo the prime. -/
theorem subtract_result {X Y D E c3 b p : Nat} (hc3 : c3 ≤ 1) (hb : b = 1 - c3)
    (hD : D + 2 ^ 255 * c3 + Y = X + 2 ^ 255) (hDlt : D < 2 ^ 255)
    (hE : E = (D + b * p) % 2 ^ 255) (hp : p < 2 ^ 255) (hX : X < p) (hY : Y < p) :
    E = (X + p - Y) % p := by
  subst hb
  have hc3' : c3 = 0 ∨ c3 = 1 := by omega
  rcases hc3' with rfl | rfl
  · simp only [Nat.sub_zero, Nat.one_mul] at hE
    have : E = X + p - Y := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hE
    have : X + p - Y = E + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Limbs of 64, 64, 64 and 63 bits hold a number below `2 ^ 255`. -/
theorem limbs_lt {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (hd : d < 2 ^ 63) : a + 2 ^ 64 * b + 2 ^ 128 * c + 2 ^ 192 * d < 2 ^ 255 := by
  omega

theorem toNat_bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

/-- A value in limbs is its limbs' words, each at its place. -/
theorem Limbs.value_words (x : Limbs) (F : BuildState) (v : Nat → Bits) :
    x.value F v = (F.word v x.limb0).toNat + 2 ^ 64 * (F.word v x.limb1).toNat +
      2 ^ 128 * (F.word v x.limb2).toNat + 2 ^ 192 * (F.word v x.limb3).toNat := by
  rw [toNat_word, toNat_word, toNat_word, toNat_word]
  exact x.value_limbs F v

/-- **Subtraction.** For `x` and `y` below the modulus `p`, `subtract p x y` is `x - y` modulo
it. -/
theorem subtract_spec {p : Nat} [Modulus p] (x y : Limbs) :
    ChipSpec (subtract p x y) (fun r F v => x.value F v < p → y.value F v < p →
      r.value F v = (x.value F v + p - y.value F v) % p) := by
  unfold subtract
  dsimp only
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.step (complement_spec y.limb0) wf fun n0 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec x.limb0 n0 one (by decide)) wf fun r s wf => ?_
  obtain ⟨d0, c0⟩ := r
  dsimp only
  refine ChipSpec.step (complement_spec y.limb1) wf fun n1 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec x.limb1 n1 c0 (by decide)) wf fun r s wf => ?_
  obtain ⟨d1, c1⟩ := r
  dsimp only
  refine ChipSpec.step (complement_spec y.limb2) wf fun n2 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec x.limb2 n2 c1 (by decide)) wf fun r s wf => ?_
  obtain ⟨d2, c2⟩ := r
  dsimp only
  refine ChipSpec.step (complement_spec y.limb3) wf fun n3 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec x.limb3 n3 c2 (by decide)) wf fun r s wf => ?_
  obtain ⟨d3, c3⟩ := r
  dsimp only
  refine ChipSpec.step (xor_spec c3 one) wf fun borrowed s wf => ?_
  refine ChipSpec.step (scaledConstant_spec borrowed 64 _) wf fun p0 s wf => ?_
  refine ChipSpec.step (constant_spec 1 0) wf fun zero s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec d0 p0 zero (by decide)) wf fun r s wf => ?_
  obtain ⟨e0, k0⟩ := r
  dsimp only
  refine ChipSpec.step (scaledConstant_spec borrowed 64 _) wf fun p1 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec d1 p1 k0 (by decide)) wf fun r s wf => ?_
  obtain ⟨e1, k1⟩ := r
  dsimp only
  refine ChipSpec.step (scaledConstant_spec borrowed 64 _) wf fun p2 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec d2 p2 k1 (by decide)) wf fun r s wf => ?_
  obtain ⟨e2, k2⟩ := r
  dsimp only
  refine ChipSpec.step (scaledConstant_spec borrowed 63 _) wf fun p3 s wf => ?_
  refine ChipSpec.step (addWithCarry_spec d3 p3 k2 (by decide)) wf fun e3 s wf => ?_
  refine ChipSpec.done wf fun F v hone hn0 f0 hn1 f1 hn2 f2 hn3 f3 hborrowed hp0 hzero g0 hp1 g1
    hp2 g2 hp3 g3 hX hY => ?_
  dsimp only at f0 f1 f2 f3 g0 g1 g2 g3 hp0 hp1 hp2 hp3
  have hp255 := Modulus.below p
  have hprime := modulus_limbs hp255
  have hb : (F.val v borrowed.expr 0).toNat = 1 - (F.val v c3.expr 0).toNat := by
    dsimp only at hborrowed hone
    rw [hborrowed, hone]
    cases h : F.val v c3.expr 0 <;> simp [h]
  have hone' : (F.val v one.expr 0).toNat = 1 := by rw [hone]; simp
  have hzero' : (F.val v zero.expr 0).toNat = 0 := by rw [hzero]; simp
  rw [hone'] at f0
  rw [hzero'] at g0
  rw [hp0] at g0
  rw [hp1] at g1
  rw [hp2] at g2
  rw [hp3] at g3
  rw [x.value_words F v] at hX ⊢
  rw [y.value_words F v] at hY ⊢
  show Limbs.value ⟨e0, e1, e2, e3⟩ F v = _
  rw [Limbs.value_words]
  have hd0 := (F.word v d0).isLt
  have hd1 := (F.word v d1).isLt
  have hd2 := (F.word v d2).isLt
  have hd3 := (F.word v d3).isLt
  have he0 := (F.word v e0).isLt
  have he1 := (F.word v e1).isLt
  have he2 := (F.word v e2).isLt
  have hc3 := toNat_bit_le (F.val v c3.expr 0)
  have hfirst := subtract_first hn0 hn1 hn2 hn3 f0 f1 f2 f3
  have hsecond := subtract_second he0 he1 he2 g0 g1 g2 g3
  generalize (F.val v borrowed.expr 0).toNat = b at hb hsecond
  have hscaled : b * (p / 2 ^ (64 * 0) % 2 ^ 64) +
      2 ^ 64 * (b * (p / 2 ^ (64 * 1) % 2 ^ 64)) +
      2 ^ 128 * (b * (p / 2 ^ (64 * 2) % 2 ^ 64)) +
      2 ^ 192 * (b * (p / 2 ^ (64 * 3) % 2 ^ 63)) = b * p := by
    generalize p / 2 ^ (64 * 0) % 2 ^ 64 = P0 at hprime ⊢
    generalize p / 2 ^ (64 * 1) % 2 ^ 64 = P1 at hprime ⊢
    generalize p / 2 ^ (64 * 2) % 2 ^ 64 = P2 at hprime ⊢
    generalize p / 2 ^ (64 * 3) % 2 ^ 63 = P3 at hprime ⊢
    rw [hprime]
    grind
  rw [hscaled] at hsecond
  exact subtract_result hc3 hb hfirst (limbs_lt hd0 hd1 hd2 hd3) hsecond hp255 hX hY

/-! ## The test for zero -/

/-- A number is zero exactly when none of its bits is set. -/
theorem number_eq_zero_iff (f : Bits) (n : Nat) : number f n = 0 ↔ ∀ i < n, f i = false :=
  ⟨fun h i hi => number_high_zero (m := 0) n (by rw [h]; decide) i (Nat.zero_le i) hi,
    number_zero n⟩

/-- Numbers are equal exactly when their bits are. -/
theorem number_eq_iff (f g : Bits) : ∀ n : Nat,
    number f n = number g n ↔ ∀ i < n, f i = g i
  | 0 => by simp [number]
  | n + 1 => by
    have hf := number_lt f n
    have hg := number_lt g n
    have ih := number_eq_iff f g n
    constructor
    · intro h i hi
      rw [number, number] at h
      have hbit : f n = g n := by
        cases hfn : f n <;> cases hgn : g n <;> simp [hfn, hgn] at h ⊢ <;> omega
      rw [hbit] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih.mp (by omega) i hlt
      · exact hbit
    · exact number_congr (n + 1)

theorem allOnes_spec : ∀ (fuel w : Nat) (x : Vec w), 0 < w → w ≤ fuel →
    ChipSpec (allOnes fuel w x) (fun r F v =>
      F.val v r.expr 0 = true ↔ ∀ i < w, F.val v x.expr i = true)
  | 0, w, x, hw, hfuel => by omega
  | fuel + 1, w, x, hw, hfuel => by
    unfold allOnes
    rw [ite_eq_right (show ¬w = 0 from by omega)]
    by_cases h1 : w = 1
    · subst h1
      rw [ite_eq_left rfl]
      exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun F v =>
        ⟨fun h i hi => by obtain rfl : i = 0 := by omega
                          exact h, fun h => h 0 (by decide)⟩
    · rw [ite_eq_right h1]
      dsimp only
      refine Logic.Spec.intro fun s wf _ => ?_
      refine ChipSpec.step (slice_spec x 0 (w / 2)) wf fun low s wf => ?_
      refine ChipSpec.step (slice_spec x (w / 2) (w / 2)) wf fun high s wf => ?_
      refine ChipSpec.step (and_spec low high) wf fun both s wf => ?_
      by_cases heven : w % 2 = 0
      · rw [ite_eq_left heven]
        refine ChipSpec.last (allOnes_spec fuel (w / 2) both (by omega) (by omega)) wf
          fun r F v hlow hhigh hboth hr => ?_
        dsimp only at hlow hhigh hboth hr
        rw [hr]
        constructor
        · intro h i hi
          by_cases hlt : i < w / 2
          · have := h i hlt
            rw [hboth i hlt, hlow, hhigh] at this
            simp only [Nat.add_zero, Bool.and_eq_true] at this
            exact this.1
          · have := h (i - w / 2) (by omega)
            rw [hboth _ (by omega), hlow, hhigh] at this
            simp only [Bool.and_eq_true] at this
            rw [show i - w / 2 + w / 2 = i from by omega] at this
            exact this.2
        · intro h i hi
          rw [hboth i hi, hlow, hhigh]
          simp [h i (by omega), h (i + w / 2) (by omega)]
      · rw [ite_eq_right heven]
        refine ChipSpec.step (slice_spec x (w - 1) 1) wf fun top s wf => ?_
        refine ChipSpec.step (place_spec top (w / 2) (w / 2 + 1)) wf fun odd s wf => ?_
        refine ChipSpec.step (place_spec both 0 (w / 2 + 1)) wf fun wide s wf => ?_
        refine ChipSpec.step (xor_spec wide odd) wf fun word s wf => ?_
        refine ChipSpec.last (allOnes_spec fuel (w / 2 + 1) word (by omega) (by omega)) wf
          fun r F v hlow hhigh hboth htop hodd hwide hword hr => ?_
        dsimp only at hlow hhigh hboth htop hodd hwide hword hr
        rw [hr]
        have hbit : ∀ i < w / 2, F.val v word.expr i =
            (F.val v x.expr i && F.val v x.expr (i + w / 2)) := fun i hi => by
          rw [hword, hwide, hodd]
          simp [hi, show ¬w / 2 ≤ i from by omega, hboth i hi, hlow, hhigh]
        have hlast : F.val v word.expr (w / 2) = F.val v x.expr (w - 1) := by
          rw [hword, hwide, hodd, htop]
          simp
        constructor
        · intro h i hi
          by_cases hlt : i < w / 2
          · have := h i (by omega)
            rw [hbit i hlt, Bool.and_eq_true] at this
            exact this.1
          · by_cases heq : i = w - 1
            · have := h (w / 2) (by omega)
              rw [hlast] at this
              rw [heq]; exact this
            · have := h (i - w / 2) (by omega)
              rw [hbit _ (by omega), Bool.and_eq_true,
                show i - w / 2 + w / 2 = i from by omega] at this
              exact this.2
        · intro h i hi
          by_cases hlt : i < w / 2
          · rw [hbit i hlt]; simp [h i (by omega), h (i + w / 2) (by omega)]
          · obtain rfl : i = w / 2 := by omega
            rw [hlast]; exact h _ (by omega)

/-- `isZeroWord limb` is 1 exactly when the limb's number is zero. -/
theorem isZeroWord_spec {w : Nat} (limb : Vec w) (hw : 0 < w) :
    ChipSpec (isZeroWord limb) (fun r F v =>
      F.val v r.expr 0 = true ↔ (F.word v limb).toNat = 0) := by
  unfold isZeroWord
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (complement_bits_spec limb) wf fun inverted s wf => ?_
  refine ChipSpec.last (allOnes_spec w w inverted hw (Nat.le_refl w)) wf
    fun r F v hinverted hr => ?_
  dsimp only at hinverted hr
  rw [hr, toNat_word, valueOf, number_eq_zero_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [hinverted i hi]
  cases F.val v limb.expr i <;> simp

/-- A value in limbs is zero exactly when every limb is. -/
theorem Limbs.value_eq_zero_iff (x : Limbs) (F : BuildState) (v : Nat → Bits) :
    x.value F v = 0 ↔ (F.word v x.limb0).toNat = 0 ∧ (F.word v x.limb1).toNat = 0 ∧
      (F.word v x.limb2).toNat = 0 ∧ (F.word v x.limb3).toNat = 0 := by
  rw [x.value_words F v]
  omega

/-- **The test for zero.** `isNonzero x` is 1 exactly when `x` is not zero. -/
theorem isNonzero_spec (x : Limbs) :
    ChipSpec (isNonzero x) (fun r F v => F.val v r.expr 0 = true ↔ x.value F v ≠ 0) := by
  unfold isNonzero
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (isZeroWord_spec x.limb0 (by decide)) wf fun z0 s wf => ?_
  refine ChipSpec.step (isZeroWord_spec x.limb1 (by decide)) wf fun z1 s wf => ?_
  refine ChipSpec.step (and_spec z0 z1) wf fun low s wf => ?_
  refine ChipSpec.step (isZeroWord_spec x.limb2 (by decide)) wf fun z2 s wf => ?_
  refine ChipSpec.step (isZeroWord_spec x.limb3 (by decide)) wf fun z3 s wf => ?_
  refine ChipSpec.step (and_spec z2 z3) wf fun high s wf => ?_
  refine ChipSpec.step (and_spec low high) wf fun all s wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.last (xor_spec all one) wf
    fun r F v h0 h1 hlow h2 h3 hhigh hall hone hr => ?_
  dsimp only at h0 h1 hlow h2 h3 hhigh hall hone hr
  have hzero : F.val v all.expr 0 = true ↔ x.value F v = 0 := by
    rw [x.value_eq_zero_iff F v, ← h0, ← h1, ← h2, ← h3, hall 0 (by decide),
      hlow 0 (by decide), hhigh 0 (by decide)]
    simp [and_assoc]
  rw [hr, hone]
  show (F.val v all.expr 0 ^^ Nat.testBit 1 0) = true ↔ ¬x.value F v = 0
  rw [← hzero]
  cases F.val v all.expr 0 <;> decide

/-! ## Equal values, choices and outputs -/

/-- Values in limbs are equal exactly when their limbs are. -/
theorem Limbs.value_eq_iff (x y : Limbs) (F : BuildState) (v : Nat → Bits) :
    x.value F v = y.value F v ↔ (F.word v x.limb0).toNat = (F.word v y.limb0).toNat ∧
      (F.word v x.limb1).toNat = (F.word v y.limb1).toNat ∧
      (F.word v x.limb2).toNat = (F.word v y.limb2).toNat ∧
      (F.word v x.limb3).toNat = (F.word v y.limb3).toNat := by
  rw [x.value_words F v, y.value_words F v]
  have a0 := (F.word v x.limb0).isLt
  have a1 := (F.word v x.limb1).isLt
  have a2 := (F.word v x.limb2).isLt
  have b0 := (F.word v y.limb0).isLt
  have b1 := (F.word v y.limb1).isLt
  have b2 := (F.word v y.limb2).isLt
  omega

/-- Two words' XOR is zero exactly when the words are equal. -/
theorem xorWord_zero_iff {F : BuildState} {v : Nat → Bits} {w : Nat} {r a b : Vec w}
    (h : F.val v r.expr = fun i => F.val v a.expr i ^^ F.val v b.expr i) :
    (F.word v r).toNat = 0 ↔ (F.word v a).toNat = (F.word v b).toNat := by
  rw [toNat_word, toNat_word, toNat_word, valueOf, valueOf, valueOf, number_eq_zero_iff,
    number_eq_iff]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  simp only [h]
  cases F.val v a.expr i <;> cases F.val v b.expr i <;> simp

/-- The XOR of two values, limb by limb, is zero exactly when the values are equal. -/
theorem xorLimbs_spec (x y : Limbs) :
    ChipSpec (Limbs.zipWithM xor x y) (fun r F v =>
      r.value F v = 0 ↔ x.value F v = y.value F v) := by
  unfold Limbs.zipWithM
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (xor_spec x.limb0 y.limb0) wf fun r0 s wf => ?_
  refine ChipSpec.step (xor_spec x.limb1 y.limb1) wf fun r1 s wf => ?_
  refine ChipSpec.step (xor_spec x.limb2 y.limb2) wf fun r2 s wf => ?_
  refine ChipSpec.step (xor_spec x.limb3 y.limb3) wf fun r3 s wf => ?_
  refine ChipSpec.done wf fun F v h0 h1 h2 h3 => ?_
  rw [Limbs.value_eq_zero_iff, x.value_eq_iff y F v, xorWord_zero_iff h0, xorWord_zero_iff h1,
    xorWord_zero_iff h2, xorWord_zero_iff h3]

theorem selectWord_spec {w : Nat} (choice : Vec 1) (set clear : Vec w) :
    ChipSpec (selectWord choice set clear) (fun r F v => (F.word v r).toNat =
      if F.val v choice.expr 0 then (F.word v set).toNat else (F.word v clear).toNat) := by
  unfold selectWord
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (broadcast_spec choice w) wf fun spread s wf => ?_
  refine ChipSpec.step (xor_spec set clear) wf fun difference s wf => ?_
  refine ChipSpec.step (and_spec spread difference) wf fun masked s wf => ?_
  refine ChipSpec.last (xor_spec clear masked) wf fun r F v hspread hdifference hmasked hr => ?_
  dsimp only at hspread hdifference hmasked hr
  rw [toNat_word, toNat_word, toNat_word, valueOf, valueOf, valueOf]
  have hbits : ∀ i < w, F.val v r.expr i =
      if F.val v choice.expr 0 then F.val v set.expr i else F.val v clear.expr i :=
    fun i hi => by
      simp only [hr, hmasked i hi, hspread, hdifference]
      cases F.val v choice.expr 0 <;> cases F.val v set.expr i <;>
        cases F.val v clear.expr i <;> rfl
  cases hc : F.val v choice.expr 0
  · exact number_congr w fun i hi => by rw [hbits i hi, hc]; rfl
  · exact number_congr w fun i hi => by rw [hbits i hi, hc]; rfl

/-- **The choice between two values.** -/
theorem select_spec (choice : Vec 1) (whenSet whenClear : Limbs) :
    ChipSpec (select choice whenSet whenClear) (fun r F v => r.value F v =
      if F.val v choice.expr 0 then whenSet.value F v else whenClear.value F v) := by
  unfold select Limbs.zipWithM
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (selectWord_spec choice whenSet.limb0 whenClear.limb0) wf
    fun r0 s wf => ?_
  refine ChipSpec.step (selectWord_spec choice whenSet.limb1 whenClear.limb1) wf
    fun r1 s wf => ?_
  refine ChipSpec.step (selectWord_spec choice whenSet.limb2 whenClear.limb2) wf
    fun r2 s wf => ?_
  refine ChipSpec.step (selectWord_spec choice whenSet.limb3 whenClear.limb3) wf
    fun r3 s wf => ?_
  refine ChipSpec.done wf fun F v h0 h1 h2 h3 => ?_
  dsimp only at h0 h1 h2 h3
  rw [Limbs.value_words, whenSet.value_words F v, whenClear.value_words F v, h0, h1, h2, h3]
  cases F.val v choice.expr 0 <;> rfl

theorem chooseWord_spec {w : Nat} (choice : Vec 1) (set clear : Vec w) :
    ChipSpec (chooseWord choice set clear) (fun r F v => (F.word v r).toNat =
      if F.val v choice.expr 0 then (F.word v set).toNat else (F.word v clear).toNat) := by
  unfold chooseWord
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (broadcast_spec choice w) wf fun spread s wf => ?_
  refine ChipSpec.step (xor_spec set clear) wf fun difference s wf => ?_
  refine ChipSpec.step (addCommitted_spec _ _) wf fun chosen s wf => ?_
  refine ChipSpec.step (xor_spec chosen clear) wf fun masked s wf => ?_
  refine ChipSpec.step (pushConstraint_spec spread difference masked) wf fun _ s wf => ?_
  refine ChipSpec.done wf fun F v hspread hdifference _ hmasked hrow => ?_
  dsimp only at hspread hdifference hmasked hrow
  rw [toNat_word, toNat_word, toNat_word, valueOf, valueOf, valueOf]
  have hbits : ∀ i < w, F.val v chosen.expr i =
      if F.val v choice.expr 0 then F.val v set.expr i else F.val v clear.expr i :=
    fun i hi => by
      have h := hrow i hi
      simp only [hspread, hdifference, hmasked] at h
      revert h
      cases F.val v choice.expr 0 <;> cases F.val v set.expr i <;>
        cases F.val v clear.expr i <;> cases F.val v chosen.expr i <;> simp
  cases hc : F.val v choice.expr 0
  · exact number_congr w fun i hi => by rw [hbits i hi, hc]; rfl
  · exact number_congr w fun i hi => by rw [hbits i hi, hc]; rfl

/-- **The choice between two values, committed.** -/
theorem choose_spec (choice : Vec 1) (whenSet whenClear : Limbs) :
    ChipSpec (choose choice whenSet whenClear) (fun r F v => r.value F v =
      if F.val v choice.expr 0 then whenSet.value F v else whenClear.value F v) := by
  unfold choose Limbs.zipWithM
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (chooseWord_spec choice whenSet.limb0 whenClear.limb0) wf
    fun r0 s wf => ?_
  refine ChipSpec.step (chooseWord_spec choice whenSet.limb1 whenClear.limb1) wf
    fun r1 s wf => ?_
  refine ChipSpec.step (chooseWord_spec choice whenSet.limb2 whenClear.limb2) wf
    fun r2 s wf => ?_
  refine ChipSpec.step (chooseWord_spec choice whenSet.limb3 whenClear.limb3) wf
    fun r3 s wf => ?_
  refine ChipSpec.done wf fun F v h0 h1 h2 h3 => ?_
  dsimp only at h0 h1 h2 h3
  rw [Limbs.value_words, whenSet.value_words F v, whenClear.value_words F v, h0, h1, h2, h3]
  cases F.val v choice.expr 0 <;> rfl

/-- A number below `2^255` is its limbs. -/
theorem constant_limbs {n : Nat} (hn : n < 2 ^ 255) : n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64 % 2 ^ 64) +
    2 ^ 128 * (n / 2 ^ 128 % 2 ^ 64) + 2 ^ 192 * (n / 2 ^ 192 % 2 ^ 63) = n := by
  omega

/-- **A constant in limbs** holds the constant. -/
theorem constantLimbs_spec (n : Nat) (hn : n < 2 ^ 255) :
    ChipSpec (constantLimbs n) (fun r F v => r.value F v = n) := by
  unfold constantLimbs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec 64 n) wf fun l0 s wf => ?_
  refine ChipSpec.step (constant_spec 64 _) wf fun l1 s wf => ?_
  refine ChipSpec.step (constant_spec 64 _) wf fun l2 s wf => ?_
  refine ChipSpec.step (constant_spec 63 _) wf fun l3 s wf => ?_
  refine ChipSpec.done wf fun F v h0 h1 h2 h3 => ?_
  show Limbs.value ⟨l0, l1, l2, l3⟩ F v = n
  have hconst : ∀ {w : Nat} {l : Vec w} {c : Nat},
      (F.val v l.expr = fun i => c.testBit i) → (F.word v l).toNat = c % 2 ^ w :=
    fun h => by rw [toNat_word, valueOf, h]; exact number_testBit _ _
  rw [Limbs.value_words, hconst h0, hconst h1, hconst h2, hconst h3]
  exact constant_limbs hn

/-! ## Addition -/

/-- `2^255 - p`, in the limbs `addField` adds. -/
theorem complement_limbs {p : Nat} (hp : p < 2 ^ 255) (hpos : 0 < p) :
    (2 ^ 255 - p) / 2 ^ (64 * 0) % 2 ^ 64 +
    2 ^ 64 * ((2 ^ 255 - p) / 2 ^ (64 * 1) % 2 ^ 64) +
    2 ^ 128 * ((2 ^ 255 - p) / 2 ^ (64 * 2) % 2 ^ 64) +
    2 ^ 192 * ((2 ^ 255 - p) / 2 ^ (64 * 3) % 2 ^ 63) + p = 2 ^ 255 := by
  omega

/-- A row of four limb additions with carries, as one addition with the carry out of the top. -/
theorem add_row {x0 x1 x2 x3 y0 y1 y2 y3 s0 s1 s2 s3 c0 c1 c2 c3 : Nat}
    (f0 : s0 + 2 ^ 64 * c0 = x0 + y0 + 0) (f1 : s1 + 2 ^ 64 * c1 = x1 + y1 + c0)
    (f2 : s2 + 2 ^ 64 * c2 = x2 + y2 + c1) (f3 : s3 + 2 ^ 63 * c3 = x3 + y3 + c2) :
    s0 + 2 ^ 64 * s1 + 2 ^ 128 * s2 + 2 ^ 192 * s3 + 2 ^ 255 * c3 =
      x0 + 2 ^ 64 * x1 + 2 ^ 128 * x2 + 2 ^ 192 * x3 +
        (y0 + 2 ^ 64 * y1 + 2 ^ 128 * y2 + 2 ^ 192 * y3) := by
  omega

/-- `addField`, from its two rows: the result is `x + y` modulo the prime. -/
theorem add_result {X Y A B R L k k' p : Nat} (hk : k ≤ 1) (hk' : k' ≤ 1)
    (hA : A + 2 ^ 255 * k = X + Y) (hB : B + 2 ^ 255 * k' = A + L) (hL : L + p = 2 ^ 255)
    (hAlt : A < 2 ^ 255) (hBlt : B < 2 ^ 255) (hX : X < p) (hY : Y < p)
    (hR : R = if (k = 1) ≠ (k' = 1) then B else A) : R = (X + Y) % p := by
  have hk₁ : k = 0 ∨ k = 1 := by omega
  have hk₂ : k' = 0 ∨ k' = 1 := by omega
  rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> simp at hR
  · subst hR
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · subst hR
    have : X + Y = R + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · subst hR
    have : X + Y = R + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · omega

/-- **Addition.** For `x` and `y` below the modulus `p`, `addField p x y` is `x + y` modulo
it. -/
theorem addField_spec {p : Nat} [Modulus p] (x y : Limbs) :
    ChipSpec (addField p x y) (fun r F v => x.value F v < p → y.value F v < p →
      r.value F v = (x.value F v + y.value F v) % p) := by
  unfold addField
  dsimp only
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec 1 0) wf fun zero s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec x.limb0 y.limb0 zero (by decide)) wf fun r s wf => ?_
  obtain ⟨s0, c0⟩ := r
  dsimp only
  refine ChipSpec.step (addWithCarryOut_spec x.limb1 y.limb1 c0 (by decide)) wf fun r s wf => ?_
  obtain ⟨s1, c1⟩ := r
  dsimp only
  refine ChipSpec.step (addWithCarryOut_spec x.limb2 y.limb2 c1 (by decide)) wf fun r s wf => ?_
  obtain ⟨s2, c2⟩ := r
  dsimp only
  refine ChipSpec.step (addWithCarryOut_spec x.limb3 y.limb3 c2 (by decide)) wf fun r s wf => ?_
  obtain ⟨s3, carried⟩ := r
  dsimp only
  refine ChipSpec.step (constant_spec 64 _) wf fun l0 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec s0 l0 zero (by decide)) wf fun r s wf => ?_
  obtain ⟨b0, d0⟩ := r
  dsimp only
  refine ChipSpec.step (constant_spec 64 _) wf fun l1 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec s1 l1 d0 (by decide)) wf fun r s wf => ?_
  obtain ⟨b1, d1⟩ := r
  dsimp only
  refine ChipSpec.step (constant_spec 64 _) wf fun l2 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec s2 l2 d1 (by decide)) wf fun r s wf => ?_
  obtain ⟨b2, d2⟩ := r
  dsimp only
  refine ChipSpec.step (constant_spec 63 _) wf fun l3 s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec s3 l3 d2 (by decide)) wf fun r s wf => ?_
  obtain ⟨b3, reached⟩ := r
  dsimp only
  refine ChipSpec.step (xor_spec carried reached) wf fun over s wf => ?_
  refine ChipSpec.last (choose_spec over ⟨b0, b1, b2, b3⟩ ⟨s0, s1, s2, s3⟩) wf
    fun r F v hzero f0 f1 f2 f3 hl0 g0 hl1 g1 hl2 g2 hl3 g3 hover hr hX hY => ?_
  dsimp only at f0 f1 f2 f3 g0 g1 g2 g3 hl0 hl1 hl2 hl3 hover hr
  have hzero' : (F.val v zero.expr 0).toNat = 0 := by rw [hzero]; simp
  have hconst : ∀ {w : Nat} {l : Vec w} {c : Nat},
      (F.val v l.expr = fun i => c.testBit i) → (F.word v l).toNat = c % 2 ^ w :=
    fun h => by rw [toNat_word, valueOf, h]; exact number_testBit _ _
  rw [hzero'] at f0 g0
  rw [hconst hl0] at g0
  rw [hconst hl1] at g1
  rw [hconst hl2] at g2
  rw [hconst hl3] at g3
  have hA := add_row f0 f1 f2 f3
  have hB := add_row g0 g1 g2 g3
  rw [← x.value_words F v, ← y.value_words F v] at hA
  have hAlt := limbs_lt (F.word v s0).isLt (F.word v s1).isLt (F.word v s2).isLt
    (F.word v s3).isLt
  have hBlt := limbs_lt (F.word v b0).isLt (F.word v b1).isLt (F.word v b2).isLt
    (F.word v b3).isLt
  rw [hr, Limbs.value_words ⟨b0, b1, b2, b3⟩, Limbs.value_words ⟨s0, s1, s2, s3⟩]
  refine add_result (toNat_bit_le (F.val v carried.expr 0)) (toNat_bit_le (F.val v reached.expr 0))
    hA hB (complement_limbs (Modulus.below p) (Nat.lt_of_le_of_lt (Nat.zero_le _) hX)) hAlt
    hBlt hX hY ?_
  simp only [hover]
  cases F.val v carried.expr 0 <;> cases F.val v reached.expr 0 <;> simp

theorem keepWord_spec {w : Nat} (keep : Vec 1) (limb : Vec w) :
    ChipSpec (keepWord keep limb) (fun r F v =>
      (F.word v r).toNat = (F.val v keep.expr 0).toNat * (F.word v limb).toNat) := by
  unfold keepWord
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (broadcast_spec keep w) wf fun spread s wf => ?_
  refine ChipSpec.last (and_spec spread limb) wf fun r F v hspread hr => ?_
  dsimp only at hspread hr
  rw [toNat_word, toNat_word, valueOf, valueOf]
  exact number_and_bit _ _ _ _ fun i hi => by rw [hr i hi, hspread]

/-- **A value kept or zeroed.** -/
theorem keepWhere_spec (keep : Vec 1) (x : Limbs) :
    ChipSpec (keepWhere keep x) (fun r F v => r.value F v =
      if F.val v keep.expr 0 then x.value F v else 0) := by
  unfold keepWhere Limbs.mapM
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (keepWord_spec keep x.limb0) wf fun r0 s wf => ?_
  refine ChipSpec.step (keepWord_spec keep x.limb1) wf fun r1 s wf => ?_
  refine ChipSpec.step (keepWord_spec keep x.limb2) wf fun r2 s wf => ?_
  refine ChipSpec.step (keepWord_spec keep x.limb3) wf fun r3 s wf => ?_
  refine ChipSpec.done wf fun F v h0 h1 h2 h3 => ?_
  dsimp only at h0 h1 h2 h3
  rw [Limbs.value_words, x.value_words F v, h0, h1, h2, h3]
  cases F.val v keep.expr 0 <;> simp

/-- **Equality where a guard is set.** -/
theorem assertLimbsEqualWhere_spec (guard : Vec 1) (x y : Limbs) :
    ChipSpec (assertLimbsEqualWhere guard x y) (fun _ F v =>
      F.val v guard.expr 0 = true → x.value F v = y.value F v) := by
  have hword : ∀ {F : BuildState} {v : Nat → Bits} {w : Nat} {a b : Vec w},
      (∀ i < w, F.val v a.expr i = F.val v b.expr i) →
        (F.word v a).toNat = (F.word v b).toNat := fun h => by
    rw [toNat_word, toNat_word]; exact number_congr _ h
  unfold assertLimbsEqualWhere
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (assertEqualWhere_spec guard x.limb0 y.limb0) wf fun _ s wf => ?_
  refine ChipSpec.step (assertEqualWhere_spec guard x.limb1 y.limb1) wf fun _ s wf => ?_
  refine ChipSpec.step (assertEqualWhere_spec guard x.limb2 y.limb2) wf fun _ s wf => ?_
  refine ChipSpec.last (assertEqualWhere_spec guard x.limb3 y.limb3) wf
    fun _ F v h0 h1 h2 h3 hguard => ?_
  rw [x.value_eq_iff y F v]
  exact ⟨hword (h0 hguard), hword (h1 hguard), hword (h2 hguard), hword (h3 hguard)⟩

/-- The number whose limbs' bits are `limb 0` to `limb 3`, as its limbs' words. -/
theorem limbsValue_words (limb : Nat → Bits) :
    limbsValue limb = (toWord 64 (limb 0)).toNat + 2 ^ 64 * (toWord 64 (limb 1)).toNat +
      2 ^ 128 * (toWord 64 (limb 2)).toNat + 2 ^ 192 * (toWord 63 (limb 3)).toNat := by
  have h₁ : number (limbsBits limb) 255 = number (limbsBits limb) 64 +
      2 ^ 64 * number (fun i => limbsBits limb (i + 64)) 191 := number_add _ 64 191
  have h₂ : number (fun i => limbsBits limb (i + 64)) 191 =
      number (fun i => limbsBits limb (i + 64)) 64 +
        2 ^ 64 * number (fun i => limbsBits limb (i + 64 + 64)) 127 :=
    number_add (fun i => limbsBits limb (i + 64)) 64 127
  have h₃ : number (fun i => limbsBits limb (i + 64 + 64)) 127 =
      number (fun i => limbsBits limb (i + 64 + 64)) 64 +
        2 ^ 64 * number (fun i => limbsBits limb (i + 64 + 64 + 64)) 63 :=
    number_add (fun i => limbsBits limb (i + 64 + 64)) 64 63
  have e₀ : number (limbsBits limb) 64 = number (limb 0) 64 :=
    number_congr 64 fun i hi => by
      simp [limbsBits, show i < 255 from by omega, show i / 64 = 0 from by omega,
        show i % 64 = i from by omega]
  have e₁ : number (fun i => limbsBits limb (i + 64)) 64 = number (limb 1) 64 :=
    number_congr 64 fun i hi => by
      simp [limbsBits, show i + 64 < 255 from by omega, show (i + 64) / 64 = 1 from by omega,
        show i % 64 = i from by omega]
  have e₂ : number (fun i => limbsBits limb (i + 64 + 64)) 64 = number (limb 2) 64 :=
    number_congr 64 fun i hi => by
      simp [limbsBits, show i + 64 + 64 < 255 from by omega,
        show (i + 64 + 64) / 64 = 2 from by omega, show i % 64 = i from by omega]
  have e₃ : number (fun i => limbsBits limb (i + 64 + 64 + 64)) 63 = number (limb 3) 63 :=
    number_congr 63 fun i hi => by
      simp [limbsBits, show i + 64 + 64 + 64 < 255 from by omega,
        show (i + 64 + 64 + 64) / 64 = 3 from by omega, show i % 64 = i from by omega]
  rw [e₀] at h₁
  rw [e₁, h₃, e₂, e₃] at h₂
  generalize number (fun i => limbsBits limb (i + 64)) 191 = rest at h₁ h₂
  rw [toNat_toWord, toNat_toWord, toNat_toWord, toNat_toWord]
  show number (limbsBits limb) 255 = _
  rw [h₁, h₂]
  generalize number (limb 0) 64 = a
  generalize number (limb 1) 64 = b
  generalize number (limb 2) 64 = c
  generalize number (limb 3) 63 = d
  omega

/-- The limbs of `x` are the outputs `name0` to `name3`. -/
def Limbs.NamedOutput (x : Limbs) (name : String) (F : BuildState) (v : Nat → Bits) : Prop :=
  F.Output v (name ++ "0") x.limb0 ∧ F.Output v (name ++ "1") x.limb1 ∧
    F.Output v (name ++ "2") x.limb2 ∧ F.Output v (name ++ "3") x.limb3

theorem Limbs.output_spec (name : String) (x : Limbs) :
    ChipSpec (x.output name) (fun _ F v => x.NamedOutput name F v) := by
  unfold Limbs.output
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (Arithmetization.output_spec _ x.limb0) wf fun _ s wf => ?_
  refine ChipSpec.step (Arithmetization.output_spec _ x.limb1) wf fun _ s wf => ?_
  refine ChipSpec.step (Arithmetization.output_spec _ x.limb2) wf fun _ s wf => ?_
  refine ChipSpec.last (Arithmetization.output_spec _ x.limb3) wf
    fun _ F v h0 h1 h2 h3 => ⟨h0, h1, h2, h3⟩

/-- The value in a chip's vectors `name0` to `name3`, found by `id`, on committed vectors `v`. -/
def chipValue (v : Nat → Bits) (id : String → Nat) (name : String) : Nat :=
  limbsValue fun limb => v (id (name ++ toString limb))

/-- The value of limbs that are named outputs of the state a chip finishes as is the value of
the chip's outputs of those names. -/
theorem Limbs.NamedOutput.value {x : Limbs} {name : String} {F : BuildState} {v : Nat → Bits}
    {chip : Chip} (h : x.NamedOutput name F v) (hF : F.finish = chip)
    (hsound : chip.Sound = true) :
    x.value F v = chipValue v chip.output name := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold chipValue
  have t0 : toString (0 : Nat) = "0" := by decide
  have t1 : toString (1 : Nat) = "1" := by decide
  have t2 : toString (2 : Nat) = "2" := by decide
  have t3 : toString (3 : Nat) = "3" := by decide
  rw [limbsValue_words, x.value_words F v, t0, t1, t2, t3, h0.word hF hsound, h1.word hF hsound,
    h2.word hF hsound, h3.word hF hsound]

end Gadgets.FieldProduct
