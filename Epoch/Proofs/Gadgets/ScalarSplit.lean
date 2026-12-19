import Epoch.Gadgets.ScalarSplit
import Epoch.Proofs.Gadgets.Chord
import Epoch.Proofs.Gadgets.FieldValue

/-!
# The scalar split chip, proved

Where the scalar split chip's constraints hold, its values satisfy `SplitRelation`: the check
`w₁ + λ w₂ = k (w₃ + λ w₄)` modulo the group's order but for its three products, with `w₃` and
`w₄` not both zero (`split_sound`).
-/

namespace Gadgets.ScalarSplit

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord Pallas

/-- The scalar modulus is a modulus of the product's checks. -/
instance : Modulus scalarModulus where
  top := by decide +kernel
  low := by decide +kernel
  digits := by decide +kernel
  digitsLow := by decide +kernel

/-- A sub-scalar `2 E - (2^65 - 1) - e`, modulo `q`. -/
def subValue (q E e : Nat) : Nat := (((E + E) % q + q - (2 ^ 65 - 1)) % q + q - e) % q

/-- What the chip's constraints say of its values, for the sub-scalars `w₁` to `w₄` modulo `q`,
the products `s = λ w₂`, `t = λ w₄` and `r = k (w₃ + λ w₄)` it is given, and what it gives out:
`second` and `fourth` are `w₂` and `w₄`, `combined` is `w₃ + t`, `r` is `w₁ + s`, and `w₃` and
`w₄` are not both zero. -/
def SplitRelation (q w₁ w₂ w₃ w₄ s t r second fourth combined : Nat) : Prop :=
  second = w₂ ∧ fourth = w₄ ∧ combined = (w₃ + t) % q ∧ r = (w₁ + s) % q ∧ ¬(w₃ = 0 ∧ w₄ = 0)

/-- A word whose bit 0 is `b` and whose other bits are zero holds `b`. -/
theorem number_bit {f : Bits} {b : Bool} (n : Nat) (h0 : f 0 = b)
    (h : ∀ i, 0 < i → i < 1 + n → f i = false) : number f (1 + n) = b.toNat := by
  rw [number_add f 1 n, number_one, h0,
    number_zero n fun i hi => h (i + 1) (Nat.succ_pos i) (by omega)]
  omega

theorem limbsOf_spec (low high : Vec 64) :
    ChipSpec (limbsOf low high) (fun r F v =>
      r.value F v = valueOf F v low + 2 ^ 64 * valueOf F v high) := by
  unfold limbsOf
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec 64 0) wf fun zero s wf => ?_
  refine ChipSpec.step (constant_spec 63 0) wf fun zero' s wf => ?_
  refine ChipSpec.done wf fun F v hzero hzero' => ?_
  show Limbs.value ⟨low, high, zero, zero'⟩ F v = _
  have h₂ : valueOf F v zero = 0 := by
    rw [valueOf, hzero]; exact number_zero 64 fun i _ => Nat.zero_testBit i
  have h₃ : valueOf F v zero' = 0 := by
    rw [valueOf, hzero']; exact number_zero 63 fun i _ => Nat.zero_testBit i
  rw [Limbs.value_words, toNat_word, toNat_word, toNat_word, toNat_word, h₂, h₃]
  dsimp only
  omega

/-- The sub-scalar's arithmetic, from its three field operations. -/
theorem subValue_of_steps {q E e big low offset twice shifted result : Nat} (hq : 2 ^ 254 ≤ q)
    (hE : E < 2 ^ 65) (he : e ≤ 1) (hbig : big = E) (hlow : low = e)
    (hoffset : offset = 2 ^ 65 - 1)
    (htwice : big < q → big < q → twice = (big + big) % q)
    (hshifted : twice < q → offset < q → shifted = (twice + q - offset) % q)
    (hresult : shifted < q → low < q → result = (shifted + q - low) % q) :
    result = subValue q E e := by
  subst hbig hlow hoffset
  have hpos : 0 < q := by omega
  have h₁ := htwice (by omega) (by omega)
  have h₂ := hshifted (h₁ ▸ Nat.mod_lt _ hpos) (by omega)
  have h₃ := hresult (h₂ ▸ Nat.mod_lt _ hpos) (by omega)
  rw [h₃, h₂, h₁]
  rfl

/-- **A sub-scalar.** `subScalar digits ends` is `2 E - (2^65 - 1) - e` modulo the scalar
modulus, for `E` the digits with bit 0 of `ends` above them and `e` bit 1 of `ends`. -/
theorem subScalar_spec (digits : Vec 64) (ends : Vec 2) :
    ChipSpec (subScalar digits ends) (fun r F v => r.value F v = subValue scalarModulus
      (valueOf F v digits + 2 ^ 64 * (F.val v ends.expr 0).toNat) (F.val v ends.expr 1).toNat) := by
  unfold subScalar
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec 64 0) wf fun zero s wf => ?_
  refine ChipSpec.step (slice_spec ends 0 1) wf fun top s wf => ?_
  refine ChipSpec.step (place_spec top 0 64) wf fun topWord s wf => ?_
  refine ChipSpec.step (limbsOf_spec digits topWord) wf fun big s wf => ?_
  refine ChipSpec.step (slice_spec ends 1 1) wf fun e s wf => ?_
  refine ChipSpec.step (place_spec e 0 64) wf fun eWord s wf => ?_
  refine ChipSpec.step (limbsOf_spec eWord zero) wf fun low s wf => ?_
  refine ChipSpec.step (constant_spec 64 (2 ^ 64 - 1)) wf fun ones s wf => ?_
  refine ChipSpec.step (constant_spec 64 1) wf fun unit s wf => ?_
  refine ChipSpec.step (limbsOf_spec ones unit) wf fun offset s wf => ?_
  refine ChipSpec.step (addField_spec big big) wf fun twice s wf => ?_
  refine ChipSpec.step (subtract_spec twice offset) wf fun shifted s wf => ?_
  refine ChipSpec.last (subtract_spec shifted low) wf
    fun r F v hzero htop htopWord hbig he heWord hlow hones hunit hoffset htwice hshifted
      hresult => ?_
  have hbit : ∀ (word : Vec 64) (bit : Vec 1) (k : Nat),
      (F.val v word.expr = fun i => decide (0 ≤ i ∧ i < 0 + 1) && F.val v bit.expr (i - 0)) →
      (F.val v bit.expr = fun i => F.val v ends.expr (i + k)) →
      valueOf F v word = (F.val v ends.expr k).toNat := fun word bit k hw hb => by
    rw [valueOf, hw, hb]
    refine number_bit 63 (by simp) fun i hi _ => ?_
    simp [show ¬ i < 0 + 1 from by omega]
  have hzero' : valueOf F v zero = 0 := by
    rw [valueOf, hzero]; exact number_zero 64 fun i _ => Nat.zero_testBit i
  have hones' : valueOf F v ones = 2 ^ 64 - 1 := by
    rw [valueOf, hones, number_testBit]
  have hunit' : valueOf F v unit = 1 := by
    rw [valueOf, hunit, number_testBit]
  dsimp only at hbig hlow hoffset htwice hshifted hresult
  rw [hbit topWord top 0 htopWord htop] at hbig
  rw [hbit eWord e 1 heWord he, hzero'] at hlow
  rw [hones', hunit'] at hoffset
  exact subValue_of_steps Modulus.top
    (by
      have := number_lt (F.val v digits.expr) 64
      have := toNat_bit_le (F.val v ends.expr 0)
      rw [valueOf]; omega)
    (toNat_bit_le _) hbig (by rw [hlow]; omega) (by rw [hoffset]) htwice hshifted hresult

/-- The 65-bit `E` of a sub-scalar: the 64 bits of `digits`, with bit 0 of `ends` above them. -/
def bigOf (digits ends : Bits) : Nat := number digits 64 + 2 ^ 64 * (ends 0).toNat

/-- A sub-scalar modulo the scalar modulus, from its `digits` and `ends`. -/
def subOf (digits ends : Bits) : Nat :=
  subValue scalarModulus (bigOf digits ends) (ends 1).toNat

/-- The chip's flags and sums give `SplitRelation`. -/
theorem splitRelation_of_flags {q w₁ w₂ w₃ w₄ s t r second fourth combined left : Nat}
    {nonzero₃ nonzero₄ : Bool} (h₂ : second = w₂) (h₄ : fourth = w₄)
    (hcombined : combined = (w₃ + t) % q) (hleft : left = (w₁ + s) % q) (hequal : left = r)
    (hnonzero₃ : nonzero₃ = true ↔ w₃ ≠ 0) (hnonzero₄ : nonzero₄ = true ↔ w₄ ≠ 0)
    (hreject : (!nonzero₃ && !nonzero₄) = false) :
    SplitRelation q w₁ w₂ w₃ w₄ s t r second fourth combined := by
  refine ⟨h₂, h₄, hcombined, hequal ▸ hleft, fun ⟨h3, h4⟩ => ?_⟩
  cases hn₃ : nonzero₃ <;> cases hn₄ : nonzero₄ <;> simp_all

-- The modulus stays a name.
attribute [local irreducible] scalarModulus in
/-- **The scalar split chip's program.** For products `s` and `t` below the scalar modulus, its
values satisfy `SplitRelation`. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ (d₁ d₂ d₃ d₄ : Vec 64) (n₁ n₂ n₃ n₄ : Vec 2)
        (s t r second fourth combined : Limbs),
      F.Input v "digits1" d₁ ∧ F.Input v "digits2" d₂ ∧ F.Input v "digits3" d₃ ∧
        F.Input v "digits4" d₄ ∧ F.Input v "ends1" n₁ ∧ F.Input v "ends2" n₂ ∧
        F.Input v "ends3" n₃ ∧ F.Input v "ends4" n₄ ∧ s.Named "lambda_second" F v ∧
        t.Named "lambda_fourth" F v ∧ r.Named "scaled" F v ∧
        second.NamedOutput "second" F v ∧ fourth.NamedOutput "fourth" F v ∧
        combined.NamedOutput "combined" F v ∧
        (s.value F v < scalarModulus → t.value F v < scalarModulus →
          SplitRelation scalarModulus (subOf (F.val v d₁.expr) (F.val v n₁.expr))
            (subOf (F.val v d₂.expr) (F.val v n₂.expr))
            (subOf (F.val v d₃.expr) (F.val v n₃.expr))
            (subOf (F.val v d₄.expr) (F.val v n₄.expr)) (s.value F v) (t.value F v)
            (r.value F v) (second.value F v) (fourth.value F v) (combined.value F v))) := by
  unfold program inputs checks
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (input_spec "digits1" 64) wf fun d₁ st wf => ?_
  refine ChipSpec.step (input_spec "digits2" 64) wf fun d₂ st wf => ?_
  refine ChipSpec.step (input_spec "digits3" 64) wf fun d₃ st wf => ?_
  refine ChipSpec.step (input_spec "digits4" 64) wf fun d₄ st wf => ?_
  refine ChipSpec.step (input_spec "ends1" 2) wf fun n₁ st wf => ?_
  refine ChipSpec.step (input_spec "ends2" 2) wf fun n₂ st wf => ?_
  refine ChipSpec.step (input_spec "ends3" 2) wf fun n₃ st wf => ?_
  refine ChipSpec.step (input_spec "ends4" 2) wf fun n₄ st wf => ?_
  refine ChipSpec.step (limbs_spec "lambda_second") wf fun s st wf => ?_
  refine ChipSpec.step (limbs_spec "lambda_fourth") wf fun t st wf => ?_
  refine ChipSpec.step (limbs_spec "scaled") wf fun r st wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one st wf => ?_
  refine ChipSpec.step (subScalar_spec d₁ n₁) wf fun first st wf => ?_
  refine ChipSpec.step (subScalar_spec d₂ n₂) wf fun second st wf => ?_
  refine ChipSpec.step (subScalar_spec d₃ n₃) wf fun third st wf => ?_
  refine ChipSpec.step (subScalar_spec d₄ n₄) wf fun fourth st wf => ?_
  refine ChipSpec.step (isNonzero_spec third) wf fun nonzero₃ st wf => ?_
  refine ChipSpec.step (xor_spec nonzero₃ one) wf fun zero₃ st wf => ?_
  refine ChipSpec.step (isNonzero_spec fourth) wf fun nonzero₄ st wf => ?_
  refine ChipSpec.step (xor_spec nonzero₄ one) wf fun zero₄ st wf => ?_
  refine ChipSpec.step (assertAndZero_spec zero₃ zero₄) wf fun _ st wf => ?_
  refine ChipSpec.step (addField_spec third t) wf fun combined st wf => ?_
  refine ChipSpec.step (addField_spec first s) wf fun left st wf => ?_
  refine ChipSpec.step (assertLimbsEqualWhere_spec one left r) wf fun _ st wf => ?_
  refine ChipSpec.step (Limbs.output_spec "second" second) wf fun _ st wf => ?_
  refine ChipSpec.step (Limbs.output_spec "fourth" fourth) wf fun _ st wf => ?_
  refine ChipSpec.last (Limbs.output_spec "combined" combined) wf
    fun _ F v hd₁ hd₂ hd₃ hd₄ hn₁ hn₂ hn₃ hn₄ hs ht hr hone e₁ e₂ e₃ e₄ hnonzero₃ hzero₃
      hnonzero₄ hzero₄ hreject hcombined hleft hequal o₂ o₄ oc => ?_
  refine ⟨d₁, d₂, d₃, d₄, n₁, n₂, n₃, n₄, s, t, r, second, fourth, combined, hd₁, hd₂, hd₃, hd₄,
    hn₁, hn₂, hn₃, hn₄, hs, ht, hr, o₂, o₄, oc, fun hS hT => ?_⟩
  dsimp only at hone e₁ e₂ e₃ e₄ hzero₃ hzero₄ hreject hcombined hleft hequal
  dsimp only at hnonzero₃ hnonzero₄
  have hpos : 0 < scalarModulus := Nat.lt_of_le_of_lt (Nat.zero_le _) hS
  have hone0 : F.val v one.expr 0 = true := by rw [hone]; decide
  have hlt : ∀ digits ends : Bits, subOf digits ends < scalarModulus :=
    fun _ _ => Nat.mod_lt _ hpos
  have e₁' : first.value F v = subOf (F.val v d₁.expr) (F.val v n₁.expr) := e₁
  have e₂' : second.value F v = subOf (F.val v d₂.expr) (F.val v n₂.expr) := e₂
  have e₃' : third.value F v = subOf (F.val v d₃.expr) (F.val v n₃.expr) := e₃
  have e₄' : fourth.value F v = subOf (F.val v d₄.expr) (F.val v n₄.expr) := e₄
  have hreject0 := hreject 0 (by decide)
  rw [hzero₃, hzero₄] at hreject0
  dsimp only at hreject0
  rw [hone0, Bool.xor_true, Bool.xor_true] at hreject0
  have hcombined' := hcombined (e₃' ▸ hlt _ _) hT
  have hleft' := hleft (e₁' ▸ hlt _ _) hS
  rw [e₃'] at hcombined' hnonzero₃
  rw [e₁'] at hleft'
  rw [e₄'] at hnonzero₄
  exact splitRelation_of_flags e₂' e₄' hcombined' hleft' (hequal hone0) hnonzero₃ hnonzero₄
    hreject0

/-! ## The chip -/

theorem splitChip_sound : splitChip.Sound = true := split.sound.2.1

/-- **Soundness of the scalar split chip.** If its constraints hold on committed vectors `v`,
then for products `λ w₂` and `λ w₄` below the scalar modulus, the sub-scalars in its inputs, the
products and what it gives out satisfy `SplitRelation`. -/
theorem split_sound (v : Nat → Bits) (h : splitChip.Holds v) :
    chipValue v splitChip.input "lambda_second" < scalarModulus →
    chipValue v splitChip.input "lambda_fourth" < scalarModulus →
      SplitRelation scalarModulus
        (subOf (v (splitChip.input "digits1")) (v (splitChip.input "ends1")))
        (subOf (v (splitChip.input "digits2")) (v (splitChip.input "ends2")))
        (subOf (v (splitChip.input "digits3")) (v (splitChip.input "ends3")))
        (subOf (v (splitChip.input "digits4")) (v (splitChip.input "ends4")))
        (chipValue v splitChip.input "lambda_second") (chipValue v splitChip.input "lambda_fourth")
        (chipValue v splitChip.input "scaled") (chipValue v splitChip.output "second")
        (chipValue v splitChip.output "fourth") (chipValue v splitChip.output "combined") := by
  obtain ⟨-, F, hF, d₁, d₂, d₃, d₄, n₁, n₂, n₃, n₄, s, t, r, second, fourth, combined, hd₁, hd₂,
    hd₃, hd₄, hn₁, hn₂, hn₃, hn₄, hs, ht, hr, o₂, o₄, oc, hrelation⟩ :=
    program_spec.holds_declared splitChip_eq.symm splitChip_sound v h
  have hsound := splitChip_sound
  have hfinish : F.finish.Sound = true := hF ▸ hsound
  rw [hd₁.val_eq hfinish, hd₂.val_eq hfinish, hd₃.val_eq hfinish, hd₄.val_eq hfinish,
    hn₁.val_eq hfinish, hn₂.val_eq hfinish, hn₃.val_eq hfinish, hn₄.val_eq hfinish, hF,
    hs.value hF hsound, ht.value hF hsound, hr.value hF hsound, o₂.value hF hsound,
    o₄.value hF hsound, oc.value hF hsound] at hrelation
  exact hrelation

/-! ## The split of a scalar, in a circuit program -/

/-- What a split of the scalar `k` is, for sub-scalars `w₁` to `w₄` modulo `q`:
`w₁ + l w₂ = k (w₃ + l w₄)` modulo `q`, and `w₃` and `w₄` are not both zero. -/
def SplitHolds (q l k w₁ w₂ w₃ w₄ : Nat) : Prop :=
  (w₁ + l * w₂ % q) % q = k * ((w₃ + l * w₄ % q) % q) % q ∧ ¬(w₃ = 0 ∧ w₄ = 0)

/-- The chip's relation with the three products is a split. -/
theorem splitHolds_of_relation {q l k w₁ w₂ w₃ w₄ s t r second fourth combined : Nat}
    (h : SplitRelation q w₁ w₂ w₃ w₄ s t r second fourth combined)
    (hs : s = l * second % q) (ht : t = l * fourth % q) (hr : r = k * combined % q) :
    SplitHolds q l k w₁ w₂ w₃ w₄ := by
  obtain ⟨h₂, h₄, hcombined, hleft, hnonzero⟩ := h
  subst h₂ h₄ hs ht hcombined
  exact ⟨hleft.symm.trans hr, hnonzero⟩

/-- A sub-scalar reads 64 bits of its `digits` and two of its `ends`. -/
theorem subOf_congr {digits digits' ends ends' : Bits} (hd : ∀ i < 64, digits i = digits' i)
    (he : ∀ i < 2, ends i = ends' i) : subOf digits ends = subOf digits' ends' := by
  unfold subOf bigOf
  rw [number_congr 64 hd, he 0 (by decide), he 1 (by decide)]

/-- The outputs of a call of the split chip, found by `id`: each holds the number in the call's
vectors of its name. The ids are any function's, so that nothing here computes a chip. -/
theorem outputs_of_call (id : String → Nat) (env : Env) (k : Nat)
    (outs : Values (["second", "fourth", "combined"].flatMap (limbSegments id)))
    (h : outs = Values.of _ k) :
    match outs with
    | (secondLow, secondTop, fourthLow, fourthTop, combinedLow, combinedTop, ()) =>
      chipValue (fun i => env (.call k i)) id "second" =
        FieldValue.value env ⟨secondLow, secondTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "fourth" =
        FieldValue.value env ⟨fourthLow, fourthTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "combined" =
        FieldValue.value env ⟨combinedLow, combinedTop⟩ := by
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
  exact ⟨hout "second", hout "fourth", hout "combined"⟩

/-- The sub-scalar `i` of a split, modulo the scalar modulus, in `env`. -/
def SubScalars.value (env : Env) (x : SubScalars) (i : Fin 4) : Nat :=
  subOf (x.digits[i].term.eval env) (x.ends[i].term.eval env)

/-- The `E` of sub-scalar `i`, in `env`. -/
def SubScalars.big (env : Env) (x : SubScalars) (i : Fin 4) : Nat :=
  bigOf (x.digits[i].term.eval env) (x.ends[i].term.eval env)

/-- The `e` of sub-scalar `i`, in `env`. -/
def SubScalars.low (env : Env) (x : SubScalars) (i : Fin 4) : Bool := x.ends[i].term.eval env 1

/-- A sub-scalar's value is that of its `E` and `e`. -/
theorem SubScalars.value_eq (env : Env) (x : SubScalars) (i : Fin 4) :
    x.value env i = subValue scalarModulus (x.big env i) (x.low env i).toNat := rfl

-- The modulus and the endomorphism's scalar stay names.
attribute [local irreducible] scalarModulus lambda in
/-- **The split of a scalar, in a circuit program.** The four sub-scalars are a split of `k`. -/
theorem splitScalar_spec (k : FieldValue) :
    Spec (splitScalar k) (fun r env => SplitHolds scalarModulus (lambda % 2 ^ 255) (k.value env)
      (r.value env 0) (r.value env 1) (r.value env 2) (r.value env 3)) := by
  unfold splitScalar
  refine composite_spec ?_
  refine Spec.seq (Spec.true _) fun digits => ?_
  refine Spec.seq (Spec.true _) fun ends => ?_
  refine Spec.seq (Spec.true _) fun s => ?_
  refine Spec.seq (Spec.true _) fun t => ?_
  refine Spec.seq (Spec.true _) fun r => ?_
  dsimp only
  refine Spec.seq (callTyped_spec split _) fun outs => ?_
  obtain ⟨secondLow, secondTop, fourthLow, fourthTop, combinedLow, combinedTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.seq (assertProductModulo_spec _ scalarModulus _ ⟨secondLow, secondTop⟩ s)
    fun _ => ?_
  refine Spec.seq (assertProductModulo_spec _ scalarModulus _ ⟨fourthLow, fourthTop⟩ t)
    fun _ => ?_
  refine Spec.seq (assertProductModulo_spec _ scalarModulus k ⟨combinedLow, combinedTop⟩ r)
    fun _ => ?_
  refine Spec.pure fun env hr ht hs ⟨c, houts, hholds, hinputs⟩ _ _ _ _ _ => ?_
  obtain ⟨hd₁, hd₂, hd₃, hd₄, hn₁, hn₂, hn₃, hn₄, hsl, hst, htl, htt, hrl, hrt, -⟩ := hinputs
  have hpos : 0 < scalarModulus := Nat.lt_of_lt_of_le (by decide) (Modulus.top (p := scalarModulus))
  rw [FieldValue.constant_value] at hs ht
  have hrelation := split_sound (fun id => env (.call c id)) hholds
  rw [chipValue_of_values s hsl hst, chipValue_of_values t htl htt,
    chipValue_of_values r hrl hrt] at hrelation
  obtain ⟨e₂, e₄, ec⟩ := outputs_of_call splitChip.output env c
    (secondLow, secondTop, fourthLow, fourthTop, combinedLow, combinedTop, ()) houts
  have c₁ : subOf (env (.call c (splitChip.input "digits1")))
      (env (.call c (splitChip.input "ends1"))) = SubScalars.value env ⟨digits, ends⟩ 0 :=
    subOf_congr (hd₁ 0) (hn₁ 0)
  have c₂ : subOf (env (.call c (splitChip.input "digits2")))
      (env (.call c (splitChip.input "ends2"))) = SubScalars.value env ⟨digits, ends⟩ 1 :=
    subOf_congr (hd₂ 0) (hn₂ 0)
  have c₃ : subOf (env (.call c (splitChip.input "digits3")))
      (env (.call c (splitChip.input "ends3"))) = SubScalars.value env ⟨digits, ends⟩ 2 :=
    subOf_congr (hd₃ 0) (hn₃ 0)
  have c₄ : subOf (env (.call c (splitChip.input "digits4")))
      (env (.call c (splitChip.input "ends4"))) = SubScalars.value env ⟨digits, ends⟩ 3 :=
    subOf_congr (hd₄ 0) (hn₄ 0)
  rw [e₂, e₄, ec, c₁, c₂, c₃, c₄] at hrelation
  exact splitHolds_of_relation
    (hrelation (hs ▸ Nat.mod_lt _ hpos) (ht ▸ Nat.mod_lt _ hpos)) hs ht hr

end Gadgets.ScalarSplit
