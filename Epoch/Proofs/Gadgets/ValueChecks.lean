import Epoch.Gadgets.ValueChecks
import Epoch.Proofs.Arithmetization.Builder
import Epoch.Proofs.Arithmetization.Log

/-!
# Soundness of the value checks

If every constraint of `valueChecksChip` holds, a spent note of non-zero value has its root equal
to the anchor, spends and outputs of non-zero value are enabled, and the next balance is the
balance plus the spent note's value less the new note's, modulo `2 ^ 128` (`valueChecks_sound`).
`checkAction_spec` states one call in a circuit program.
-/

namespace Gadgets.ValueChecks

open Arithmetization Arithmetization.Builder

/-- **The zero test.** Its bit is set exactly when some bit of `x` is. -/
theorem isNonZero_spec : ∀ (k : Nat) (x : Vec (2 ^ k)),
    ChipSpec (isNonZero k x)
      (fun r F v => F.val v r.expr 0 = true ↔ ∃ i < 2 ^ k, F.val v x.expr i = true)
  | 0, x => by
    refine Logic.Spec.intro fun s wf _ => ?_
    unfold isNonZero
    refine ChipSpec.done wf fun F v => ⟨fun h => ⟨0, by decide, h⟩, fun ⟨i, hi, h⟩ => ?_⟩
    have : i = 0 := by simp at hi; omega
    subst this; exact h
  | k + 1, x => by
    refine Logic.Spec.intro fun s wf _ => ?_
    unfold isNonZero
    refine ChipSpec.step (slice_spec x 0 (2 ^ k)) wf fun low s wf => ?_
    refine ChipSpec.step (slice_spec x (2 ^ k) (2 ^ k)) wf fun high s wf => ?_
    refine ChipSpec.step (and_spec low high) wf fun both s wf => ?_
    refine ChipSpec.step (xor_spec low high) wf fun either s wf => ?_
    refine ChipSpec.step (xor_spec either both) wf fun folded s wf => ?_
    refine ChipSpec.last (isNonZero_spec k folded) wf
      fun r F v hlow hhigh hboth heither hfolded hr => ?_
    rw [hr]
    have hf : ∀ i < 2 ^ k,
        F.val v folded.expr i = (F.val v x.expr i || F.val v x.expr (i + 2 ^ k)) := by
      intro i hi
      have hb := hboth i hi
      simp only [hlow, hhigh, Nat.add_zero] at hb
      simp only [hfolded, heither, hb, hlow, hhigh, Nat.add_zero]
      cases F.val v x.expr i <;> cases F.val v x.expr (i + 2 ^ k) <;> rfl
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro ⟨i, hi, h⟩
      rw [hf i hi, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨i, by omega, h⟩
      · exact ⟨i + 2 ^ k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      by_cases hjk : j < 2 ^ k
      · exact ⟨j, hjk, by rw [hf j hjk, h]; rfl⟩
      · refine ⟨j - 2 ^ k, by omega, ?_⟩
        rw [hf _ (by omega), Nat.sub_add_cancel (by omega), h, Bool.or_true]

/-- A word is non-zero only if one of its bits is set. -/
theorem exists_bit_of_word_ne_zero {F : BuildState} {v : Nat → Bits} {w : Nat} {x : Vec w}
    (h : F.word v x ≠ 0) : ∃ i < w, F.val v x.expr i = true := by
  apply Classical.byContradiction
  intro hne
  apply h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : F.val v x.expr i = false := by
    cases hb : F.val v x.expr i
    · rfl
    · exact absurd ⟨i, hi, hb⟩ hne
  simp [BuildState.word, hi, this]

/-- The bits a set bit broadcast to a word ANDs to zero are the word's: zero. -/
theorem word_eq_zero_of_and {F : BuildState} {v : Nat → Bits} {w : Nat} {x : Vec w}
    (h : ∀ i < w, F.val v x.expr i = false) : F.word v x = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BuildState.word, hi, h i hi]

/-- The chip's program: its named inputs and outputs, and the rules and the balance on them. -/
theorem valueChecksProgram_spec :
    ChipSpec valueChecksProgram (fun _ F v =>
      ∃ (vo vn bl bh nl nh : Vec 64) (rxa : Vector (Vec 32) 8) (enS enO : Vec 1),
        F.Input v "value_old" vo ∧ F.Input v "value_new" vn ∧
        (∀ k : Fin 8, F.Input v ("root_xor_anchor" ++ "_" ++ toString k.val) rxa[k]) ∧
        F.Input v "enable_spends" enS ∧ F.Input v "enable_outputs" enO ∧
        F.Input v "balance_low" bl ∧ F.Input v "balance_high" bh ∧
        F.Output v "next_balance_low" nl ∧ F.Output v "next_balance_high" nh ∧
        (F.word v vo ≠ 0 → ∀ k : Fin 8, F.word v rxa[k] = 0) ∧
        (F.word v vo ≠ 0 → F.val v enS.expr 0 = true) ∧
        (F.word v vn ≠ 0 → F.val v enO.expr 0 = true) ∧
        ((F.word v nl).toNat + 2 ^ 64 * (F.word v nh).toNat : Int) =
          ((F.word v bl).toNat + 2 ^ 64 * (F.word v bh).toNat + (F.word v vo).toNat -
            (F.word v vn).toNat) % 2 ^ 128) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold valueChecksProgram
  refine ChipSpec.step (input_spec "value_old" 64) wf fun vo s wf => ?_
  refine ChipSpec.step (input_spec "value_new" 64) wf fun vn s wf => ?_
  refine ChipSpec.step (inputs_spec "root_xor_anchor" 8 32) wf fun rxa s wf => ?_
  refine ChipSpec.step (input_spec "enable_spends" 1) wf fun enS s wf => ?_
  refine ChipSpec.step (input_spec "enable_outputs" 1) wf fun enO s wf => ?_
  refine ChipSpec.step (input_spec "balance_low" 64) wf fun bl s wf => ?_
  refine ChipSpec.step (input_spec "balance_high" 64) wf fun bh s wf => ?_
  refine ChipSpec.step (isNonZero_spec 6 vo) wf fun spendNZ s wf => ?_
  refine ChipSpec.step (isNonZero_spec 6 vn) wf fun outputNZ s wf => ?_
  refine ChipSpec.step (broadcast_spec spendNZ 32) wf fun spendWord s wf => ?_
  refine ChipSpec.step (ChipSpec.ofFnM fun k : Fin 8 => assertAndZero_spec spendWord rxa[k]) wf
    fun _ s wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.step (assertEqualWhere_spec spendNZ enS one) wf fun _ s wf => ?_
  refine ChipSpec.step (assertEqualWhere_spec outputNZ enO one) wf fun _ s wf => ?_
  refine ChipSpec.step (constant_spec 64 0) wf fun zero s wf => ?_
  refine ChipSpec.step (constant_spec 64 (2 ^ 64 - 1)) wf fun ones s wf => ?_
  refine ChipSpec.step (constant_spec 1 0) wf fun noCarry s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec bl vo noCarry (by decide)) wf fun lc s wf => ?_
  refine ChipSpec.step (addWithCarry_spec bh zero lc.2 (by decide)) wf fun high s wf => ?_
  refine ChipSpec.step (xor_spec vn ones) wf fun complement s wf => ?_
  refine ChipSpec.step (addWithCarryOut_spec lc.1 complement one (by decide)) wf
    fun nb s wf => ?_
  refine ChipSpec.step (addWithCarry_spec high ones nb.2 (by decide)) wf fun nextHigh s wf => ?_
  refine ChipSpec.step (output_spec "next_balance_low" nb.1) wf fun _ s wf => ?_
  refine ChipSpec.last (output_spec "next_balance_high" nextHigh) wf
    fun _ F v hvo hvn hrxa henS henO hbl hbh hsnz honz hsw hrules hone hspend houtput hzero
      hones hnc hlow hhigh hcomp hnext hnextHigh hol hoh => ?_
  refine ⟨vo, vn, bl, bh, nb.1, nextHigh, rxa, enS, enO, hvo, hvn, hrxa, henS, henO, hbl, hbh,
    hol, hoh, ?_, ?_, ?_, ?_⟩
  · -- A spent note of non-zero value has its root equal to the anchor.
    intro hne k
    obtain ⟨i, hi, hbit⟩ := exists_bit_of_word_ne_zero hne
    have hs : F.val v spendNZ.expr 0 = true := hsnz.mpr ⟨i, hi, hbit⟩
    refine word_eq_zero_of_and fun j hj => ?_
    have := hrules k j hj
    rw [hsw, hs, Bool.true_and] at this
    exact this
  · intro hne
    obtain ⟨i, hi, hbit⟩ := exists_bit_of_word_ne_zero hne
    have := hspend (hsnz.mpr ⟨i, hi, hbit⟩) 0 (by decide)
    rw [this, hone]; rfl
  · intro hne
    obtain ⟨i, hi, hbit⟩ := exists_bit_of_word_ne_zero hne
    have := houtput (honz.mpr ⟨i, hi, hbit⟩) 0 (by decide)
    rw [this, hone]; rfl
  · -- The balance: two additions of two limbs.
    have wzero : (F.word v zero).toNat = 0 := by
      show (toWord 64 (F.val v zero.expr)).toNat = 0
      rw [hzero, toWord_ofNat]; rfl
    have wones : (F.word v ones).toNat = 2 ^ 64 - 1 := by
      show (toWord 64 (F.val v ones.expr)).toNat = _
      rw [hones, toWord_ofNat]; rfl
    have wcomp : (F.word v complement).toNat = 2 ^ 64 - 1 - (F.word v vn).toNat := by
      show (toWord 64 (F.val v complement.expr)).toNat = _
      rw [hcomp, toWord_xor, hones, toWord_ofNat]
      show (F.word v vn ^^^ BitVec.allOnes 64).toNat = _
      rw [BitVec.xor_allOnes, BitVec.toNat_not]
    have cnc : (F.val v noCarry.expr 0).toNat = 0 := by rw [hnc]; rfl
    have cone : (F.val v one.expr 0).toNat = 1 := by rw [hone]; rfl
    have hc1 : (F.val v lc.2.expr 0).toNat ≤ 1 := by cases F.val v lc.2.expr 0 <;> simp
    have hc2 : (F.val v nb.2.expr 0).toNat ≤ 1 := by cases F.val v nb.2.expr 0 <;> simp
    have hvn := (F.word v vn).isLt
    dsimp only at hlow hhigh hnext hnextHigh
    rw [cnc] at hlow
    rw [wzero] at hhigh
    rw [wcomp, cone] at hnext
    rw [wones] at hnextHigh
    omega

theorem valueChecksChip_sound : valueChecksChip.Sound = true := valueChecks.sound.2.1

/-- **Soundness of the value checks chip.** If its constraints hold on committed vectors `v`: a
spent note of non-zero value has every word of its root XOR the anchor zero, spends and outputs
of non-zero value are enabled, and the next balance is the balance plus the spent note's value
less the new note's, modulo `2 ^ 128`. -/
theorem valueChecks_sound (v : Nat → Bits) (h : valueChecksChip.Holds v) :
    (toWord 64 (v valueOldId) ≠ 0 → ∀ k : Fin 8, toWord 32 (v (rootXorAnchorId k)) = 0) ∧
    (toWord 64 (v valueOldId) ≠ 0 → v enableSpendsId 0 = true) ∧
    (toWord 64 (v valueNewId) ≠ 0 → v enableOutputsId 0 = true) ∧
    ((toWord 64 (v nextBalanceLowId)).toNat + 2 ^ 64 * (toWord 64 (v nextBalanceHighId)).toNat
        : Int) =
      ((toWord 64 (v balanceLowId)).toNat + 2 ^ 64 * (toWord 64 (v balanceHighId)).toNat +
        (toWord 64 (v valueOldId)).toNat - (toWord 64 (v valueNewId)).toNat) % 2 ^ 128 := by
  obtain ⟨-, F, hF, vo, vn, bl, bh, nl, nh, rxa, enS, enO, hvo, hvn, hrxa, henS, henO, hbl, hbh,
    hnl, hnh, hroot, hspend, houtput, hbalance⟩ :=
    valueChecksProgram_spec.holds valueChecksChip_eq.symm valueChecksChip_sound v h
  have hsound := valueChecksChip_sound
  rw [hvo.word hF hsound] at hroot hspend hbalance
  rw [hvn.word hF hsound] at houtput hbalance
  rw [hbl.word hF hsound, hbh.word hF hsound, ← hnl.word hF hsound,
    ← hnh.word hF hsound] at hbalance
  rw [henS.bit hF hsound] at hspend
  rw [henO.bit hF hsound] at houtput
  refine ⟨fun hne k => ?_, hspend, houtput, hbalance⟩
  show toWord 32 (v (valueChecksChip.input ("root_xor_anchor" ++ "_" ++ toString k.val))) = 0
  rw [← (hrxa k).word hF hsound]
  exact hroot hne k

/-- **The value checks of one Action, in a circuit program.** A spent note of non-zero value has
its root XOR the anchor zero, spends and outputs of non-zero value are enabled, and the balance
after the Action is the balance plus the spent note's value less the new note's, modulo
`2 ^ 128`. -/
theorem checkAction_spec (valueOld valueNew : Value 64) (rootXorAnchor : Vector (Value 32) 8)
    (enableSpends enableOutputs : Value 1) (balance : Vector (Value 64) 2) :
    Spec (checkAction valueOld valueNew rootXorAnchor enableSpends enableOutputs balance)
      (fun r env =>
        (wordOf env valueOld ≠ 0 → wordsOf env rootXorAnchor = Vector.replicate 8 0) ∧
        (wordOf env valueOld ≠ 0 → enableSpends.term.eval env 0 = true) ∧
        (wordOf env valueNew ≠ 0 → enableOutputs.term.eval env 0 = true) ∧
        ((wordOf env r[0]).toNat + 2 ^ 64 * (wordOf env r[1]).toNat : Int) =
          ((wordOf env balance[0]).toNat + 2 ^ 64 * (wordOf env balance[1]).toNat +
            (wordOf env valueOld).toNat - (wordOf env valueNew).toNat) % 2 ^ 128) := by
  unfold checkAction
  refine Spec.seq (callTyped_spec valueChecks _) fun outs => Spec.pure
    fun env ⟨k, houts, hholds, hvalues, hroot, hflags, hbalance, _⟩ => ?_
  rw [houts]
  dsimp only [valueChecks, valueChecksInterface, Values.of]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := valueChecks_sound (fun id => env (.call k id)) hholds
  have vo : wordOf env valueOld = toWord 64 (env (.call k valueOldId)) :=
    toWord_congr fun i hi => (hvalues 0 i hi).symm
  have vn : wordOf env valueNew = toWord 64 (env (.call k valueNewId)) :=
    toWord_congr fun i hi => (hvalues 1 i hi).symm
  have b0 : wordOf env balance[0] = toWord 64 (env (.call k balanceLowId)) :=
    toWord_congr fun i hi => (hbalance 0 i hi).symm
  have b1 : wordOf env balance[1] = toWord 64 (env (.call k balanceHighId)) :=
    toWord_congr fun i hi => (hbalance 1 i hi).symm
  have eS : enableSpends.term.eval env 0 = env (.call k enableSpendsId) 0 :=
    (hflags 0 0 (by decide)).symm
  have eO : enableOutputs.term.eval env 0 = env (.call k enableOutputsId) 0 :=
    (hflags 1 0 (by decide)).symm
  have hr := wordsOf_of_inputs hroot
  have hwhole : ∀ id, wordOf env (Value.whole 64 (.call k id)) = toWord 64 (env (.call k id)) :=
    fun id => toWord_congr fun i hi => Value.eval_whole _ _ _ hi
  refine ⟨fun hne => ?_, fun hne => ?_, fun hne => ?_, ?_⟩
  · rw [hr]
    apply Vector.ext; intro j hj
    simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
    exact h₁ (vo ▸ hne) ⟨j, hj⟩
  · rw [eS]; exact h₂ (vo ▸ hne)
  · rw [eO]; exact h₃ (vn ▸ hne)
  · simp only [Vector.getElem_ofFn]
    rw [hwhole, hwhole, vo, vn, b0, b1]
    exact h₄

end Gadgets.ValueChecks
