import Epoch.Gadgets.WideReduce
import Epoch.Proofs.Gadgets.PowerRound
import Epoch.Proofs.Gadgets.Chord

/-!
# The wide reduction chip, proved

Where the wide reduction chip's constraints hold, its remainder is the 512-bit number in its
eight words modulo the modulus, and below it (`reduce_sound`).
-/

namespace Gadgets.WideReduce

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.PowerRound

/-- The 512-bit number of eight 64-bit words. -/
def wide (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 +
    2 ^ 192 * (a3 + 2 ^ 64 * a4 + 2 ^ 128 * a5) + 2 ^ 384 * (a6 + 2 ^ 64 * a7)

/-- A row's sum, for the reduction's terms. -/
theorem rowSum_reduce (m : Nat) (F : BuildState) (v : Nat → Bits) {w : Nat}
    (q r low middle high : Vec w) :
    rowSum F v (reduceTerms m q r low middle high) =
      m * valueOf F v q + valueOf F v r - valueOf F v low -
        (2 ^ 192 % m : Nat) * valueOf F v middle - (2 ^ 384 % m : Nat) * valueOf F v high := by
  simp only [rowSum, reduceTerms, term, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  grind

/-- The reduction's equation on words, modulo `M`. -/
def Congruent (m : Nat) (M : Int) (L MID H Q R : Nat) : Prop :=
  ∃ w : Int, (m : Int) * Q + R - L - (2 ^ 192 % m : Nat) * MID - (2 ^ 384 % m : Nat) * H = M * w

/-- The congruence on residues is the congruence on the values. -/
theorem Congruent.of_residues {m : Nat} {M : Int} {l mid h q r L MID H Q R : Nat}
    (hc : Congruent m M l mid h q r) (hl : ∃ a : Int, (l : Int) = L + M * a)
    (hmid : ∃ a : Int, (mid : Int) = MID + M * a) (hh : ∃ a : Int, (h : Int) = H + M * a)
    (hq : ∃ a : Int, (q : Int) = Q + M * a) (hr : ∃ a : Int, (r : Int) = R + M * a) :
    Congruent m M L MID H Q R := by
  obtain ⟨w, e⟩ := hc
  obtain ⟨a₁, hl⟩ := hl
  obtain ⟨a₂, hmid⟩ := hmid
  obtain ⟨a₃, hh⟩ := hh
  obtain ⟨a₄, hq⟩ := hq
  obtain ⟨a₅, hr⟩ := hr
  rw [hl, hmid, hh, hq, hr] at e
  exact ⟨w - m * a₄ - a₅ + a₁ + (2 ^ 192 % m : Nat) * a₂ + (2 ^ 384 % m : Nat) * a₃, by grind⟩

/-- The equation on the values, as numbers, modulo `M`. -/
def Values.Congruent (m : Nat) (M : Int) (values : Values) (F : BuildState) (v : Nat → Bits) :
    Prop :=
  WideReduce.Congruent m M (values.low.value F v) (values.middle.value F v)
    (values.high.value F v) (values.q.value F v) (values.r.value F v)

-- Nothing below computes a modulus's digits: they stay a name.
attribute [local irreducible] shortDigits in
/-- **One width's checks**: the equation holds for the values modulo `2^j - 1` and `2^j + 1`. -/
theorem checkWidth_spec (m : Nat) (values : Values) (res : ReduceResidues) (hj : 0 < res.width)
    (hfuel : res.width ≤ 298) :
    ChipSpec (checkWidth m values res) (fun _ F v =>
      values.Congruent m (2 ^ res.width - 1) F v ∧
        values.Congruent m (2 ^ res.width + 1) F v) := by
  unfold checkWidth
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (checkResidues_spec hj values.low res.low) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.middle res.middle) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.high res.high) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.q res.q) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.r res.r) wf fun _ st wf => ?_
  refine ChipSpec.step (linearCongruence_spec res.width hj hfuel .cyclic _) wf
    fun _ st wf => ?_
  refine ChipSpec.last (linearCongruence_spec res.width hj hfuel .negacyclic _) wf
    fun _ F v hl hmid hh hq hr hcyclic hnegacyclic => ?_
  obtain ⟨_, _, cl, nl⟩ := hl
  obtain ⟨_, _, cmid, nmid⟩ := hmid
  obtain ⟨_, _, ch, nh⟩ := hh
  obtain ⟨_, _, cq, nq⟩ := hq
  obtain ⟨_, _, cr, nr⟩ := hr
  obtain ⟨w₁, e₁⟩ := hcyclic
  obtain ⟨w₂, e₂⟩ := hnegacyclic
  rw [rowSum_reduce] at e₁ e₂
  exact ⟨Congruent.of_residues ⟨w₁, e₁⟩ ⟨_, cl⟩ ⟨_, cmid⟩ ⟨_, ch⟩ ⟨_, cq⟩ ⟨_, cr⟩,
    Congruent.of_residues ⟨w₂, e₂⟩ ⟨_, nl⟩ ⟨_, nmid⟩ ⟨_, nh⟩ ⟨_, nq⟩ ⟨_, nr⟩⟩

-- Nothing below computes a modulus's digits: they stay a name.
attribute [local irreducible] shortDigits in
/-- **The reduction's checks**: the remainder is below the modulus, and the equation holds for
the values modulo every modulus of the product chip's. -/
theorem checkReduce_spec (m : Nat) [Modulus m] (values : Values)
    (residues : List ReduceResidues) (hwidths : residues.map (·.width) = pairWidths) :
    ChipSpec (checkReduce m values residues) (fun _ F v =>
      values.r.value F v < m ∧ ∀ n ∈ moduli, values.Congruent m ((n : Nat) : Int) F v) := by
  unfold checkReduce low
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (canonical_spec values.r) wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec values.q.limb0 0 59) wf fun q st wf => ?_
  refine ChipSpec.step (slice_spec values.r.limb0 0 59) wf fun r st wf => ?_
  refine ChipSpec.step (slice_spec values.low.limb0 0 59) wf fun l st wf => ?_
  refine ChipSpec.step (slice_spec values.middle.limb0 0 59) wf fun mid st wf => ?_
  refine ChipSpec.step (slice_spec values.high.limb0 0 59) wf fun h st wf => ?_
  refine ChipSpec.step (linearCongruence_spec 59 (by decide) (by decide) .dropped _) wf
    fun _ st wf => ?_
  refine ChipSpec.last (forEach_spec residues fun res hres =>
    checkWidth_spec m values res
      (pairWidths_bounds _ (by rw [← hwidths]; exact List.mem_map_of_mem hres)).1
      (pairWidths_bounds _ (by rw [← hwidths]; exact List.mem_map_of_mem hres)).2) wf
    fun _ F v hR hq hr hl hmid hh hlow hwidthsHold => ?_
  refine ⟨hR, fun n hn => ?_⟩
  simp only [moduli, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | ⟨j, hj, rfl | rfl⟩
  · obtain ⟨w, e⟩ := hlow
    rw [rowSum_reduce] at e
    have hM : ({ wrap := .dropped } : Summands 59).modulus = 2 ^ 59 := rfl
    rw [hM] at e
    have key : values.Congruent m (2 ^ 59) F v :=
      Congruent.of_residues ⟨w, e⟩ (values.low.value_low59 F v l hl)
        (values.middle.value_low59 F v mid hmid) (values.high.value_low59 F v h hh)
        (values.q.value_low59 F v q hq) (values.r.value_low59 F v r hr)
    rw [show ((2 ^ 59 : Nat) : Int) = 2 ^ 59 from by simp]
    exact key
  · obtain ⟨res, hres, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    have key := (hwidthsHold res hres).1
    rw [show ((2 ^ res.width - 1 : Nat) : Int) = 2 ^ res.width - 1 from by
      rw [Int.natCast_sub Nat.one_le_two_pow]; simp]
    exact key
  · obtain ⟨res, hres, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    have key := (hwidthsHold res hres).2
    rw [show ((2 ^ res.width + 1 : Nat) : Int) = 2 ^ res.width + 1 from by simp]
    exact key

/-- Sums whose parts agree modulo `m` agree modulo `m`. -/
theorem add_mod_congr {a a' b b' m : Nat} (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

set_option exponentiation.threshold 512 in
/-- **The remainder, from the congruences**: for parts below `2^192`, the remainder is the whole
number modulo `m`. -/
theorem remainder_of_congruent {m L MID H Q R : Nat} [Modulus m] (hL : L < 2 ^ 192)
    (hMID : MID < 2 ^ 192) (hH : H < 2 ^ 192) (hQ : Q < 2 ^ 255) (hR : R < m)
    (h : ∀ n ∈ moduli, Congruent m ((n : Nat) : Int) L MID H Q R) :
    R = (L + 2 ^ 192 * MID + 2 ^ 384 * H) % m := by
  have hm : m < 2 ^ 255 := Modulus.below m
  have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hR
  have h₁ : 2 ^ 192 % m * MID < 2 ^ 255 * 2 ^ 192 :=
    Nat.mul_lt_mul'' (Nat.lt_trans (Nat.mod_lt _ hpos) hm) hMID
  have h₂ : 2 ^ 384 % m * H < 2 ^ 255 * 2 ^ 192 :=
    Nat.mul_lt_mul'' (Nat.lt_trans (Nat.mod_lt _ hpos) hm) hH
  have h₃ : m * Q < 2 ^ 255 * 2 ^ 255 := Nat.mul_lt_mul'' hm hQ
  have e : L + 2 ^ 192 % m * MID + 2 ^ 384 % m * H = m * Q + R :=
    eq_of_moduli _ _ (by omega) (by omega) fun n hn => by
      obtain ⟨w, hw⟩ := h n hn
      refine ⟨-w, ?_⟩
      simp only [Int.natCast_add, Int.natCast_mul]
      grind
  rw [eq_mod_of_eq e hR]
  exact add_mod_congr (add_mod_congr rfl (Nat.mod_mul_mod _ _ _)) (Nat.mod_mul_mod _ _ _)

/-! ## The chip -/

theorem reduceResidueInputs_spec (j : Nat) :
    chipLogic.Spec (fun _ => True) (reduceResidueInputs j) (fun _ res _ => res.width = j)
      (fun _ _ _ => True) := by
  unfold reduceResidueInputs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun low s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun middle s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun high s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun q s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun r s wf => ?_
  exact Logic.done wf rfl fun _ _ _ _ _ _ _ _ _ => trivial

/-- The residue inputs of a list of widths are of those widths, in order. -/
theorem residuesInputs_spec : ∀ widths : List Nat,
    chipLogic.Spec (fun _ => True) (widths.mapM reduceResidueInputs)
      (fun _ rs _ => rs.map (·.width) = widths) (fun _ _ _ => True)
  | [] => by
    rw [List.mapM_nil]
    exact Logic.Spec.intro fun s wf _ => Logic.done wf rfl fun _ _ _ _ => trivial
  | j :: widths => by
    rw [List.mapM_cons]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine Logic.step (reduceResidueInputs_spec j) wf trivial fun res s wf _ hres => ?_
    refine Logic.step (residuesInputs_spec widths) wf trivial fun rs s wf _ hrs => ?_
    exact Logic.done wf (by rw [List.map_cons, hres, hrs]) fun _ _ _ _ _ _ => trivial

/-- Limbs of three words and nothing above them hold the words' number, below `2^192`. -/
theorem value_of_words {F : BuildState} {v : Nat → Bits} (a b c : Vec 64) (zero : Vec 63)
    (hzero : F.val v zero.expr = fun i => (0 : Nat).testBit i) :
    Limbs.value ⟨a, b, c, zero⟩ F v =
      valueOf F v a + 2 ^ 64 * valueOf F v b + 2 ^ 128 * valueOf F v c := by
  have h₃ : valueOf F v zero = 0 := by
    rw [valueOf, hzero]; exact number_zero 63 fun i _ => Nat.zero_testBit i
  rw [Limbs.value_words, toNat_word, toNat_word, toNat_word, toNat_word, h₃, Nat.mul_zero,
    Nat.add_zero]

/-- **The wide reduction chip's program.** The remainder is the eight words' number modulo the
modulus, and below it. -/
theorem program_spec (m : Nat) [Modulus m] :
    ChipSpec (program m) (fun _ F v => ∃ (w0 w1 w2 w3 w4 w5 w6 w7 : Vec 64) (r : Limbs),
      F.Input v "word0" w0 ∧ F.Input v "word1" w1 ∧ F.Input v "word2" w2 ∧
        F.Input v "word3" w3 ∧ F.Input v "word4" w4 ∧ F.Input v "word5" w5 ∧
        F.Input v "word6" w6 ∧ F.Input v "word7" w7 ∧ r.Named "r" F v ∧
        r.value F v < m ∧
        r.value F v = wide (valueOf F v w0) (valueOf F v w1) (valueOf F v w2) (valueOf F v w3)
          (valueOf F v w4) (valueOf F v w5) (valueOf F v w6) (valueOf F v w7) % m) := by
  unfold program inputs checks
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (input_spec "word0" 64) wf fun w0 s wf => ?_
  refine ChipSpec.step (input_spec "word1" 64) wf fun w1 s wf => ?_
  refine ChipSpec.step (input_spec "word2" 64) wf fun w2 s wf => ?_
  refine ChipSpec.step (input_spec "word3" 64) wf fun w3 s wf => ?_
  refine ChipSpec.step (input_spec "word4" 64) wf fun w4 s wf => ?_
  refine ChipSpec.step (input_spec "word5" 64) wf fun w5 s wf => ?_
  refine ChipSpec.step (input_spec "word6" 64) wf fun w6 s wf => ?_
  refine ChipSpec.step (input_spec "word7" 64) wf fun w7 s wf => ?_
  refine ChipSpec.step (limbs_spec "q") wf fun q s wf => ?_
  refine ChipSpec.step (limbs_spec "r") wf fun r s wf => ?_
  refine Logic.step (residuesInputs_spec pairWidths) wf trivial fun residues s wf _ hwidths => ?_
  refine ChipSpec.step (constant_spec 64 0) wf fun zero s wf => ?_
  refine ChipSpec.step (constant_spec 63 0) wf fun zero' s wf => ?_
  refine ChipSpec.last (checkReduce_spec m ⟨⟨w0, w1, w2, zero'⟩, ⟨w3, w4, w5, zero'⟩,
    ⟨w6, w7, zero, zero'⟩, q, r⟩ residues hwidths) wf
    fun _ F v h0 h1 h2 h3 h4 h5 h6 h7 _ hr _ hzero hzero' hreduce => ?_
  obtain ⟨hR, hcongruent⟩ := hreduce
  refine ⟨w0, w1, w2, w3, w4, w5, w6, w7, r, h0, h1, h2, h3, h4, h5, h6, h7, hr, hR, ?_⟩
  have hlt : ∀ x : Vec 64, valueOf F v x < 2 ^ 64 := fun x => number_lt _ 64
  have hzero0 : valueOf F v zero = 0 := by
    rw [valueOf, hzero]; exact number_zero 64 fun i _ => Nat.zero_testBit i
  have eL := value_of_words w0 w1 w2 zero' hzero'
  have eM := value_of_words w3 w4 w5 zero' hzero'
  have eH := value_of_words w6 w7 zero zero' hzero'
  rw [hzero0] at eH
  have hbound : ∀ a b c : Nat, a < 2 ^ 64 → b < 2 ^ 64 → c < 2 ^ 64 →
      a + 2 ^ 64 * b + 2 ^ 128 * c < 2 ^ 192 := fun a b c _ _ _ => by omega
  have hL : Limbs.value ⟨w0, w1, w2, zero'⟩ F v < 2 ^ 192 := by
    rw [eL]; exact hbound _ _ _ (hlt w0) (hlt w1) (hlt w2)
  have hM : Limbs.value ⟨w3, w4, w5, zero'⟩ F v < 2 ^ 192 := by
    rw [eM]; exact hbound _ _ _ (hlt w3) (hlt w4) (hlt w5)
  have hH : Limbs.value ⟨w6, w7, zero, zero'⟩ F v < 2 ^ 192 := by
    rw [eH]; exact hbound _ _ _ (hlt w6) (hlt w7) (Nat.two_pow_pos 64)
  have key := remainder_of_congruent (m := m) hL hM hH (number_lt _ 255) hR hcongruent
  have hwide : wide (valueOf F v w0) (valueOf F v w1) (valueOf F v w2) (valueOf F v w3)
      (valueOf F v w4) (valueOf F v w5) (valueOf F v w6) (valueOf F v w7) =
      Limbs.value ⟨w0, w1, w2, zero'⟩ F v + 2 ^ 192 * Limbs.value ⟨w3, w4, w5, zero'⟩ F v +
        2 ^ 384 * Limbs.value ⟨w6, w7, zero, zero'⟩ F v := by
    rw [eL, eM, eH, Nat.mul_zero, Nat.add_zero]
    rfl
  rw [hwide]
  exact key

theorem reduceChip_sound (m : Nat) : (reduceChip m).Sound = true := (soundChecks m).2.1

/-- **Soundness of the wide reduction chip.** If its constraints hold on committed vectors `v`,
the remainder in its inputs is the number of its eight words modulo the modulus, and below
it. -/
theorem reduce_sound (m : Nat) [Modulus m] (v : Nat → Bits) (h : (reduceChip m).Holds v) :
    chipValue v (reduceChip m).input "r" < m ∧
      chipValue v (reduceChip m).input "r" =
        wide (number (v ((reduceChip m).input "word0")) 64)
          (number (v ((reduceChip m).input "word1")) 64)
          (number (v ((reduceChip m).input "word2")) 64)
          (number (v ((reduceChip m).input "word3")) 64)
          (number (v ((reduceChip m).input "word4")) 64)
          (number (v ((reduceChip m).input "word5")) 64)
          (number (v ((reduceChip m).input "word6")) 64)
          (number (v ((reduceChip m).input "word7")) 64) % m := by
  obtain ⟨-, F, hF, w0, w1, w2, w3, w4, w5, w6, w7, r, h0, h1, h2, h3, h4, h5, h6, h7, hr, hR,
    hvalue⟩ := (program_spec m).holds_declared (reduceChip_eq m).symm (reduceChip_sound m) v h
  have hsound := reduceChip_sound m
  have hfinish : F.finish.Sound = true := hF ▸ hsound
  simp only [valueOf] at hvalue
  rw [h0.val_eq hfinish, h1.val_eq hfinish, h2.val_eq hfinish, h3.val_eq hfinish,
    h4.val_eq hfinish, h5.val_eq hfinish, h6.val_eq hfinish, h7.val_eq hfinish, hF,
    hr.value hF hsound] at hvalue
  rw [hr.value hF hsound] at hR
  exact ⟨hR, hvalue⟩

end Gadgets.WideReduce
