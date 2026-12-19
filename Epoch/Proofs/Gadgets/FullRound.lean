import Epoch.Gadgets.FullRound
import Epoch.Proofs.Gadgets.PowerRound
import Epoch.Proofs.Gadgets.Chord

/-!
# The full round chip, proved

Where the full round chip's constraints hold, the sums it gives out are the state plus the
constants, and each row's result is the row of the matrix on the three fifth powers, modulo the
prime (`round_sound`).
-/

namespace Gadgets.FullRound

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.PowerRound

/-- The three rows on words, modulo `M`. -/
def Congruent (matrix : Matrix) (M : Int) (S0 S1 S2 Q0 R0 Q1 R1 Q2 R2 T0 T1 T2 : Nat) : Prop :=
  ∃ w₀ w₁ w₂ : Int,
    (prime : Int) * Q0 + prime * 2 ^ 255 * T0 + R0 - matrix.row0.1 * S0 - matrix.row0.2.1 * S1 -
      matrix.row0.2.2 * S2 = M * w₀ ∧
    (prime : Int) * Q1 + prime * 2 ^ 255 * T1 + R1 - matrix.row1.1 * S0 - matrix.row1.2.1 * S1 -
      matrix.row1.2.2 * S2 = M * w₁ ∧
    (prime : Int) * Q2 + prime * 2 ^ 255 * T2 + R2 - matrix.row2.1 * S0 - matrix.row2.2.1 * S1 -
      matrix.row2.2.2 * S2 = M * w₂

-- Nothing below computes the prime or its digits: they stay names.
attribute [local irreducible] shortDigits prime in
/-- **The three rows modulo one modulus**, on the words given. -/
theorem congruences_spec (matrix : Matrix) (columns : Nat) (hk : 0 < columns)
    (hfuel : columns ≤ 298) (wrap : Wrap) {w : Nat} (s0 s1 s2 q0 r0 q1 r1 q2 r2 : Vec w)
    (tops : Vec 3) :
    ChipSpec (congruences matrix columns wrap s0 s1 s2 q0 r0 q1 r1 q2 r2 tops) (fun _ F v =>
      Congruent matrix ({ wrap } : Summands columns).modulus (valueOf F v s0) (valueOf F v s1)
        (valueOf F v s2) (valueOf F v q0) (valueOf F v r0) (valueOf F v q1) (valueOf F v r1)
        (valueOf F v q2) (valueOf F v r2) (F.val v tops.expr 0).toNat
        (F.val v tops.expr 1).toNat (F.val v tops.expr 2).toNat) := by
  unfold congruences
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (slice_spec tops 0 1) wf fun top0 st wf => ?_
  refine ChipSpec.step (slice_spec tops 1 1) wf fun top1 st wf => ?_
  refine ChipSpec.step (slice_spec tops 2 1) wf fun top2 st wf => ?_
  refine ChipSpec.step (linearCongruence_spec columns hk hfuel wrap _) wf fun _ st wf => ?_
  refine ChipSpec.step (linearCongruence_spec columns hk hfuel wrap _) wf fun _ st wf => ?_
  refine ChipSpec.last (linearCongruence_spec columns hk hfuel wrap _) wf
    fun _ F v h0 h1 h2 hrow0 hrow1 hrow2 => ?_
  obtain ⟨w₀, e₀⟩ := hrow0
  obtain ⟨w₁, e₁⟩ := hrow1
  obtain ⟨w₂, e₂⟩ := hrow2
  rw [rowSum_other, valueOf_top h0] at e₀
  rw [rowSum_other, valueOf_top h1] at e₁
  rw [rowSum_other, valueOf_top h2] at e₂
  exact ⟨w₀, w₁, w₂, e₀, e₁, e₂⟩

/-- The three congruences on residues are the three on the values. -/
theorem Congruent.of_residues {matrix : Matrix} {M : Int}
    {s0 s1 s2 q0 r0 q1 r1 q2 r2 S0 S1 S2 Q0 R0 Q1 R1 Q2 R2 T0 T1 T2 : Nat}
    (h : Congruent matrix M s0 s1 s2 q0 r0 q1 r1 q2 r2 T0 T1 T2)
    (hs0 : ∃ a : Int, (s0 : Int) = S0 + M * a) (hs1 : ∃ a : Int, (s1 : Int) = S1 + M * a)
    (hs2 : ∃ a : Int, (s2 : Int) = S2 + M * a) (hq0 : ∃ a : Int, (q0 : Int) = Q0 + M * a)
    (hr0 : ∃ a : Int, (r0 : Int) = R0 + M * a) (hq1 : ∃ a : Int, (q1 : Int) = Q1 + M * a)
    (hr1 : ∃ a : Int, (r1 : Int) = R1 + M * a) (hq2 : ∃ a : Int, (q2 : Int) = Q2 + M * a)
    (hr2 : ∃ a : Int, (r2 : Int) = R2 + M * a) :
    Congruent matrix M S0 S1 S2 Q0 R0 Q1 R1 Q2 R2 T0 T1 T2 := by
  obtain ⟨w₀, w₁, w₂, e₀, e₁, e₂⟩ := h
  obtain ⟨_, hs0⟩ := hs0
  obtain ⟨_, hs1⟩ := hs1
  obtain ⟨_, hs2⟩ := hs2
  obtain ⟨_, hq0⟩ := hq0
  obtain ⟨_, hr0⟩ := hr0
  obtain ⟨_, hq1⟩ := hq1
  obtain ⟨_, hr1⟩ := hr1
  obtain ⟨_, hq2⟩ := hq2
  obtain ⟨_, hr2⟩ := hr2
  obtain ⟨_, g₀⟩ := other_of_residues hq0 hr0 hs0 hs1 hs2 e₀
  obtain ⟨_, g₁⟩ := other_of_residues hq1 hr1 hs0 hs1 hs2 e₁
  obtain ⟨_, g₂⟩ := other_of_residues hq2 hr2 hs0 hs1 hs2 e₂
  exact ⟨_, _, _, g₀, g₁, g₂⟩

/-- The three rows on the values, as numbers, modulo `M`. -/
def Values.Congruent (matrix : Matrix) (M : Int) (values : Values) (F : BuildState)
    (v : Nat → Bits) : Prop :=
  FullRound.Congruent matrix M (values.s0.value F v) (values.s1.value F v)
    (values.s2.value F v) (values.q0.value F v) (values.r0.value F v) (values.q1.value F v)
    (values.r1.value F v) (values.q2.value F v) (values.r2.value F v)
    (F.val v values.tops.expr 0).toNat (F.val v values.tops.expr 1).toNat
    (F.val v values.tops.expr 2).toNat

-- Nothing below computes the prime or its digits: they stay names.
attribute [local irreducible] shortDigits prime in
/-- **One width's checks**: the three rows hold for the values modulo `2^j - 1` and modulo
`2^j + 1`. -/
theorem checkWidth_spec (matrix : Matrix) (values : Values) (r : MapResidues)
    (hj : 0 < r.width) (hfuel : r.width ≤ 298) :
    ChipSpec (checkWidth matrix values r) (fun _ F v =>
      values.Congruent matrix (2 ^ r.width - 1) F v ∧
        values.Congruent matrix (2 ^ r.width + 1) F v) := by
  unfold checkWidth
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (checkResidues_spec hj values.s0 r.s0) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.s1 r.s1) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.s2 r.s2) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.q0 r.q0) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.r0 r.r0) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.q1 r.q1) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.r1 r.r1) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.q2 r.q2) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.r2 r.r2) wf fun _ st wf => ?_
  refine ChipSpec.step (congruences_spec matrix r.width hj hfuel .cyclic _ _ _ _ _ _ _ _ _
    values.tops) wf fun _ st wf => ?_
  refine ChipSpec.last (congruences_spec matrix r.width hj hfuel .negacyclic _ _ _ _ _ _ _ _ _
    values.tops) wf fun _ F v hs0 hs1 hs2 hq0 hr0 hq1 hr1 hq2 hr2 hcyclic hnegacyclic => ?_
  obtain ⟨_, _, cs0, ns0⟩ := hs0
  obtain ⟨_, _, cs1, ns1⟩ := hs1
  obtain ⟨_, _, cs2, ns2⟩ := hs2
  obtain ⟨_, _, cq0, nq0⟩ := hq0
  obtain ⟨_, _, cr0, nr0⟩ := hr0
  obtain ⟨_, _, cq1, nq1⟩ := hq1
  obtain ⟨_, _, cr1, nr1⟩ := hr1
  obtain ⟨_, _, cq2, nq2⟩ := hq2
  obtain ⟨_, _, cr2, nr2⟩ := hr2
  exact ⟨hcyclic.of_residues ⟨_, cs0⟩ ⟨_, cs1⟩ ⟨_, cs2⟩ ⟨_, cq0⟩ ⟨_, cr0⟩ ⟨_, cq1⟩ ⟨_, cr1⟩
      ⟨_, cq2⟩ ⟨_, cr2⟩,
    hnegacyclic.of_residues ⟨_, ns0⟩ ⟨_, ns1⟩ ⟨_, ns2⟩ ⟨_, nq0⟩ ⟨_, nr0⟩ ⟨_, nq1⟩ ⟨_, nr1⟩
      ⟨_, nq2⟩ ⟨_, nr2⟩⟩

/-- What the matrix's rows say of the values, as numbers modulo `p`. -/
def MapHolds (matrix : Matrix) (p S0 S1 S2 R0 R1 R2 : Nat) : Prop :=
  R0 = (matrix.row0.1 * S0 + matrix.row0.2.1 * S1 + matrix.row0.2.2 * S2) % p ∧
    R1 = (matrix.row1.1 * S0 + matrix.row1.2.1 * S1 + matrix.row1.2.2 * S2) % p ∧
    R2 = (matrix.row2.1 * S0 + matrix.row2.2.1 * S1 + matrix.row2.2.2 * S2) % p

/-- The matrix's numbers are below the prime. -/
def Matrix.Below (matrix : Matrix) (p : Nat) : Prop :=
  matrix.row0.1 < p ∧ matrix.row0.2.1 < p ∧ matrix.row0.2.2 < p ∧ matrix.row1.1 < p ∧
    matrix.row1.2.1 < p ∧ matrix.row1.2.2 < p ∧ matrix.row2.1 < p ∧ matrix.row2.2.1 < p ∧
    matrix.row2.2.2 < p

/-- **The rows' equations, from their congruences** modulo every modulus. -/
theorem mapHolds_of_congruent {matrix : Matrix} {S0 S1 S2 Q0 R0 Q1 R1 Q2 R2 T0 T1 T2 : Nat}
    (hmatrix : matrix.Below prime) (hS0 : S0 < prime) (hS1 : S1 < prime) (hS2 : S2 < prime)
    (hR0 : R0 < prime) (hR1 : R1 < prime) (hR2 : R2 < prime) (hQ0 : Q0 < 2 ^ 255)
    (hQ1 : Q1 < 2 ^ 255) (hQ2 : Q2 < 2 ^ 255) (hT0 : T0 ≤ 1) (hT1 : T1 ≤ 1) (hT2 : T2 ≤ 1)
    (h : ∀ m ∈ moduli, Congruent matrix (m : Nat) S0 S1 S2 Q0 R0 Q1 R1 Q2 R2 T0 T1 T2) :
    MapHolds matrix prime S0 S1 S2 R0 R1 R2 := by
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, c₀, c₁, c₂⟩ := hmatrix
  have hP : prime < 2 ^ 255 := Modulus.below prime
  have e₀ := other_of_congruences a₀ hS0 a₁ hS1 a₂ hS2 hQ0 hT0 (Nat.lt_trans hR0 hP)
    fun m hm => by
      obtain ⟨w, _, _, e, _⟩ := h m hm
      exact ⟨w, e⟩
  have e₁ := other_of_congruences b₀ hS0 b₁ hS1 b₂ hS2 hQ1 hT1 (Nat.lt_trans hR1 hP)
    fun m hm => by
      obtain ⟨_, w, _, _, e, _⟩ := h m hm
      exact ⟨w, e⟩
  have e₂ := other_of_congruences c₀ hS0 c₁ hS1 c₂ hS2 hQ2 hT2 (Nat.lt_trans hR2 hP)
    fun m hm => by
      obtain ⟨_, _, w, _, _, e⟩ := h m hm
      exact ⟨w, e⟩
  exact ⟨eq_mod_of_eq e₀ hR0, eq_mod_of_eq e₁ hR1, eq_mod_of_eq e₂ hR2⟩

-- Nothing below computes the prime or its digits: they stay names.
attribute [local irreducible] shortDigits prime in
/-- **The matrix's checks**: the rows' results are below the prime, and the three rows hold for
the values modulo every modulus. -/
theorem checkMap_spec (matrix : Matrix) (values : Values) (residues : List MapResidues)
    (hwidths : residues.map (·.width) = pairWidths) :
    ChipSpec (checkMap matrix values residues) (fun _ F v =>
      values.r0.value F v < prime ∧ values.r1.value F v < prime ∧
        values.r2.value F v < prime ∧
        ∀ m ∈ moduli, values.Congruent matrix ((m : Nat) : Int) F v) := by
  unfold checkMap low
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (canonical_spec values.r0) wf fun _ st wf => ?_
  refine ChipSpec.step (canonical_spec values.r1) wf fun _ st wf => ?_
  refine ChipSpec.step (canonical_spec values.r2) wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec values.s0.limb0 0 59) wf fun s0 st wf => ?_
  refine ChipSpec.step (slice_spec values.s1.limb0 0 59) wf fun s1 st wf => ?_
  refine ChipSpec.step (slice_spec values.s2.limb0 0 59) wf fun s2 st wf => ?_
  refine ChipSpec.step (slice_spec values.q0.limb0 0 59) wf fun q0 st wf => ?_
  refine ChipSpec.step (slice_spec values.r0.limb0 0 59) wf fun r0 st wf => ?_
  refine ChipSpec.step (slice_spec values.q1.limb0 0 59) wf fun q1 st wf => ?_
  refine ChipSpec.step (slice_spec values.r1.limb0 0 59) wf fun r1 st wf => ?_
  refine ChipSpec.step (slice_spec values.q2.limb0 0 59) wf fun q2 st wf => ?_
  refine ChipSpec.step (slice_spec values.r2.limb0 0 59) wf fun r2 st wf => ?_
  refine ChipSpec.step (congruences_spec matrix 59 (by decide) (by decide) .dropped s0 s1 s2 q0
    r0 q1 r1 q2 r2 values.tops) wf fun _ st wf => ?_
  refine ChipSpec.last (forEach_spec residues fun r hr =>
    checkWidth_spec matrix values r
      (pairWidths_bounds _ (by rw [← hwidths]; exact List.mem_map_of_mem hr)).1
      (pairWidths_bounds _ (by rw [← hwidths]; exact List.mem_map_of_mem hr)).2) wf
    fun _ F v hR0 hR1 hR2 hs0 hs1 hs2 hq0 hr0 hq1 hr1 hq2 hr2 hlow hwidthsHold => ?_
  refine ⟨hR0, hR1, hR2, fun m hm => ?_⟩
  simp only [moduli, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | ⟨j, hj, rfl | rfl⟩
  · have hM : ({ wrap := .dropped } : Summands 59).modulus = 2 ^ 59 := rfl
    rw [hM] at hlow
    have key : values.Congruent matrix (2 ^ 59) F v :=
      hlow.of_residues (values.s0.value_low59 F v s0 hs0) (values.s1.value_low59 F v s1 hs1)
        (values.s2.value_low59 F v s2 hs2) (values.q0.value_low59 F v q0 hq0)
        (values.r0.value_low59 F v r0 hr0) (values.q1.value_low59 F v q1 hq1)
        (values.r1.value_low59 F v r1 hr1) (values.q2.value_low59 F v q2 hq2)
        (values.r2.value_low59 F v r2 hr2)
    rw [show ((2 ^ 59 : Nat) : Int) = 2 ^ 59 from by simp]
    exact key
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    have key := (hwidthsHold r hr).1
    rw [show ((2 ^ r.width - 1 : Nat) : Int) = 2 ^ r.width - 1 from by
      rw [Int.natCast_sub Nat.one_le_two_pow]; simp]
    exact key
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    have key := (hwidthsHold r hr).2
    rw [show ((2 ^ r.width + 1 : Nat) : Int) = 2 ^ r.width + 1 from by simp]
    exact key

/-! ## The chip -/

theorem mapResidueHints_spec (values : Values) (j : Nat) :
    chipLogic.Spec (fun _ => True) (mapResidueHints values j) (fun _ r _ => r.width = j)
      (fun _ _ _ => True) := by
  unfold mapResidueHints
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun s0 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun s1 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun s2 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun q0 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun r0 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun q1 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun r1 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun q2 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun r2 s wf => ?_
  exact Logic.done wf rfl fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- The hinted residues of a list of widths are of those widths, in order. -/
theorem residuesHints_spec (values : Values) : ∀ widths : List Nat,
    chipLogic.Spec (fun _ => True) (widths.mapM (mapResidueHints values))
      (fun _ rs _ => rs.map (·.width) = widths) (fun _ _ _ => True)
  | [] => by
    rw [List.mapM_nil]
    exact Logic.Spec.intro fun s wf _ => Logic.done wf rfl fun _ _ _ _ => trivial
  | j :: widths => by
    rw [List.mapM_cons]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine Logic.step (mapResidueHints_spec values j) wf trivial fun r s wf _ hr => ?_
    refine Logic.step (residuesHints_spec values widths) wf trivial fun rs s wf _ hrs => ?_
    exact Logic.done wf (by rw [List.map_cons, hr, hrs]) fun _ _ _ _ _ _ => trivial

/-- What the chip's constraints say of its values: the sums it gives out are the state plus the
constants, and for fifth powers below the prime the rows' results are the matrix's rows. -/
def RoundRelation (matrix : Matrix) (p W0 W1 W2 K0 K1 K2 S0 S1 S2 R0 R1 R2 X0 X1 X2 : Nat) :
    Prop :=
  X0 = (W0 + K0) % p ∧ X1 = (W1 + K1) % p ∧ X2 = (W2 + K2) % p ∧
    (S0 < p → S1 < p → S2 < p → MapHolds matrix p S0 S1 S2 R0 R1 R2)

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The full round chip's program.** For a state and constants below the prime, its values
satisfy `RoundRelation`. -/
theorem program_spec (matrix : Matrix) (hmatrix : matrix.Below prime) :
    ChipSpec (program matrix) (fun _ F v => ∃ w0 w1 w2 k0 k1 k2 s0 s1 s2 r0 r1 r2 x0 x1 x2 :
        Limbs,
      w0.Named "w0" F v ∧ w1.Named "w1" F v ∧ w2.Named "w2" F v ∧ k0.Named "k0" F v ∧
        k1.Named "k1" F v ∧ k2.Named "k2" F v ∧ s0.Named "s0" F v ∧ s1.Named "s1" F v ∧
        s2.Named "s2" F v ∧ r0.Named "r0" F v ∧ r1.Named "r1" F v ∧ r2.Named "r2" F v ∧
        x0.NamedOutput "x0" F v ∧ x1.NamedOutput "x1" F v ∧ x2.NamedOutput "x2" F v ∧
        (w0.value F v < prime → w1.value F v < prime → w2.value F v < prime →
          k0.value F v < prime → k1.value F v < prime → k2.value F v < prime →
          RoundRelation matrix prime (w0.value F v) (w1.value F v) (w2.value F v)
            (k0.value F v) (k1.value F v) (k2.value F v) (s0.value F v) (s1.value F v)
            (s2.value F v) (r0.value F v) (r1.value F v) (r2.value F v) (x0.value F v)
            (x1.value F v) (x2.value F v))) := by
  unfold program inputs checks
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "w0") wf fun w0 s wf => ?_
  refine ChipSpec.step (limbs_spec "w1") wf fun w1 s wf => ?_
  refine ChipSpec.step (limbs_spec "w2") wf fun w2 s wf => ?_
  refine ChipSpec.step (limbs_spec "k0") wf fun k0 s wf => ?_
  refine ChipSpec.step (limbs_spec "k1") wf fun k1 s wf => ?_
  refine ChipSpec.step (limbs_spec "k2") wf fun k2 s wf => ?_
  refine ChipSpec.step (limbs_spec "s0") wf fun s0 s wf => ?_
  refine ChipSpec.step (limbs_spec "s1") wf fun s1 s wf => ?_
  refine ChipSpec.step (limbs_spec "s2") wf fun s2 s wf => ?_
  refine ChipSpec.step (limbs_spec "q0") wf fun q0 s wf => ?_
  refine ChipSpec.step (limbs_spec "r0") wf fun r0 s wf => ?_
  refine ChipSpec.step (limbs_spec "q1") wf fun q1 s wf => ?_
  refine ChipSpec.step (limbs_spec "r1") wf fun r1 s wf => ?_
  refine ChipSpec.step (limbs_spec "q2") wf fun q2 s wf => ?_
  refine ChipSpec.step (limbs_spec "r2") wf fun r2 s wf => ?_
  refine ChipSpec.step (input_spec "tops" 3) wf fun tops s wf => ?_
  refine Logic.step (residuesHints_spec _ pairWidths) wf trivial fun residues s wf _ hwidths => ?_
  refine ChipSpec.step (addField_spec w0 k0) wf fun x0 s wf => ?_
  refine ChipSpec.step (addField_spec w1 k1) wf fun x1 s wf => ?_
  refine ChipSpec.step (addField_spec w2 k2) wf fun x2 s wf => ?_
  refine ChipSpec.step (checkMap_spec matrix ⟨s0, s1, s2, q0, r0, q1, r1, q2, r2, tops⟩ residues
    hwidths) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "x0" x0) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "x1" x1) wf fun _ s wf => ?_
  refine ChipSpec.last (Limbs.output_spec "x2" x2) wf
    fun _ F v hw0 hw1 hw2 hk0 hk1 hk2 hs0 hs1 hs2 _ hr0 _ hr1 _ hr2 _ _ hx0 hx1 hx2 hmap o0 o1
      o2 => ?_
  refine ⟨w0, w1, w2, k0, k1, k2, s0, s1, s2, r0, r1, r2, x0, x1, x2, hw0, hw1, hw2, hk0, hk1,
    hk2, hs0, hs1, hs2, hr0, hr1, hr2, o0, o1, o2, fun hW0 hW1 hW2 hK0 hK1 hK2 => ?_⟩
  obtain ⟨hR0, hR1, hR2, hcongruent⟩ := hmap
  dsimp only at hx0 hx1 hx2 hR0 hR1 hR2
  exact ⟨hx0 hW0 hK0, hx1 hW1 hK1, hx2 hW2 hK2, fun hS0 hS1 hS2 =>
    mapHolds_of_congruent hmatrix hS0 hS1 hS2 hR0 hR1 hR2 (number_lt _ 255) (number_lt _ 255)
      (number_lt _ 255) (toNat_bit_le _) (toNat_bit_le _) (toNat_bit_le _) hcongruent⟩

theorem roundChip_sound (matrix : Matrix) : (roundChip matrix).Sound = true :=
  (soundChecks matrix).2.1

/-- **Soundness of the full round chip.** If its constraints hold on committed vectors `v`, then
for a state and constants below the prime, the values in its inputs and outputs satisfy
`RoundRelation`. -/
theorem round_sound (matrix : Matrix) (hmatrix : matrix.Below prime) (v : Nat → Bits)
    (h : (roundChip matrix).Holds v) :
    chipValue v (roundChip matrix).input "w0" < prime →
    chipValue v (roundChip matrix).input "w1" < prime →
    chipValue v (roundChip matrix).input "w2" < prime →
    chipValue v (roundChip matrix).input "k0" < prime →
    chipValue v (roundChip matrix).input "k1" < prime →
    chipValue v (roundChip matrix).input "k2" < prime →
      RoundRelation matrix prime (chipValue v (roundChip matrix).input "w0")
        (chipValue v (roundChip matrix).input "w1") (chipValue v (roundChip matrix).input "w2")
        (chipValue v (roundChip matrix).input "k0") (chipValue v (roundChip matrix).input "k1")
        (chipValue v (roundChip matrix).input "k2") (chipValue v (roundChip matrix).input "s0")
        (chipValue v (roundChip matrix).input "s1") (chipValue v (roundChip matrix).input "s2")
        (chipValue v (roundChip matrix).input "r0") (chipValue v (roundChip matrix).input "r1")
        (chipValue v (roundChip matrix).input "r2") (chipValue v (roundChip matrix).output "x0")
        (chipValue v (roundChip matrix).output "x1")
        (chipValue v (roundChip matrix).output "x2") := by
  obtain ⟨-, F, hF, w0, w1, w2, k0, k1, k2, s0, s1, s2, r0, r1, r2, x0, x1, x2, hw0, hw1, hw2,
    hk0, hk1, hk2, hs0, hs1, hs2, hr0, hr1, hr2, o0, o1, o2, hrelation⟩ :=
    (program_spec matrix hmatrix).holds_declared (roundChip_eq matrix).symm
      (roundChip_sound matrix) v h
  have hsound := roundChip_sound matrix
  rw [hw0.value hF hsound, hw1.value hF hsound, hw2.value hF hsound, hk0.value hF hsound,
    hk1.value hF hsound, hk2.value hF hsound, hs0.value hF hsound, hs1.value hF hsound,
    hs2.value hF hsound, hr0.value hF hsound, hr1.value hF hsound, hr2.value hF hsound,
    o0.value hF hsound, o1.value hF hsound, o2.value hF hsound] at hrelation
  exact hrelation

end Gadgets.FullRound
