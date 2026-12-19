import Epoch.Gadgets.Chord
import Epoch.Proofs.Gadgets.FieldLimbs
import Epoch.Proofs.Gadgets.FieldHint

/-!
# The chord chip, proved

Where the chord chip's constraints hold, its values satisfy `ChordRelation`: every equation of the
point addition that is not one of its two products (`chord_sound`). The statement is about the
numbers in the chip's inputs and outputs, modulo the prime; that those equations make the sum of
two curve points is a fact about the curve, stated apart from any chip.
-/

namespace Gadgets.Chord

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-- The `x` of the chord's third point: `slope^2 - x - u` modulo `p`. -/
def chordX (p x u slope : Nat) : Nat := ((slope * slope % p + p - x) % p + p - u) % p

/-- What the chord chip's constraints say of its values, for points `(x, y)` and `(u, v)`, the
slope, and the two products `slopeTimesRun` and `slopeTimesStep` it is given:

* the slope is below the prime;
* `run = u - x` and `step = x - chordX`, the values the slope is to be multiplied by;
* finite points with the same `x` have `y` of different parity, so they are not equal;
* finite points with different `x` have `slopeTimesRun = v - y`;
* the sum is the other point where one is at infinity, the point at infinity for finite points
  with the same `x`, and otherwise the chord's third point reflected, with
  `sumY = slopeTimesStep - y`. -/
def ChordRelation (p x y u v slope slopeTimesRun slopeTimesStep run step sumX sumY : Nat) :
    Prop :=
  slope < p ∧ run = (u + p - x) % p ∧ step = (x + p - chordX p x u slope) % p ∧
    (y ≠ 0 → v ≠ 0 → x = u → y % 2 ≠ v % 2) ∧
    (y ≠ 0 → v ≠ 0 → x ≠ u → slopeTimesRun = (v + p - y) % p) ∧
    (sumX, sumY) =
      if y = 0 then (u, v) else if v = 0 then (x, y) else if x = u then (0, 0)
      else (chordX p x u slope, (slopeTimesStep + p - y) % p)

/-- The chord chip's flags and choices give `ChordRelation`. -/
theorem chordRelation_of_flags
    {p X Y U V S Sq M₁ M₂ rise run t sumX step sumY fx fy sx sy rx ry : Nat}
    {leftFinite rightFinite both distinct chord vertical keep y0 v0 : Bool}
    (hleft : leftFinite = decide (Y ≠ 0)) (hright : rightFinite = decide (V ≠ 0))
    (hboth : both = (leftFinite && rightFinite)) (hdistinct : distinct = decide (X ≠ U))
    (hchord : chord = (both && distinct)) (hvertical : vertical = (both ^^ chord))
    (hparity : (vertical && !(y0 ^^ v0)) = false)
    (hy0 : Y % 2 = y0.toNat) (hv0 : V % 2 = v0.toNat)
    (hrise : rise = (V + p - Y) % p) (hrun : run = (U + p - X) % p) (hS : S < p)
    (hM₁ : chord = true → M₁ = rise) (hSq : Sq = S * S % p)
    (ht : t = (Sq + p - X) % p) (hsumX : sumX = (t + p - U) % p)
    (hstep : step = (X + p - sumX) % p) (hsumY : sumY = (M₂ + p - Y) % p)
    (hfx : fx = if leftFinite then X else U) (hfy : fy = if leftFinite then Y else V)
    (hkeep : keep = !vertical)
    (hsx : sx = if chord then sumX else fx) (hrx : rx = if keep then sx else 0)
    (hsy : sy = if chord then sumY else fy) (hry : ry = if keep then sy else 0) :
    ChordRelation p X Y U V S M₁ M₂ run step rx ry := by
  have hcx : sumX = chordX p X U S := by rw [hsumX, ht, hSq]; rfl
  subst hleft hright hboth hdistinct hchord hvertical hkeep hrise hrun hstep hsumY hfx hfy hsx
    hsy hrx hry
  rw [hcx] at *
  refine ⟨hS, rfl, rfl, ?_, ?_, ?_⟩
  · intro hy hv hx
    simp only [hy, hv, hx, ne_eq, not_false_eq_true, decide_true, Bool.and_self, not_true_eq_false,
      decide_false, Bool.and_false, Bool.xor_false, Bool.true_and, Bool.not_eq_eq_eq_not,
      Bool.not_false] at hparity
    intro hsame
    rw [hy0, hv0] at hsame
    cases y0 <;> cases v0 <;> simp_all
  · intro hy hv hx
    exact hM₁ (by simp [hy, hv, hx])
  · by_cases hy : Y = 0 <;> by_cases hv : V = 0 <;> by_cases hx : X = U <;> simp [hy, hv, hx]

/-! ## The chip's program -/

theorem eq_decide_of_iff {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    b = decide P := by
  cases b <;> simp_all

/-- A value's parity is its lowest bit. -/
theorem value_mod_two (x : Limbs) (F : BuildState) (v : Nat → Bits) :
    x.value F v % 2 = (F.val v x.limb0.expr 0).toNat := by
  have hsplit : number (F.val v x.limb0.expr) 64 = number (F.val v x.limb0.expr) 1 +
      2 ^ 1 * number (fun i => F.val v x.limb0.expr (i + 1)) 63 := number_add _ 1 63
  rw [number_one] at hsplit
  rw [x.value_limbs F v]
  have hbit := toNat_bit_le (F.val v x.limb0.expr 0)
  show (number (F.val v x.limb0.expr) 64 + _ + _ + _) % 2 = _
  rw [hsplit]
  omega

theorem squarePairInputs_spec (a q r : String) (j : Nat) :
    chipLogic.Spec (fun _ => True) (squarePairInputs a q r j) (fun _ pair _ => pair.width = j)
      (fun _ _ _ => True) := by
  unfold squarePairInputs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun a s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun q s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun r s wf => ?_
  exact Logic.done wf rfl fun _ _ _ _ _ _ _ => trivial

/-- The square's residue inputs of a list of widths are of those widths, in order. -/
theorem squareInputs_spec (a q r : String) : ∀ widths : List Nat,
    chipLogic.Spec (fun _ => True) (widths.mapM (squarePairInputs a q r))
      (fun _ pairs _ => pairs.map (·.width) = widths) (fun _ _ _ => True)
  | [] => by
    rw [List.mapM_nil]
    exact Logic.Spec.intro fun s wf _ => Logic.done wf rfl fun _ _ _ _ => trivial
  | j :: widths => by
    rw [List.mapM_cons]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine Logic.step (squarePairInputs_spec a q r j) wf trivial fun pair s wf _ hpair => ?_
    refine Logic.step (squareInputs_spec a q r widths) wf trivial fun pairs s wf _ hpairs => ?_
    exact Logic.done wf (by rw [List.map_cons, hpair, hpairs]) fun _ _ _ _ _ _ => trivial

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The chord chip's program.** For points and a second product below the prime, its values
satisfy `ChordRelation`. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ x y u w slope m₁ m₂ run step sumX sumY : Limbs,
      x.Named "left_x" F v ∧ y.Named "left_y" F v ∧ u.Named "right_x" F v ∧
        w.Named "right_y" F v ∧ slope.NamedOutput "slope" F v ∧
        m₁.NamedOutput "slope_times_run" F v ∧
        m₂.NamedOutput "slope_times_step" F v ∧ run.NamedOutput "run" F v ∧
        step.NamedOutput "step" F v ∧ sumX.NamedOutput "sum_x" F v ∧
        sumY.NamedOutput "sum_y" F v ∧
        (x.value F v < prime → y.value F v < prime → u.value F v < prime →
          w.value F v < prime → m₂.value F v < prime →
            ChordRelation prime (x.value F v) (y.value F v) (u.value F v) (w.value F v)
              (slope.value F v) (m₁.value F v) (m₂.value F v) (run.value F v) (step.value F v)
              (sumX.value F v) (sumY.value F v))) := by
  unfold program inputs checks quotientHint productHint productQuotientHint squareResidueHints
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "left_x") wf fun x s wf => ?_
  refine ChipSpec.step (limbs_spec "left_y") wf fun y s wf => ?_
  refine ChipSpec.step (limbs_spec "right_x") wf fun u s wf => ?_
  refine ChipSpec.step (limbs_spec "right_y") wf fun w s wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.step (isNonzero_spec y) wf fun leftFinite s wf => ?_
  refine ChipSpec.step (isNonzero_spec w) wf fun rightFinite s wf => ?_
  refine ChipSpec.step (and_spec leftFinite rightFinite) wf fun bothFinite s wf => ?_
  refine ChipSpec.step (xorLimbs_spec x u) wf fun xu s wf => ?_
  refine ChipSpec.step (isNonzero_spec xu) wf fun distinct s wf => ?_
  refine ChipSpec.step (and_spec bothFinite distinct) wf fun chord s wf => ?_
  refine ChipSpec.step (xor_spec bothFinite chord) wf fun vertical s wf => ?_
  refine ChipSpec.step (slice_spec y.limb0 0 1) wf fun ylow s wf => ?_
  refine ChipSpec.step (slice_spec w.limb0 0 1) wf fun wlow s wf => ?_
  refine ChipSpec.step (xor_spec ylow wlow) wf fun lowBits s wf => ?_
  refine ChipSpec.step (xor_spec lowBits one) wf fun same s wf => ?_
  refine ChipSpec.step (assertAndZero_spec vertical same) wf fun _ s wf => ?_
  refine ChipSpec.step (subtract_spec w y) wf fun rise s wf => ?_
  refine ChipSpec.step (subtract_spec u x) wf fun run s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun slope s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun m₁ s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun quotient s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun square s wf => ?_
  refine Logic.step (squareHints_spec slope quotient square pairWidths) wf trivial
    fun residues s wf _ hwidths => ?_
  refine ChipSpec.step (canonical_spec slope) wf fun _ s wf => ?_
  refine ChipSpec.step (assertLimbsEqualWhere_spec chord m₁ rise) wf fun _ s wf => ?_
  refine ChipSpec.step (checkSquare_spec slope quotient square residues hwidths) wf
    fun _ s wf => ?_
  refine ChipSpec.step (subtract_spec square x) wf fun t s wf => ?_
  refine ChipSpec.step (subtract_spec t u) wf fun sumX s wf => ?_
  refine ChipSpec.step (subtract_spec x sumX) wf fun step s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun m₂ s wf => ?_
  refine ChipSpec.step (subtract_spec m₂ y) wf fun sumY s wf => ?_
  refine ChipSpec.step (select_spec leftFinite x u) wf fun fx s wf => ?_
  refine ChipSpec.step (select_spec leftFinite y w) wf fun fy s wf => ?_
  refine ChipSpec.step (xor_spec vertical one) wf fun keepX s wf => ?_
  refine ChipSpec.step (select_spec chord sumX fx) wf fun sx s wf => ?_
  refine ChipSpec.step (keepWhere_spec keepX sx) wf fun resultX s wf => ?_
  refine ChipSpec.step (xor_spec vertical one) wf fun keepY s wf => ?_
  refine ChipSpec.step (select_spec chord sumY fy) wf fun sy s wf => ?_
  refine ChipSpec.step (keepWhere_spec keepY sy) wf fun resultY s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope" slope) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope_times_run" m₁) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope_times_step" m₂) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "run" run) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "step" step) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "sum_x" resultX) wf fun _ s wf => ?_
  refine ChipSpec.last (Limbs.output_spec "sum_y" resultY) wf
    fun _ F v hx hy hu hw hone hleft hright hboth hxu hdistinct hchord hvertical
      hylow hwlow hlow hsame hparity hrise hrun _ _ _ _ _ hcanon hequal hsquare ht hsumX hstep _
      hsumY hfx hfy hkeepX hsx hrx hkeepY hsy hry hs hm₁ hm₂ orun ostep ox oy => ?_
  refine ⟨x, y, u, w, slope, m₁, m₂, run, step, resultX, resultY, hx, hy, hu, hw, hs, hm₁, hm₂,
    orun, ostep, ox, oy, fun hX hY hU hW hM₂ => ?_⟩
  dsimp only at hparity hrise hrun hcanon hequal hsquare ht hsumX hstep hsumY
  dsimp only at hfx hfy hkeepX hsx hrx hkeepY hsy hry
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hcanon
  have hone0 : F.val v one.expr 0 = true := by rw [hone]; decide
  have hSq : square.value F v = slope.value F v * slope.value F v % prime := by
    rw [hsquare.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hsquare.2]
  have ht' := ht hsquare.2 hX
  have hsumX' := hsumX (by rw [ht']; exact Nat.mod_lt _ hpos) hU
  have hstep' := hstep hX (by rw [hsumX']; exact Nat.mod_lt _ hpos)
  have hkX : F.val v keepX.expr 0 = !F.val v vertical.expr 0 := by
    simp only [hkeepX, hone0, Bool.xor_true]
  have hkY : F.val v keepY.expr 0 = !F.val v vertical.expr 0 := by
    simp only [hkeepY, hone0, Bool.xor_true]
  refine chordRelation_of_flags (y0 := F.val v y.limb0.expr 0) (v0 := F.val v w.limb0.expr 0)
    (eq_decide_of_iff hleft) (eq_decide_of_iff hright) (hboth 0 (by decide))
    (eq_decide_of_iff (hdistinct.trans (not_congr hxu))) (hchord 0 (by decide))
    (show F.val v vertical.expr 0 = (F.val v bothFinite.expr 0 ^^ F.val v chord.expr 0) from by
      simp only [hvertical]) ?_ (value_mod_two y F v) (value_mod_two w F v) (hrise hW hY)
    (hrun hU hX) hcanon hequal hSq ht' hsumX' hstep' (hsumY hM₂ hY) hfx hfy rfl hsx
    (by rw [hrx, hkX]) hsy (by rw [hry, hkY])
  have := hparity 0 (by decide)
  simpa [hsame, hlow, hylow, hwlow, hone0] using this

/-! ## The chip -/

theorem chordChip_sound : chordChip.Sound = true := chord.sound.2.1

/-- **Soundness of the chord chip.** If its constraints hold on committed vectors `v`, then for
points and a second product below the prime, the values in its inputs and outputs satisfy
`ChordRelation`. -/
theorem chord_sound (v : Nat → Bits) (h : chordChip.Holds v) :
    chipValue v chordChip.input "left_x" < prime → chipValue v chordChip.input "left_y" < prime →
    chipValue v chordChip.input "right_x" < prime →
    chipValue v chordChip.input "right_y" < prime →
    chipValue v chordChip.output "slope_times_step" < prime →
      ChordRelation prime (chipValue v chordChip.input "left_x")
        (chipValue v chordChip.input "left_y") (chipValue v chordChip.input "right_x")
        (chipValue v chordChip.input "right_y") (chipValue v chordChip.output "slope")
        (chipValue v chordChip.output "slope_times_run")
        (chipValue v chordChip.output "slope_times_step") (chipValue v chordChip.output "run")
        (chipValue v chordChip.output "step") (chipValue v chordChip.output "sum_x")
        (chipValue v chordChip.output "sum_y") := by
  obtain ⟨-, F, hF, x, y, u, w, slope, m₁, m₂, run, step, sumX, sumY, hx, hy, hu, hw, hs, hm₁,
    hm₂, orun, ostep, ox, oy, hrelation⟩ :=
    program_spec.holds_declared chordChip_eq.symm chordChip_sound v h
  have hsound := chordChip_sound
  rw [hx.value hF hsound, hy.value hF hsound, hu.value hF hsound, hw.value hF hsound,
    hs.value hF hsound, hm₁.value hF hsound, hm₂.value hF hsound, orun.value hF hsound,
    ostep.value hF hsound, ox.value hF hsound, oy.value hF hsound] at hrelation
  exact hrelation

end Gadgets.Chord
