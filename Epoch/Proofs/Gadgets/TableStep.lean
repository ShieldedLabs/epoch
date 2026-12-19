import Epoch.Gadgets.TableStep
import Epoch.Proofs.Gadgets.Chord

/-!
# The table step chip, proved

Where the table step chip's constraints hold, its values satisfy `StepRelation`: every equation
of the step that is not one of its two products (`step_sound`).
-/

namespace Gadgets.TableStep

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord

/-- What the table step chip's constraints say of its values, for the point `(x, y)`, the entry
`(u, v)`, the entry's double `(twiceX, twiceY)`, the slope, and the two products it is given:

* the slope is below the prime;
* `run = u - x` and `step = x - chordX`, the values the slope is to be multiplied by;
* the point is not at infinity, and its `x` is not that of the entry's double;
* a point with the entry's `x` has `y` of the entry's parity, so it is the entry;
* a point with another `x` has `slopeTimesRun = v - y`;
* the sum is the entry's double for the entry itself, and otherwise the chord's third point
  reflected, with `sumY = slopeTimesStep - y`. -/
def StepRelation (p x y u v twiceX twiceY slope slopeTimesRun slopeTimesStep run step sumX
    sumY : Nat) : Prop :=
  slope < p ∧ run = (u + p - x) % p ∧ step = (x + p - chordX p x u slope) % p ∧
    y ≠ 0 ∧ x ≠ twiceX ∧ (x = u → y % 2 = v % 2) ∧
    (x ≠ u → slopeTimesRun = (v + p - y) % p) ∧
    (sumX, sumY) =
      if x = u then (twiceX, twiceY) else (chordX p x u slope, (slopeTimesStep + p - y) % p)

/-- The chip's flags and choices give `StepRelation`. -/
theorem stepRelation_of_flags
    {p X Y U V TX TY S Sq M₁ M₂ rise run t sumX step sumY rx ry : Nat}
    {finite apart distinct y0 v0 : Bool}
    (hfinite : finite = decide (Y ≠ 0)) (hfiniteSet : finite = true)
    (hapart : apart = decide (X ≠ TX)) (hapartSet : apart = true)
    (hdistinct : distinct = decide (X ≠ U))
    (hparity : (!distinct && (y0 ^^ v0)) = false)
    (hy0 : Y % 2 = y0.toNat) (hv0 : V % 2 = v0.toNat)
    (hrise : rise = (V + p - Y) % p) (hrun : run = (U + p - X) % p) (hS : S < p)
    (hM₁ : distinct = true → M₁ = rise) (hSq : Sq = S * S % p)
    (ht : t = (Sq + p - X) % p) (hsumX : sumX = (t + p - U) % p)
    (hstep : step = (X + p - sumX) % p) (hsumY : sumY = (M₂ + p - Y) % p)
    (hrx : rx = if distinct then sumX else TX) (hry : ry = if distinct then sumY else TY) :
    StepRelation p X Y U V TX TY S M₁ M₂ run step rx ry := by
  have hcx : sumX = chordX p X U S := by rw [hsumX, ht, hSq]; rfl
  subst hfinite hapart hdistinct hrise hrun hstep hsumY hrx hry
  rw [hcx] at *
  refine ⟨hS, rfl, rfl, by simpa using hfiniteSet, by simpa using hapartSet, ?_, ?_, ?_⟩
  · intro hx
    rw [hy0, hv0]
    simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.not_false, Bool.true_and] at hparity
    cases y0 <;> cases v0 <;> simp_all
  · intro hx
    exact hM₁ (by simp [hx])
  · by_cases hx : X = U <;> simp [hx]

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The table step chip's program.** For a point, an entry and a second product below the
prime, its values satisfy `StepRelation`. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ x y u w tx ty slope m₁ m₂ run step sumX sumY : Limbs,
      x.Named "point_x" F v ∧ y.Named "point_y" F v ∧ u.Named "entry_x" F v ∧
        w.Named "entry_y" F v ∧ tx.Named "twice_x" F v ∧ ty.Named "twice_y" F v ∧
        slope.NamedOutput "slope" F v ∧ m₁.NamedOutput "slope_times_run" F v ∧
        m₂.NamedOutput "slope_times_step" F v ∧ run.NamedOutput "run" F v ∧
        step.NamedOutput "step" F v ∧ sumX.NamedOutput "sum_x" F v ∧
        sumY.NamedOutput "sum_y" F v ∧
        (x.value F v < prime → y.value F v < prime → u.value F v < prime →
          w.value F v < prime → m₂.value F v < prime →
            StepRelation prime (x.value F v) (y.value F v) (u.value F v) (w.value F v)
              (tx.value F v) (ty.value F v) (slope.value F v) (m₁.value F v) (m₂.value F v)
              (run.value F v) (step.value F v) (sumX.value F v) (sumY.value F v))) := by
  unfold program inputs checks quotientHint productHint productQuotientHint squareResidueHints
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "point_x") wf fun x s wf => ?_
  refine ChipSpec.step (limbs_spec "point_y") wf fun y s wf => ?_
  refine ChipSpec.step (limbs_spec "entry_x") wf fun u s wf => ?_
  refine ChipSpec.step (limbs_spec "entry_y") wf fun w s wf => ?_
  refine ChipSpec.step (limbs_spec "twice_x") wf fun tx s wf => ?_
  refine ChipSpec.step (limbs_spec "twice_y") wf fun ty s wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.step (isNonzero_spec y) wf fun finite s wf => ?_
  refine ChipSpec.step (xor_spec finite one) wf fun atInfinity s wf => ?_
  refine ChipSpec.step (assertAndZero_spec atInfinity one) wf fun _ s wf => ?_
  refine ChipSpec.step (xorLimbs_spec x tx) wf fun xt s wf => ?_
  refine ChipSpec.step (isNonzero_spec xt) wf fun apart s wf => ?_
  refine ChipSpec.step (xor_spec apart one) wf fun meets s wf => ?_
  refine ChipSpec.step (assertAndZero_spec meets one) wf fun _ s wf => ?_
  refine ChipSpec.step (xorLimbs_spec x u) wf fun xu s wf => ?_
  refine ChipSpec.step (isNonzero_spec xu) wf fun distinct s wf => ?_
  refine ChipSpec.step (slice_spec y.limb0 0 1) wf fun ylow s wf => ?_
  refine ChipSpec.step (slice_spec w.limb0 0 1) wf fun wlow s wf => ?_
  refine ChipSpec.step (xor_spec ylow wlow) wf fun lowBits s wf => ?_
  refine ChipSpec.step (xor_spec distinct one) wf fun same s wf => ?_
  refine ChipSpec.step (assertAndZero_spec same lowBits) wf fun _ s wf => ?_
  refine ChipSpec.step (subtract_spec w y) wf fun rise s wf => ?_
  refine ChipSpec.step (subtract_spec u x) wf fun run s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun slope s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun m₁ s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun quotient s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun square s wf => ?_
  refine Logic.step (squareHints_spec slope quotient square pairWidths) wf trivial
    fun residues s wf _ hwidths => ?_
  refine ChipSpec.step (canonical_spec slope) wf fun _ s wf => ?_
  refine ChipSpec.step (assertLimbsEqualWhere_spec distinct m₁ rise) wf fun _ s wf => ?_
  refine ChipSpec.step (checkSquare_spec slope quotient square residues hwidths) wf
    fun _ s wf => ?_
  refine ChipSpec.step (subtract_spec square x) wf fun t s wf => ?_
  refine ChipSpec.step (subtract_spec t u) wf fun sumX s wf => ?_
  refine ChipSpec.step (subtract_spec x sumX) wf fun step s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun m₂ s wf => ?_
  refine ChipSpec.step (subtract_spec m₂ y) wf fun sumY s wf => ?_
  refine ChipSpec.step (choose_spec distinct sumX tx) wf fun resultX s wf => ?_
  refine ChipSpec.step (choose_spec distinct sumY ty) wf fun resultY s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope" slope) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope_times_run" m₁) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope_times_step" m₂) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "run" run) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "step" step) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "sum_x" resultX) wf fun _ s wf => ?_
  refine ChipSpec.last (Limbs.output_spec "sum_y" resultY) wf
    fun _ F v hx hy hu hw htx hty hone hfinite hatInfinity hrejectInfinity hxt
      hapart hmeets hrejectMeets hxu hdistinct hylow hwlow hlow hsame hparity hrise hrun _ _ _ _ _
      hcanon hequal hsquare ht hsumX hstep _ hsumY hrx hry hs hm₁ hm₂ orun ostep ox oy => ?_
  refine ⟨x, y, u, w, tx, ty, slope, m₁, m₂, run, step, resultX, resultY, hx, hy, hu, hw, htx,
    hty, hs, hm₁, hm₂, orun, ostep, ox, oy, fun hX hY hU hW hM₂ => ?_⟩
  dsimp only at hone hatInfinity hrejectInfinity hmeets hrejectMeets hylow hwlow hlow hsame
  dsimp only at hparity hrise hrun hcanon hequal hsquare ht hsumX hstep hsumY hrx hry
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hcanon
  have hone0 : F.val v one.expr 0 = true := by rw [hone]; decide
  have hSq : square.value F v = slope.value F v * slope.value F v % prime := by
    rw [hsquare.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hsquare.2]
  have ht' := ht hsquare.2 hX
  have hsumX' := hsumX (by rw [ht']; exact Nat.mod_lt _ hpos) hU
  have hstep' := hstep hX (by rw [hsumX']; exact Nat.mod_lt _ hpos)
  have hfiniteSet : F.val v finite.expr 0 = true := by
    have := hrejectInfinity 0 (by decide)
    simpa [hatInfinity, hone0] using this
  have hapartSet : F.val v apart.expr 0 = true := by
    have := hrejectMeets 0 (by decide)
    simpa [hmeets, hone0] using this
  refine stepRelation_of_flags (y0 := F.val v y.limb0.expr 0) (v0 := F.val v w.limb0.expr 0)
    (eq_decide_of_iff hfinite) hfiniteSet (eq_decide_of_iff (hapart.trans (not_congr hxt)))
    hapartSet (eq_decide_of_iff (hdistinct.trans (not_congr hxu))) ?_ (value_mod_two y F v)
    (value_mod_two w F v) (hrise hW hY) (hrun hU hX) hcanon hequal hSq ht' hsumX' hstep'
    (hsumY hM₂ hY) hrx hry
  have := hparity 0 (by decide)
  simpa [hsame, hlow, hylow, hwlow, hone0] using this

/-! ## The chip -/

theorem stepChip_sound : stepChip.Sound = true := step.sound.2.1

/-- **Soundness of the table step chip.** If its constraints hold on committed vectors `v`, then
for a point, an entry and a second product below the prime, the values in its inputs and outputs
satisfy `StepRelation`. -/
theorem step_sound (v : Nat → Bits) (h : stepChip.Holds v) :
    chipValue v stepChip.input "point_x" < prime → chipValue v stepChip.input "point_y" < prime →
    chipValue v stepChip.input "entry_x" < prime → chipValue v stepChip.input "entry_y" < prime →
    chipValue v stepChip.output "slope_times_step" < prime →
      StepRelation prime (chipValue v stepChip.input "point_x")
        (chipValue v stepChip.input "point_y") (chipValue v stepChip.input "entry_x")
        (chipValue v stepChip.input "entry_y") (chipValue v stepChip.input "twice_x")
        (chipValue v stepChip.input "twice_y") (chipValue v stepChip.output "slope")
        (chipValue v stepChip.output "slope_times_run")
        (chipValue v stepChip.output "slope_times_step") (chipValue v stepChip.output "run")
        (chipValue v stepChip.output "step") (chipValue v stepChip.output "sum_x")
        (chipValue v stepChip.output "sum_y") := by
  obtain ⟨-, F, hF, x, y, u, w, tx, ty, slope, m₁, m₂, run, step, sumX, sumY, hx, hy, hu, hw, htx,
    hty, hs, hm₁, hm₂, orun, ostep, ox, oy, hrelation⟩ :=
    program_spec.holds_declared stepChip_eq.symm stepChip_sound v h
  have hsound := stepChip_sound
  rw [hx.value hF hsound, hy.value hF hsound, hu.value hF hsound, hw.value hF hsound,
    htx.value hF hsound, hty.value hF hsound, hs.value hF hsound, hm₁.value hF hsound,
    hm₂.value hF hsound, orun.value hF hsound, ostep.value hF hsound, ox.value hF hsound,
    oy.value hF hsound] at hrelation
  exact hrelation

end Gadgets.TableStep
