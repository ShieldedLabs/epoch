import Epoch.Gadgets.CompleteAdd
import Epoch.Proofs.Gadgets.Chord
import Epoch.Proofs.Gadgets.DoubleAdd

/-!
# The complete addition chip, proved

Where the complete addition chip's constraints hold, its values satisfy `AdditionRelation`:
every equation of the addition that is not one of its two products (`addition_sound`).
-/

namespace Gadgets.CompleteAdd

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord

/-- The `x` of a line's third point, from the square `sq` of its slope: `sq - x - u` modulo
`p`. -/
def thirdX (p x u sq : Nat) : Nat := ((sq + p - x) % p + p - u) % p

/-- What the chip's constraints say of its values, for points `(x, y)` and `(u, v)`, the square
`xx` of `x`, the slope with its square `sq`, and the two products it is given:

* the slope is below the prime;
* `run` and `step` are what the slope is to be multiplied by: the line's run, `2 y` for the
  tangent, and `x - thirdX`;
* for finite points that are not opposite, `slopeTimesRun` is the line's rise, `3 xx` for the
  tangent;
* the sum is the other point where one is at infinity, the point at infinity for opposite
  points, and otherwise the line's third point reflected, with `sumY = slopeTimesStep - y`. -/
def AdditionRelation (p x y u v xx slope sq slopeTimesRun slopeTimesStep run step sumX sumY :
    Nat) : Prop :=
  slope < p ∧ run = (if x = u then (y + y) % p else (u + p - x) % p) ∧
    step = (x + p - thirdX p x u sq) % p ∧
    (y ≠ 0 → v ≠ 0 → ¬(x = u ∧ y ≠ v) →
      slopeTimesRun = if x = u then (xx + (xx + xx) % p) % p else (v + p - y) % p) ∧
    (sumX, sumY) =
      if y = 0 then (u, v) else if v = 0 then (x, y) else if x = u ∧ y ≠ v then (0, 0)
      else (thirdX p x u sq, (slopeTimesStep + p - y) % p)

/-- The chip's flags and choices give `AdditionRelation`. -/
theorem additionRelation_of_flags
    {p X Y U V XX S Sq M₁ M₂ rise dbl triple numerator twoY ux run t sumX step sumY kx ky fx fy
      rx ry : Nat}
    {leftFinite rightFinite both sameX differY opposite active keep : Bool}
    (hleft : leftFinite = decide (Y ≠ 0)) (hright : rightFinite = decide (V ≠ 0))
    (hboth : both = (leftFinite && rightFinite)) (hsameX : sameX = decide (X = U))
    (hdifferY : differY = decide (Y ≠ V)) (hopposite : opposite = (sameX && differY))
    (hactive : active = (both && !opposite))
    (hrise : rise = (V + p - Y) % p) (hdbl : dbl = (XX + XX) % p)
    (htriple : triple = (XX + dbl) % p)
    (hnumerator : numerator = if sameX then triple else rise) (htwoY : twoY = (Y + Y) % p)
    (hux : ux = (U + p - X) % p) (hrun : run = if sameX then twoY else ux) (hS : S < p)
    (hM₁ : active = true → M₁ = numerator)
    (ht : t = (Sq + p - X) % p) (hsumX : sumX = (t + p - U) % p)
    (hstep : step = (X + p - sumX) % p) (hsumY : sumY = (M₂ + p - Y) % p)
    (hkeep : keep = !opposite)
    (hkx : kx = if keep then sumX else 0) (hfx : fx = if rightFinite then kx else X)
    (hrx : rx = if leftFinite then fx else U)
    (hky : ky = if keep then sumY else 0) (hfy : fy = if rightFinite then ky else Y)
    (hry : ry = if leftFinite then fy else V) :
    AdditionRelation p X Y U V XX S Sq M₁ M₂ run step rx ry := by
  have hcx : sumX = thirdX p X U Sq := by rw [hsumX, ht]; rfl
  subst hleft hright hboth hsameX hdifferY hopposite hactive hkeep hrise hdbl htriple hnumerator
    htwoY hux hrun hstep hsumY hkx hfx hrx hky hfy hry
  rw [hcx]
  refine ⟨hS, ?_, rfl, ?_, ?_⟩
  · by_cases hx : X = U <;> simp [hx]
  · intro hy hv hno
    have := hM₁ (by
      by_cases hx : X = U <;> by_cases hyv : Y = V <;> simp [hy, hv, hx, hyv]
      exact hno ⟨hx, hyv⟩)
    rw [this]
    by_cases hx : X = U <;> simp [hx]
  · by_cases hy : Y = 0
    · simp [hy]
    · by_cases hv : V = 0
      · simp [hy, hv]
      · by_cases hno : X = U ∧ Y ≠ V
        · simp [hy, hv, hno.1, hno.2]
        · have hno' : ¬(X = U ∧ ¬Y = V) := hno
          by_cases hx : X = U
          · have hyv : Y = V := by
              by_cases h : Y = V
              · exact h
              · exact absurd ⟨hx, h⟩ hno
            subst hyv
            simp [hv, hx]
          · simp [hy, hv, hx]

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The complete addition chip's program.** For points, the two squares and a second product
below the prime, its values satisfy `AdditionRelation`. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ x y u w xx slope sq m₁ m₂ run step sumX sumY : Limbs,
      x.Named "left_x" F v ∧ y.Named "left_y" F v ∧ u.Named "right_x" F v ∧
        w.Named "right_y" F v ∧ xx.Named "left_square" F v ∧
        slope.NamedOutput "slope" F v ∧ sq.NamedOutput "square" F v ∧
        m₁.NamedOutput "slope_times_run" F v ∧ m₂.NamedOutput "slope_times_step" F v ∧
        run.NamedOutput "run" F v ∧ step.NamedOutput "step" F v ∧
        sumX.NamedOutput "sum_x" F v ∧ sumY.NamedOutput "sum_y" F v ∧
        (x.value F v < prime → y.value F v < prime → u.value F v < prime →
          w.value F v < prime → xx.value F v < prime → sq.value F v < prime →
          m₂.value F v < prime →
            AdditionRelation prime (x.value F v) (y.value F v) (u.value F v) (w.value F v)
              (xx.value F v) (slope.value F v) (sq.value F v) (m₁.value F v) (m₂.value F v)
              (run.value F v) (step.value F v) (sumX.value F v) (sumY.value F v))) := by
  unfold program inputs checks quotientHint productHint
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "left_x") wf fun x s wf => ?_
  refine ChipSpec.step (limbs_spec "left_y") wf fun y s wf => ?_
  refine ChipSpec.step (limbs_spec "right_x") wf fun u s wf => ?_
  refine ChipSpec.step (limbs_spec "right_y") wf fun w s wf => ?_
  refine ChipSpec.step (limbs_spec "left_square") wf fun xx s wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.step (isNonzero_spec y) wf fun leftFinite s wf => ?_
  refine ChipSpec.step (isNonzero_spec w) wf fun rightFinite s wf => ?_
  refine ChipSpec.step (and_spec leftFinite rightFinite) wf fun bothFinite s wf => ?_
  refine ChipSpec.step (xorLimbs_spec x u) wf fun xu s wf => ?_
  refine ChipSpec.step (isNonzero_spec xu) wf fun apartX s wf => ?_
  refine ChipSpec.step (xor_spec apartX one) wf fun sameX s wf => ?_
  refine ChipSpec.step (xorLimbs_spec y w) wf fun yw s wf => ?_
  refine ChipSpec.step (isNonzero_spec yw) wf fun differY s wf => ?_
  refine ChipSpec.step (and_spec sameX differY) wf fun opposite s wf => ?_
  refine ChipSpec.step (xor_spec opposite one) wf fun notOpposite s wf => ?_
  refine ChipSpec.step (and_spec bothFinite notOpposite) wf fun active s wf => ?_
  refine ChipSpec.step (subtract_spec w y) wf fun rise s wf => ?_
  refine ChipSpec.step (addField_spec xx xx) wf fun dbl s wf => ?_
  refine ChipSpec.step (addField_spec xx dbl) wf fun triple s wf => ?_
  refine ChipSpec.step (select_spec sameX triple rise) wf fun numerator s wf => ?_
  refine ChipSpec.step (addField_spec y y) wf fun twoY s wf => ?_
  refine ChipSpec.step (subtract_spec u x) wf fun ux s wf => ?_
  refine ChipSpec.step (choose_spec sameX twoY ux) wf fun run s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun slope s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun m₁ s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun square s wf => ?_
  refine ChipSpec.step (canonical_spec slope) wf fun _ s wf => ?_
  refine ChipSpec.step (assertLimbsEqualWhere_spec active m₁ numerator) wf fun _ s wf => ?_
  refine ChipSpec.step (subtract_spec square x) wf fun t s wf => ?_
  refine ChipSpec.step (subtract_spec t u) wf fun sumX s wf => ?_
  refine ChipSpec.step (subtract_spec x sumX) wf fun step s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun m₂ s wf => ?_
  refine ChipSpec.step (subtract_spec m₂ y) wf fun sumY s wf => ?_
  refine ChipSpec.step (xor_spec opposite one) wf fun keep s wf => ?_
  refine ChipSpec.step (keepWhere_spec keep sumX) wf fun kx s wf => ?_
  refine ChipSpec.step (select_spec rightFinite kx x) wf fun fx s wf => ?_
  refine ChipSpec.step (keepWhere_spec keep sumY) wf fun ky s wf => ?_
  refine ChipSpec.step (select_spec rightFinite ky y) wf fun fy s wf => ?_
  refine ChipSpec.step (choose_spec leftFinite fx u) wf fun resultX s wf => ?_
  refine ChipSpec.step (choose_spec leftFinite fy w) wf fun resultY s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope" slope) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "square" square) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope_times_run" m₁) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "slope_times_step" m₂) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "run" run) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "step" step) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "sum_x" resultX) wf fun _ s wf => ?_
  refine ChipSpec.last (Limbs.output_spec "sum_y" resultY) wf
    fun _ F v hx hy hu hw hxx hone hleft hright hboth hxu hapartX hsameX hyw
      hdifferY hopposite hnotOpposite hactive hrise hdbl htriple hnumerator htwoY hux hrun _ _ _
      hcanon hequal ht hsumX hstep _ hsumY hkeep hkx hfx hky hfy hrx hry hs hsq hm₁ hm₂ orun
      ostep ox
      oy => ?_
  refine ⟨x, y, u, w, xx, slope, square, m₁, m₂, run, step, resultX, resultY, hx, hy, hu, hw,
    hxx, hs, hsq, hm₁, hm₂, orun, ostep, ox, oy, fun hX hY hU hW hXX hSQ hM₂ => ?_⟩
  dsimp only at hone hsameX hboth hopposite hnotOpposite hactive hrise hdbl htriple hnumerator
  dsimp only at htwoY hux hrun hcanon hequal ht hsumX hstep hsumY hkeep hkx hfx hky hfy
  dsimp only at hrx hry
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hcanon
  have hone0 : F.val v one.expr 0 = true := by rw [hone]; decide
  have hdbl' := hdbl hXX hXX
  have ht' := ht hSQ hX
  have hsumX' := hsumX (by rw [ht']; exact Nat.mod_lt _ hpos) hU
  refine additionRelation_of_flags (eq_decide_of_iff hleft) (eq_decide_of_iff hright)
    (hboth 0 (by decide))
    (DoubleAdd.flag_not (congrFun hsameX 0) hone0 (hapartX.trans (not_congr hxu)))
    (eq_decide_of_iff (hdifferY.trans (not_congr hyw))) (hopposite 0 (by decide))
    ((hactive 0 (by decide)).trans (by rw [congrFun hnotOpposite 0, hone0, Bool.xor_true]))
    (hrise hW hY) hdbl' (htriple hXX (by rw [hdbl']; exact Nat.mod_lt _ hpos)) hnumerator
    (htwoY hY hY) (hux hU hX) hrun hcanon hequal ht' hsumX'
    (hstep hX (by rw [hsumX']; exact Nat.mod_lt _ hpos)) (hsumY hM₂ hY)
    (show F.val v keep.expr 0 = !F.val v opposite.expr 0 from by
      rw [congrFun hkeep 0, hone0, Bool.xor_true]) hkx hfx hrx hky hfy hry

theorem additionChip_sound : additionChip.Sound = true := addition.sound.2.1

/-- **Soundness of the complete addition chip.** If its constraints hold on committed vectors
`v`, then for points, the two squares and a second product below the prime, the values in its
inputs and outputs satisfy `AdditionRelation`. -/
theorem addition_sound (v : Nat → Bits) (h : additionChip.Holds v) :
    chipValue v additionChip.input "left_x" < prime →
    chipValue v additionChip.input "left_y" < prime →
    chipValue v additionChip.input "right_x" < prime →
    chipValue v additionChip.input "right_y" < prime →
    chipValue v additionChip.input "left_square" < prime →
    chipValue v additionChip.output "square" < prime →
    chipValue v additionChip.output "slope_times_step" < prime →
      AdditionRelation prime (chipValue v additionChip.input "left_x")
        (chipValue v additionChip.input "left_y") (chipValue v additionChip.input "right_x")
        (chipValue v additionChip.input "right_y")
        (chipValue v additionChip.input "left_square") (chipValue v additionChip.output "slope")
        (chipValue v additionChip.output "square")
        (chipValue v additionChip.output "slope_times_run")
        (chipValue v additionChip.output "slope_times_step")
        (chipValue v additionChip.output "run") (chipValue v additionChip.output "step")
        (chipValue v additionChip.output "sum_x") (chipValue v additionChip.output "sum_y") := by
  obtain ⟨-, F, hF, x, y, u, w, xx, slope, sq, m₁, m₂, run, step, sumX, sumY, hx, hy, hu, hw, hxx,
    hs, hsq, hm₁, hm₂, orun, ostep, ox, oy, hrelation⟩ :=
    program_spec.holds_declared additionChip_eq.symm additionChip_sound v h
  have hsound := additionChip_sound
  rw [hx.value hF hsound, hy.value hF hsound, hu.value hF hsound, hw.value hF hsound,
    hxx.value hF hsound, hs.value hF hsound, hsq.value hF hsound, hm₁.value hF hsound,
    hm₂.value hF hsound,
    orun.value hF hsound, ostep.value hF hsound, ox.value hF hsound,
    oy.value hF hsound] at hrelation
  exact hrelation

/-- The addition's equations over the field, with the square and the two products in place. -/
def AdditionSum (p x y u v xx slope sumX sumY : Nat) : Prop :=
  (y ≠ 0 → v ≠ 0 → ¬(x = u ∧ y ≠ v) →
    slope * (if x = u then (y + y) % p else (u + p - x) % p) % p =
      if x = u then (xx + (xx + xx) % p) % p else (v + p - y) % p) ∧
  (sumX, sumY) =
    if y = 0 then (u, v) else if v = 0 then (x, y) else if x = u ∧ y ≠ v then (0, 0)
    else (chordX p x u slope,
      (slope * ((x + p - chordX p x u slope) % p) % p + p - y) % p)

/-- The chip's relation with the slope's square and the two products gives the addition's
equations. -/
theorem additionSum_of_relation {p x y u v xx slope sq m₁ m₂ run step sumX sumY : Nat}
    (h : AdditionRelation p x y u v xx slope sq m₁ m₂ run step sumX sumY)
    (hsq : sq = slope * slope % p) (h₁ : m₁ = slope * run % p) (h₂ : m₂ = slope * step % p) :
    slope < p ∧ AdditionSum p x y u v xx slope sumX sumY := by
  obtain ⟨hslope, hrun, hstep, hline, hsum⟩ := h
  subst hrun hstep hsq h₁ h₂
  exact ⟨hslope, hline, hsum⟩

end Gadgets.CompleteAdd
