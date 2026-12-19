import Epoch.Gadgets.CurvePoint
import Epoch.Proofs.Gadgets.ChordAddition

/-!
# The curve point chip, proved

`checkPoint_spec`: where the check's constraints hold, the point's coordinates are below the
prime and satisfy the curve's equation modulo it; and the check gives out the square of `x` and
`-y`.
-/

namespace Gadgets.CurvePoint

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord
  Gadgets.ChordAddition

/-- What the chip's constraints say of its values: the coordinates are below the prime, `y^2` is
`x^3 + 5` for an `x^3` below the prime, and `negated` is `-y`. -/
def PointRelation (p x y cube ySquare negated : Nat) : Prop :=
  x < p ∧ y < p ∧ (cube < p → ySquare = (cube + 5) % p) ∧ negated = (0 + p - y) % p

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The curve point chip's program.** Its values satisfy `PointRelation`. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ x y cube ySquare negated : Limbs,
      x.Named "x" F v ∧ y.Named "y" F v ∧ cube.Named "cube" F v ∧
        ySquare.Named "y_square" F v ∧ negated.NamedOutput "negated_y" F v ∧
        PointRelation prime (x.value F v) (y.value F v) (cube.value F v) (ySquare.value F v)
          (negated.value F v)) := by
  unfold program inputs checks
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "x") wf fun x s wf => ?_
  refine ChipSpec.step (limbs_spec "y") wf fun y s wf => ?_
  refine ChipSpec.step (limbs_spec "cube") wf fun cube s wf => ?_
  refine ChipSpec.step (limbs_spec "y_square") wf fun ySquare s wf => ?_
  refine ChipSpec.step (canonical_spec x) wf fun _ s wf => ?_
  refine ChipSpec.step (canonical_spec y) wf fun _ s wf => ?_
  refine ChipSpec.step (constantLimbs_spec 5 (by decide)) wf fun five s wf => ?_
  refine ChipSpec.step (addField_spec cube five) wf fun right s wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.step (assertLimbsEqualWhere_spec one right ySquare) wf fun _ s wf => ?_
  refine ChipSpec.step (constantLimbs_spec 0 (by decide)) wf fun zero s wf => ?_
  refine ChipSpec.step (subtract_spec zero y) wf fun negated s wf => ?_
  refine ChipSpec.last (Limbs.output_spec "negated_y" negated) wf
    fun _ F v hx hy hcube hySquare hX hY hfive hright hone hequal hzero hnegated o => ?_
  dsimp only at hfive hright hone hequal hzero hnegated
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  have hlarge : 5 < prime := Nat.lt_of_lt_of_le (by decide) (Modulus.top (p := prime))
  have hone0 : F.val v one.expr 0 = true := by rw [hone]; decide
  refine ⟨x, y, cube, ySquare, negated, hx, hy, hcube, hySquare, o, hX, hY, fun hC => ?_, ?_⟩
  · rw [← hequal hone0, hright hC (hfive ▸ hlarge), hfive]
  · rw [hnegated (hzero ▸ hpos) hY, hzero]

theorem pointChip_sound : pointChip.Sound = true := point.sound.2.1

/-- **Soundness of the curve point chip.** If its constraints hold on committed vectors `v`,
the values in its inputs and its output satisfy `PointRelation`. -/
theorem point_sound (v : Nat → Bits) (h : pointChip.Holds v) :
    PointRelation prime (chipValue v pointChip.input "x") (chipValue v pointChip.input "y")
      (chipValue v pointChip.input "cube") (chipValue v pointChip.input "y_square")
      (chipValue v pointChip.output "negated_y") := by
  obtain ⟨-, F, hF, x, y, cube, ySquare, negated, hx, hy, hcube, hySquare, o, hrelation⟩ :=
    program_spec.holds_declared pointChip_eq.symm pointChip_sound v h
  have hsound := pointChip_sound
  rw [hx.value hF hsound, hy.value hF hsound, hcube.value hF hsound, hySquare.value hF hsound,
    o.value hF hsound] at hrelation
  exact hrelation

/-- The output of a call of a chip whose output is one value in limbs, found by `id`: it holds
the number in the call's vectors of its name. -/
theorem output_of_call (id : String → Nat) (env : Env) (k : Nat) (name : String)
    (outs : Values (limbSegments id name)) (h : outs = Values.of _ k) :
    match outs with
    | (low, top, ()) =>
      chipValue (fun i => env (.call k i)) id name = FieldValue.value env ⟨low, top⟩ := by
  subst h
  exact chipValue_of_values _
    (fun i row hrow => by
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
      exact (Value.eval_whole env 64 _ hrow).symm)
    (fun i row hrow => by
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]
      exact (Value.eval_whole env 63 _ hrow).symm)

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The check of a curve point, in a circuit program.** The coordinates are below the prime
and satisfy the curve's equation modulo it; the check gives out `x^2` and `-y`. -/
theorem checkPoint_spec (point : PointValue) :
    Spec (checkPoint point) (fun r env =>
      point.x.value env < prime ∧ point.y.value env < prime ∧
        point.y.value env * point.y.value env % prime =
          (point.x.value env * point.x.value env % prime * point.x.value env % prime + 5) %
            prime ∧
        r.square.value env = point.x.value env * point.x.value env % prime ∧
        r.negatedY.value env = (0 + prime - point.y.value env) % prime) := by
  unfold checkPoint
  refine composite_spec ?_
  refine Spec.seq (Spec.true _) fun square => ?_
  refine Spec.seq (Spec.true _) fun cube => ?_
  refine Spec.seq (Spec.true _) fun ySquare => ?_
  dsimp only
  refine Spec.seq (callTyped_spec CurvePoint.point _) fun outs => ?_
  obtain ⟨negatedLow, negatedTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.seq (assertProduct_spec point.x point.x square) fun _ => ?_
  refine Spec.seq (assertProduct_spec square point.x cube) fun _ => ?_
  refine Spec.seq (assertProduct_spec point.y point.y ySquare) fun _ => ?_
  refine Spec.pure fun env hySquare hcube hsquare ⟨k, houts, hholds, hinputs⟩ _ _ _ => ?_
  obtain ⟨hx, hxt, hy, hyt, hc, hct, hs, hst, -⟩ := hinputs
  have hrelation := point_sound (fun id => env (.call k id)) hholds
  rw [chipValue_of_values point.x hx hxt, chipValue_of_values point.y hy hyt,
    chipValue_of_values cube hc hct, chipValue_of_values ySquare hs hst] at hrelation
  have hout := output_of_call pointChip.output env k "negated_y" (negatedLow, negatedTop, ())
    houts
  rw [hout] at hrelation
  obtain ⟨hX, hY, hcurve, hnegated⟩ := hrelation
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  have hC : cube.value env < prime := by rw [hcube]; exact Nat.mod_lt _ hpos
  refine ⟨hX, hY, ?_, hsquare, hnegated⟩
  rw [← hySquare, hcurve hC, hcube, hsquare]

end Gadgets.CurvePoint
