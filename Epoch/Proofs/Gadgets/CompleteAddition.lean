import Epoch.Gadgets.CompleteAddition
import Epoch.Proofs.Gadgets.CompleteAdd
import Epoch.Proofs.Gadgets.ChordAddition
import Epoch.Proofs.Gadgets.Square

/-!
# Pallas point addition, complete, proved

`completeAdd left right` gives values that satisfy `AdditionSum` for some slope and the square
of the left point's `x`: the complete addition chip's equations (`addition_sound`) with its two
squares checked by the square chip and its two products by the product chip. That
`AdditionSum` makes the sum of two curve points is a fact about the curve, stated apart from
any chip.
-/

namespace Gadgets.CompleteAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.CompleteAdd
  Gadgets.Square

/-- The outputs of a call of the complete addition chip, found by `id`: each holds the number in
the call's vectors of its name. -/
theorem outputs_of_call (id : String → Nat) (env : Env) (k : Nat)
    (outs : Values (["slope", "square", "slope_times_run", "slope_times_step", "run", "step",
      "sum_x", "sum_y"].flatMap (Chord.limbSegments id)))
    (h : outs = Values.of _ k) :
    match outs with
    | (slopeLow, slopeTop, squareLow, squareTop, firstLow, firstTop, secondLow, secondTop,
        runLow, runTop, stepLow, stepTop, xLow, xTop, yLow, yTop, ()) =>
      chipValue (fun i => env (.call k i)) id "slope" =
        FieldValue.value env ⟨slopeLow, slopeTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "square" =
        FieldValue.value env ⟨squareLow, squareTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "slope_times_run" =
        FieldValue.value env ⟨firstLow, firstTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "slope_times_step" =
        FieldValue.value env ⟨secondLow, secondTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "run" = FieldValue.value env ⟨runLow, runTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "step" =
        FieldValue.value env ⟨stepLow, stepTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "sum_x" = FieldValue.value env ⟨xLow, xTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "sum_y" = FieldValue.value env ⟨yLow, yTop⟩ := by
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
  exact ⟨hout "slope", hout "square", hout "slope_times_run", hout "slope_times_step",
    hout "run", hout "step", hout "sum_x", hout "sum_y"⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The complete addition, in a circuit program.** For points with coordinates below the
prime, the result satisfies the addition's equations for some slope below the prime. -/
theorem completeAdd_spec (left right : PointValue) :
    Spec (completeAdd left right) (fun r env =>
      left.x.value env < prime → left.y.value env < prime → right.x.value env < prime →
      right.y.value env < prime →
        ∃ slope < prime, AdditionSum prime (left.x.value env) (left.y.value env)
          (right.x.value env) (right.y.value env)
          (left.x.value env * left.x.value env % prime) slope (r.x.value env)
          (r.y.value env)) := by
  unfold completeAdd
  refine composite_spec ?_
  refine Spec.seq (Spec.true _) fun leftSquare => ?_
  refine Spec.seq (assertSquare_spec left.x leftSquare) fun _ => ?_
  dsimp only
  refine Spec.seq (callTyped_spec addition _) fun outs => ?_
  obtain ⟨slopeLow, slopeTop, squareLow, squareTop, firstLow, firstTop, secondLow, secondTop,
    runLow, runTop, stepLow, stepTop, xLow, xTop, yLow, yTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.seq (assertSquare_spec _ _) fun _ => ?_
  refine Spec.seq (assertProduct_spec _ _ _) fun _ => ?_
  refine Spec.seq (assertProduct_spec _ _ _) fun _ => ?_
  refine Spec.pure fun env hstep hrun hsquare ⟨k, houts, hholds, hinputs⟩ hleft _
    hX hY hU hV => ?_
  obtain ⟨hx, hxt, hy, hyt, hu, hut, hv, hvt, hxx, hxxt, -⟩ := hinputs
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  have hrelation := addition_sound (fun id => env (.call k id)) hholds
  rw [chipValue_of_values left.x hx hxt, chipValue_of_values left.y hy hyt,
    chipValue_of_values right.x hu hut, chipValue_of_values right.y hv hvt,
    chipValue_of_values leftSquare hxx hxxt] at hrelation
  obtain ⟨es, esq, e₁, e₂, erun, estep, ex, ey⟩ := outputs_of_call additionChip.output env k
    (slopeLow, slopeTop, squareLow, squareTop, firstLow, firstTop, secondLow, secondTop,
      runLow, runTop, stepLow, stepTop, xLow, xTop, yLow, yTop, ()) houts
  rw [es, esq, e₁, e₂, erun, estep, ex, ey] at hrelation
  have hrel := hrelation hX hY hU hV (by rw [hleft]; exact Nat.mod_lt _ hpos)
    (by rw [hsquare]; exact Nat.mod_lt _ hpos) (by rw [hstep]; exact Nat.mod_lt _ hpos)
  obtain ⟨hlt, hsum⟩ := additionSum_of_relation hrel hsquare hrun hstep
  rw [hleft] at hsum
  exact ⟨_, hlt, hsum⟩

end Gadgets.CompleteAddition
