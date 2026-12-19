import Epoch.Gadgets.ChordAddition
import Epoch.Proofs.Gadgets.Chord
import Epoch.Proofs.Gadgets.FieldValue

/-!
# Pallas point addition by the chord, proved

`chordAdd left right` gives values that satisfy `ChordSum` for some slope: the chord chip's
equations (`chord_sound`) with its two products checked by the product chip
(`assertProduct_spec`). `ChordSum` is the addition's equations over numbers modulo the prime;
that they make the sum of two curve points is a fact about the curve, stated apart from any chip.
-/

namespace Gadgets.ChordAddition

open Arithmetization Gadgets.FieldProduct Gadgets.Chord

/-- The equations of the chord addition of `(x, y)` and `(u, v)` with slope `slope`, modulo `p`:

* finite points with the same `x` have `y` of different parity, so they are not equal;
* finite points with different `x` have `slope * (u - x) = v - y`;
* the sum is the other point where one is at infinity, the point at infinity for finite points
  with the same `x`, and otherwise `(chordX, slope * (x - chordX) - y)`. -/
def ChordSum (p x y u v slope sumX sumY : Nat) : Prop :=
  (y ≠ 0 → v ≠ 0 → x = u → y % 2 ≠ v % 2) ∧
    (y ≠ 0 → v ≠ 0 → x ≠ u → slope * ((u + p - x) % p) % p = (v + p - y) % p) ∧
    (sumX, sumY) =
      if y = 0 then (u, v) else if v = 0 then (x, y) else if x = u then (0, 0)
      else (chordX p x u slope,
        (slope * ((x + p - chordX p x u slope) % p) % p + p - y) % p)

/-- The chord chip's relation, with its two products those of the slope, is the addition's
equations. -/
theorem chordSum_of_relation {p x y u v slope m₁ m₂ run step sumX sumY : Nat}
    (h : ChordRelation p x y u v slope m₁ m₂ run step sumX sumY) (h₁ : m₁ = slope * run % p)
    (h₂ : m₂ = slope * step % p) : slope < p ∧ ChordSum p x y u v slope sumX sumY := by
  obtain ⟨hslope, hrun, hstep, hparity, hline, hsum⟩ := h
  subst hrun hstep h₁ h₂
  exact ⟨hslope, hparity, hline, hsum⟩

/-- The outputs of a call of a chip whose outputs are seven values in limbs, found by `id`: each
holds the number in the call's vectors of its name. The ids are any function's, so that nothing
here computes a chip. -/
theorem outputs_of_call (id : String → Nat) (env : Env) (k : Nat)
    (outs : Values (["slope", "slope_times_run", "slope_times_step", "run", "step", "sum_x",
      "sum_y"].flatMap (limbSegments id)))
    (h : outs = Values.of _ k) :
    match outs with
    | (slopeLow, slopeTop, firstLow, firstTop, secondLow, secondTop, runLow, runTop, stepLow,
        stepTop, xLow, xTop, yLow, yTop, ()) =>
      chipValue (fun i => env (.call k i)) id "slope" =
        FieldValue.value env ⟨slopeLow, slopeTop⟩ ∧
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
  exact ⟨hout "slope", hout "slope_times_run", hout "slope_times_step", hout "run", hout "step",
    hout "sum_x", hout "sum_y"⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The chord addition, in a circuit program.** For points with coordinates below the prime,
the result satisfies the addition's equations for some slope below the prime. -/
theorem chordAdd_spec (left right : PointValue) :
    Spec (chordAdd left right) (fun r env =>
      left.x.value env < prime → left.y.value env < prime → right.x.value env < prime →
      right.y.value env < prime →
        ∃ slope < prime, ChordSum prime (left.x.value env) (left.y.value env)
          (right.x.value env) (right.y.value env) slope (r.x.value env) (r.y.value env)) := by
  unfold chordAdd
  refine composite_spec ?_
  dsimp only
  refine Spec.seq (callTyped_spec chord _) fun outs => ?_
  obtain ⟨slopeLow, slopeTop, firstLow, firstTop, secondLow, secondTop, runLow, runTop, stepLow,
    stepTop, xLow, xTop, yLow, yTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.seq (assertProduct_spec _ _ _) fun _ => ?_
  refine Spec.seq (assertProduct_spec _ _ _) fun _ => ?_
  refine Spec.pure fun env hstep hrun ⟨k, houts, hholds, hinputs⟩ hX hY hU hV => ?_
  obtain ⟨hx, hxt, hy, hyt, hu, hut, hv, hvt, -⟩ := hinputs
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  have hrelation := chord_sound (fun id => env (.call k id)) hholds
  rw [chipValue_of_values left.x hx hxt, chipValue_of_values left.y hy hyt,
    chipValue_of_values right.x hu hut, chipValue_of_values right.y hv hvt] at hrelation
  obtain ⟨es, e₁, e₂, erun, estep, ex, ey⟩ := outputs_of_call chordChip.output env k
    (slopeLow, slopeTop, firstLow, firstTop, secondLow, secondTop, runLow, runTop, stepLow,
      stepTop, xLow, xTop, yLow, yTop, ()) houts
  rw [es, e₁, e₂, erun, estep, ex, ey] at hrelation
  have hrel := hrelation hX hY hU hV (by rw [hstep]; exact Nat.mod_lt _ hpos)
  obtain ⟨hlt, hsum⟩ := chordSum_of_relation hrel hrun hstep
  exact ⟨_, hlt, hsum⟩

end Gadgets.ChordAddition
