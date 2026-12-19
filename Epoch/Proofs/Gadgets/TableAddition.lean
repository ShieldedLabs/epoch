import Epoch.Gadgets.TableAddition
import Epoch.Proofs.Gadgets.Lookup
import Epoch.Proofs.Gadgets.ChordAddition
import Epoch.Proofs.Gadgets.TableStep

/-!
# Adding a table's entry to a point, proved

`addEntry_spec`: the result satisfies the addition's equations for the point and the entry the
digit names, for any table.
-/

namespace Gadgets.TableAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Chord Gadgets.TableStep

/-- The outputs of a call of a chip whose outputs are a point's two coordinates in limbs, found
by `id`: each holds the number in the call's vectors of its name. The ids are any function's, so
that nothing here computes a chip. -/
theorem pointOutputs_of_call (id : String → Nat) (env : Env) (k : Nat)
    (outs : Values (Lookup.limbSegments id "x" ++ Lookup.limbSegments id "y"))
    (h : outs = Values.of _ k) :
    match outs with
    | (xLow, xTop, yLow, yTop, ()) =>
      chipValue (fun i => env (.call k i)) id "x" = FieldValue.value env ⟨xLow, xTop⟩ ∧
      chipValue (fun i => env (.call k i)) id "y" = FieldValue.value env ⟨yLow, yTop⟩ := by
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
  exact ⟨hout "x", hout "y"⟩

/-- The digit a ten-bit value holds in `env`. -/
abbrev digitIn (env : Env) (digit : Value 10) : Nat := number (digit.term.eval env) 10

/-- **A table's entry, in a circuit program**: the point's coordinates are the entry's low 255
bits and its next 255. -/
theorem entryPoint_spec (name : String) (entry : Nat → Nat) (digit : Value 10) :
    Spec (entryPoint name entry digit) (fun r env =>
      r.x.value env = entry (digitIn env digit) / 2 ^ 0 % 2 ^ 255 ∧
        r.y.value env = entry (digitIn env digit) / 2 ^ 255 % 2 ^ 255) := by
  unfold entryPoint
  refine Spec.seq (callTyped_spec (Lookup.table name entry) _) fun outs => ?_
  obtain ⟨xLow, xTop, yLow, yTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.pure fun env ⟨k, houts, hholds, hinputs⟩ => ?_
  obtain ⟨hdigit, -⟩ := hinputs
  obtain ⟨ex, ey⟩ := pointOutputs_of_call (Lookup.tableChip entry).output env k
    (xLow, xTop, yLow, yTop, ()) houts
  have hd : number (env (.call k ((Lookup.tableChip entry).input "digit"))) 10 =
      digitIn env digit := number_congr 10 fun i hi => hdigit 0 i hi
  have hx := Lookup.table_coordinate entry (fun id => env (.call k id)) hholds
    (name := "x") (start := 0) (by simp)
  have hy := Lookup.table_coordinate entry (fun id => env (.call k id)) hholds
    (name := "y") (start := 255) (by simp)
  rw [hd] at hx hy
  exact ⟨by rw [← ex, hx], by rw [← ey, hy]⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **Adding a table's entry, in a circuit program.** For a point and an entry with coordinates
below the prime, the result satisfies the addition's equations for some slope. -/
theorem addEntry_spec (name : String) (entry : Nat → Nat) (point : PointValue)
    (digit : Value 10) :
    Spec (addEntry name entry point digit) (fun r env =>
      point.x.value env < prime → point.y.value env < prime →
      entry (digitIn env digit) / 2 ^ 0 % 2 ^ 255 < prime →
      entry (digitIn env digit) / 2 ^ 255 % 2 ^ 255 < prime →
        ∃ slope < prime, ChordSum prime (point.x.value env) (point.y.value env)
          (entry (digitIn env digit) / 2 ^ 0 % 2 ^ 255)
          (entry (digitIn env digit) / 2 ^ 255 % 2 ^ 255) slope (r.x.value env)
          (r.y.value env)) := by
  unfold addEntry
  refine Spec.seq (entryPoint_spec name entry digit) fun t => ?_
  exact (chordAdd_spec point t).mono fun r env h ⟨hx, hy⟩ hpx hpy hex hey => by
    rw [← hx] at hex ⊢
    rw [← hy] at hey ⊢
    exact h hpx hpy hex hey

/-- The equations of a table step for the point `(x, y)`, the entry `(u, v)` and the entry's
double `(twiceX, twiceY)`, with slope `slope`, modulo `p`:

* the point is not at infinity, and its `x` is not that of the entry's double;
* a point with the entry's `x` has `y` of the entry's parity, so it is the entry;
* a point with another `x` has `slope * (u - x) = v - y`;
* the sum is the entry's double for the entry itself, and otherwise
  `(chordX, slope * (x - chordX) - y)`. -/
def StepSum (p x y u v twiceX twiceY slope sumX sumY : Nat) : Prop :=
  y ≠ 0 ∧ x ≠ twiceX ∧ (x = u → y % 2 = v % 2) ∧
    (x ≠ u → slope * ((u + p - x) % p) % p = (v + p - y) % p) ∧
    (sumX, sumY) =
      if x = u then (twiceX, twiceY)
      else (chordX p x u slope,
        (slope * ((x + p - chordX p x u slope) % p) % p + p - y) % p)

/-- The step chip's relation, with its two products those of the slope, is the step's
equations. -/
theorem stepSum_of_relation {p x y u v tx ty slope m₁ m₂ run step sumX sumY : Nat}
    (h : StepRelation p x y u v tx ty slope m₁ m₂ run step sumX sumY)
    (h₁ : m₁ = slope * run % p) (h₂ : m₂ = slope * step % p) :
    slope < p ∧ StepSum p x y u v tx ty slope sumX sumY := by
  obtain ⟨hslope, hrun, hstep, hfinite, hapart, hparity, hline, hsum⟩ := h
  subst hrun hstep h₁ h₂
  exact ⟨hslope, hfinite, hapart, hparity, hline, hsum⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The table step addition, in a circuit program.** For a point and an entry with coordinates
below the prime, the result satisfies the step's equations for some slope below the prime. -/
theorem stepAdd_spec (point entry twice : PointValue) :
    Spec (stepAdd point entry twice) (fun r env =>
      point.x.value env < prime → point.y.value env < prime → entry.x.value env < prime →
      entry.y.value env < prime →
        ∃ slope < prime, StepSum prime (point.x.value env) (point.y.value env)
          (entry.x.value env) (entry.y.value env) (twice.x.value env) (twice.y.value env) slope
          (r.x.value env) (r.y.value env)) := by
  unfold stepAdd
  refine composite_spec ?_
  dsimp only
  refine Spec.seq (callTyped_spec TableStep.step _) fun outs => ?_
  obtain ⟨slopeLow, slopeTop, firstLow, firstTop, secondLow, secondTop, runLow, runTop, stepLow,
    stepTop, xLow, xTop, yLow, yTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.seq (assertProduct_spec _ _ _) fun _ => ?_
  refine Spec.seq (assertProduct_spec _ _ _) fun _ => ?_
  refine Spec.pure fun env hstep hrun ⟨k, houts, hholds, hinputs⟩ hX hY hU hV => ?_
  obtain ⟨hx, hxt, hy, hyt, hu, hut, hv, hvt, htx, htxt, hty, htyt, -⟩ := hinputs
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  have hrelation := step_sound (fun id => env (.call k id)) hholds
  rw [chipValue_of_values point.x hx hxt, chipValue_of_values point.y hy hyt,
    chipValue_of_values entry.x hu hut, chipValue_of_values entry.y hv hvt,
    chipValue_of_values twice.x htx htxt, chipValue_of_values twice.y hty htyt] at hrelation
  obtain ⟨es, e₁, e₂, erun, estep, ex, ey⟩ := outputs_of_call stepChip.output env k
    (slopeLow, slopeTop, firstLow, firstTop, secondLow, secondTop, runLow, runTop, stepLow,
      stepTop, xLow, xTop, yLow, yTop, ()) houts
  rw [es, e₁, e₂, erun, estep, ex, ey] at hrelation
  have hrel := hrelation hX hY hU hV (by rw [hstep]; exact Nat.mod_lt _ hpos)
  obtain ⟨hlt, hsum⟩ := stepSum_of_relation hrel hrun hstep
  exact ⟨_, hlt, hsum⟩

/-- The `x` of a table's entry: its low 255 bits. -/
abbrev entryX (entry : Nat → Nat) (d : Nat) : Nat := entry d / 2 ^ 0 % 2 ^ 255

/-- The `y` of a table's entry: its next 255 bits. -/
abbrev entryY (entry : Nat → Nat) (d : Nat) : Nat := entry d / 2 ^ 255 % 2 ^ 255

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **One step of a hash over tables, in a circuit program.** For a point and an entry with
coordinates below the prime, the result satisfies the step's equations for the point, the entry
the digit names and the entry of the second table at the same digit, for any two tables. -/
theorem hashStep_spec (name nameTwice : String) (entry entryTwice : Nat → Nat)
    (point : PointValue) (digit : Value 10) :
    Spec (hashStep name nameTwice entry entryTwice point digit) (fun r env =>
      point.x.value env < prime → point.y.value env < prime →
      entryX entry (digitIn env digit) < prime → entryY entry (digitIn env digit) < prime →
        ∃ slope < prime, StepSum prime (point.x.value env) (point.y.value env)
          (entryX entry (digitIn env digit)) (entryY entry (digitIn env digit))
          (entryX entryTwice (digitIn env digit)) (entryY entryTwice (digitIn env digit)) slope
          (r.x.value env) (r.y.value env)) := by
  unfold hashStep
  refine Spec.seq (entryPoint_spec name entry digit) fun t => ?_
  refine Spec.seq (entryPoint_spec nameTwice entryTwice digit) fun twice => ?_
  exact (stepAdd_spec point t twice).mono fun r env h ⟨hx', hy'⟩ ⟨hx, hy⟩ hpx hpy hex hey => by
    show ∃ slope < prime, StepSum prime _ _ (entry _ / 2 ^ 0 % 2 ^ 255)
      (entry _ / 2 ^ 255 % 2 ^ 255) (entryTwice _ / 2 ^ 0 % 2 ^ 255)
      (entryTwice _ / 2 ^ 255 % 2 ^ 255) slope _ _
    rw [← hx, ← hy, ← hx', ← hy']
    exact h hpx hpy (hx ▸ hex) (hy ▸ hey)

end Gadgets.TableAddition
