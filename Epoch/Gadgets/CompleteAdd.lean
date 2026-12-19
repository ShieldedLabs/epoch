import Epoch.Gadgets.Chord

/-!
# The complete addition chip

The sum of two points of the curve, each possibly the point at infinity, for every case: the
chord for points with different `x`, the tangent for a point added to itself, the point at
infinity for opposite points, and the other point where one is at infinity. The chord chip has
no witness for equal points; this one takes the square of the left point's `x`, from which the
tangent's numerator `3 x^2` comes.

It holds all of the addition but the slope's square and its two field products, of the slope
with `run` and with `step`, which it gives out: so it is small, and the square and the products
are the square chip's and the product chip's.

The design is ShieldedLabs/epoch-joinsplit's `pallasAddValidated`.
-/

namespace Gadgets.CompleteAdd

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-- The field values the chip takes, in order, by the names of their limbs' inputs. -/
def valueNames : List String :=
  ["left_x", "left_y", "right_x", "right_y", "left_square"]

/-- The chip's inputs: the values of `valueNames`, in limbs. -/
structure Inputs where
  x          : Limbs
  y          : Limbs
  u          : Limbs
  v          : Limbs
  leftSquare : Limbs

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let x ← limbs "left_x"
  let y ← limbs "left_y"
  let u ← limbs "right_x"
  let v ← limbs "right_y"
  let leftSquare ← limbs "left_square"
  return ⟨x, y, u, v, leftSquare⟩

/-- The chip's checks, of its inputs. The slope, its square and its two products are the chip's
own, which hints compute. -/
def checks (inputs : Inputs) : BuilderM Unit := do
  let ⟨x, y, u, v, leftSquare⟩ := inputs
  let one ← constant 1 1
  -- The flags. A finite point has a nonzero `y`; finite points with the same `x` are equal or
  -- opposite.
  let leftFinite ← isNonzero y
  let rightFinite ← isNonzero v
  let bothFinite ← and leftFinite rightFinite
  let sameX ← xor (← isNonzero (← Limbs.zipWithM xor x u)) one
  let differY ← isNonzero (← Limbs.zipWithM xor y v)
  let opposite ← and sameX differY
  let active ← and bothFinite (← xor opposite one)
  -- The line: the chord, or the tangent for a point added to itself.
  let rise ← subtract prime v y
  let triple ← addField prime leftSquare (← addField prime leftSquare leftSquare)
  let numerator ← select sameX triple rise
  let run ← choose sameX (← addField prime y y) (← subtract prime u x)
  let slope ← quotientHint prime numerator run
  let slopeTimesRun ← productHint prime slope run
  let square ← productHint prime slope slope
  canonical prime slope
  assertLimbsEqualWhere active slopeTimesRun numerator
  let sumX ← subtract prime (← subtract prime square x) u
  let step ← subtract prime x sumX
  let slopeTimesStep ← productHint prime slope step
  let sumY ← subtract prime slopeTimesStep y
  -- The sum.
  let keep ← xor opposite one
  let finiteX ← select rightFinite (← keepWhere keep sumX) x
  let finiteY ← select rightFinite (← keepWhere keep sumY) y
  let resultX ← choose leftFinite finiteX u
  let resultY ← choose leftFinite finiteY v
  slope.output "slope"
  square.output "square"
  slopeTimesRun.output "slope_times_run"
  slopeTimesStep.output "slope_times_step"
  run.output "run"
  step.output "step"
  resultX.output "sum_x"
  resultY.output "sum_y"

/-- The chip's program: the inputs, then the checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The complete addition chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def additionChip : Chip := build inputs checks

theorem additionChip_eq : additionChip = build inputs checks := by
  unfold additionChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs: the limbs of each value of `valueNames`. -/
def limbInputSegments : List Segment :=
  valueNames.flatMap (Chord.limbSegments additionChip.input)

/-- The chip's outputs: the limbs of the slope, its square and its two products, of `run` and
`step`, and of the sum's two coordinates. -/
def outputSegments : List Segment :=
  ["slope", "square", "slope_times_run", "slope_times_step", "run", "step", "sum_x",
    "sum_y"].flatMap (Chord.limbSegments additionChip.output)

/-- What soundness rests on, of what the declaration of the inputs alone builds. -/
theorem declaredSoundChecks :
    (⟨valueNames.flatMap (Chord.limbSegments declaredChip.input), outputSegments⟩ :
        Interface).InputsOf declaredChip ∧ declaredChip.Sound = true ∧
      declaredChip.committedWidths.all (· ≤ 64) = true := by decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨limbInputSegments, outputSegments⟩ : Interface).InputsOf
        additionChip ∧ additionChip.Sound = true ∧
      additionChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : additionChip.input = declaredChip.input := by
    rw [additionChip_eq]; exact build_input inputs checks
  have hsegments : limbInputSegments =
      valueNames.flatMap (Chord.limbSegments declaredChip.input) := by
    unfold limbInputSegments
    rw [hinput]
  rw [hsegments, additionChip_eq]
  exact build_sound declaredSoundChecks

/-- The complete addition chip, with its interface. -/
def addition : TypedChip where
  name := "pallas complete addition"
  chip := additionChip
  interface := ⟨limbInputSegments, outputSegments⟩
  sound := soundChecks

end Gadgets.CompleteAdd
