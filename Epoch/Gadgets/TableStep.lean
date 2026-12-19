import Epoch.Gadgets.Chord

/-!
# The table step chip

The chip of one step of a hash over tables of points: a point plus a table's entry, with the
entry's double at hand for the one case the chord cannot take. Like the chord chip it holds all
of the addition but its two field products.

The step adds the entry `(u, v)` to the point `(x, y)`. Where their `x` differ, the sum is the
chord's. Where they are equal the points must be the same point, which the chip checks by the
parity of `y`, and the sum is the entry's double, `twice`, which the caller reads from the next
table by the same digit. The chip rejects a point at infinity, opposite points, and a point whose
`x` is that of the entry's double: the cases in which the hash's own sequence of additions is
not defined.

Every input is a field value below the prime, in limbs, which is the caller's to check, as the
two products are, which the chip gives out with the slope. The chip checks that the slope and
its square are below the prime.
-/

namespace Gadgets.TableStep

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord

/-- The field values the chip takes, in order, by the names of their limbs' inputs. -/
def valueNames : List String :=
  ["point_x", "point_y", "entry_x", "entry_y", "twice_x", "twice_y"]

/-- The chip's inputs: the values of `valueNames`, in limbs. -/
structure Inputs where
  x      : Limbs
  y      : Limbs
  u      : Limbs
  v      : Limbs
  twiceX : Limbs
  twiceY : Limbs

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let x ← limbs "point_x"
  let y ← limbs "point_y"
  let u ← limbs "entry_x"
  let v ← limbs "entry_y"
  let twiceX ← limbs "twice_x"
  let twiceY ← limbs "twice_y"
  return ⟨x, y, u, v, twiceX, twiceY⟩

/-- The chip's checks, of its inputs: what it rejects; the subtractions, with the slope, its
square and the two products, which hints compute, and the checks of the slope, the first product
and the square; and the choice of the sum. -/
def checks (inputs : Inputs) : BuilderM Unit := do
  let ⟨x, y, u, v, twiceX, twiceY⟩ := inputs
  let one ← constant 1 1
  -- The point is not at infinity, and its `x` is not that of the entry's double.
  assertAndZero (← xor (← isNonzero y) one) one
  assertAndZero (← xor (← isNonzero (← Limbs.zipWithM xor x twiceX)) one) one
  -- Points with the same `x` are equal or opposite, and opposite `y` differ in bit 0, the prime
  -- being odd: this rejects opposite points.
  let distinct ← isNonzero (← Limbs.zipWithM xor x u)
  let lowBits ← xor (← slice y.limb0 0 1) (← slice v.limb0 0 1)
  assertAndZero (← xor distinct one) lowBits
  -- The chord's line.
  let rise ← subtract prime v y
  let run ← subtract prime u x
  let slope ← quotientHint prime rise run
  let slopeTimesRun ← productHint prime slope run
  let quotient ← productQuotientHint prime slope slope
  let square ← productHint prime slope slope
  let residues ← squareResidueHints slope quotient square
  canonical prime slope
  assertLimbsEqualWhere distinct slopeTimesRun rise
  checkSquare slope quotient square residues
  let sumX ← subtract prime (← subtract prime square x) u
  let step ← subtract prime x sumX
  let slopeTimesStep ← productHint prime slope step
  let sumY ← subtract prime slopeTimesStep y
  -- The sum: the chord's, or the entry's double for equal points.
  let resultX ← choose distinct sumX twiceX
  let resultY ← choose distinct sumY twiceY
  slope.output "slope"
  slopeTimesRun.output "slope_times_run"
  slopeTimesStep.output "slope_times_step"
  run.output "run"
  step.output "step"
  resultX.output "sum_x"
  resultY.output "sum_y"

/-- The chip's program: the inputs, then the checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The table step chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def stepChip : Chip := build inputs checks

theorem stepChip_eq : stepChip = build inputs checks := by
  unfold stepChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs: the limbs of each value of `valueNames`. -/
def limbInputSegments : List Segment := valueNames.flatMap (limbSegments stepChip.input)

/-- The chip's outputs: the limbs of the slope and its two products, of `run` and `step`, and of
the sum's two coordinates. -/
def outputSegments : List Segment :=
  ["slope", "slope_times_run", "slope_times_step", "run", "step", "sum_x", "sum_y"].flatMap
    (limbSegments stepChip.output)

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨valueNames.flatMap (limbSegments declaredChip.input), outputSegments⟩ :
        Interface).InputsOf declaredChip ∧ declaredChip.Sound = true ∧
      declaredChip.committedWidths.all (· ≤ 64) = true := by decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨limbInputSegments, outputSegments⟩ : Interface).InputsOf stepChip ∧ stepChip.Sound = true ∧ stepChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : stepChip.input = declaredChip.input := by
    rw [stepChip_eq]; exact build_input inputs checks
  have hsegments : limbInputSegments = valueNames.flatMap (limbSegments declaredChip.input) := by
    rw [← hinput]; rfl
  rw [hsegments, stepChip_eq]
  exact build_sound declaredSoundChecks

/-- The table step chip, with its interface. -/
def step : TypedChip where
  name := "pallas table step"
  chip := stepChip
  interface := ⟨limbInputSegments, outputSegments⟩
  sound := soundChecks

end Gadgets.TableStep
