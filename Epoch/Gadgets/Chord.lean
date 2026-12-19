import Epoch.Gadgets.FieldHint
import Epoch.Gadgets.FieldLimbs

/-!
# The chord chip

The chip of a Pallas point addition by the chord through the two points: everything of the
addition but its two field products. `Proofs/Gadgets/Chord.lean` proves it sound.

For points `(x, y)` and `(u, v)` with different `x`, the sum `(sumX, sumY)` has

    slope * (u - x) = v - y
    sumX = slope^2 - x - u
    sumY = slope * (x - sumX) - y

over the field. The chip takes the two points. The slope, the two products `slope * (u - x)`
and `slope * (x - sumX)`, and the square of the slope with its quotient and residues are vectors
of its own that hints compute and nothing yet constrains. It holds every constraint of the
addition that is not a product: the subtractions, the square (`checkSquare`), that the first
product is `v - y`, and the choice of the result. It gives out the slope and the two products,
the two values the slope is multiplied by, `run = u - x` and `step = x - sumX`, and the sum. The
addition holds once the product chip has checked the two products against the same slope, `run`
and `step` (`Gadgets.ChordAddition.chordAdd`).

The point at infinity is `(0, 0)`, and no other point has `y = 0`. The chip handles every pair of
points but two equal ones, which it rejects: a point at infinity gives the other point, and two
points with the same `x` and different `y` give the point at infinity.

Every input is a field value below the prime, in limbs, which is the caller's to check, as the
two products are. The chip checks that the slope and its square are below the prime.
-/

namespace Gadgets.Chord

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-- The field values the chip takes, in order, by the names of their limbs' inputs. -/
def valueNames : List String := ["left_x", "left_y", "right_x", "right_y"]

/-- The chip's inputs: the values of `valueNames`, in limbs. -/
structure Inputs where
  x : Limbs
  y : Limbs
  u : Limbs
  v : Limbs

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let x ← limbs "left_x"
  let y ← limbs "left_y"
  let u ← limbs "right_x"
  let v ← limbs "right_y"
  return ⟨x, y, u, v⟩

/-- The chip's checks, of its inputs: the flags; the subtractions, with the slope, its square and
the two products, which hints compute, and the checks of the slope, the first product and the
square; and the choice of the sum. -/
def checks (inputs : Inputs) : BuilderM Unit := do
  let ⟨x, y, u, v⟩ := inputs
  -- The flags. A finite point has a nonzero `y`.
  let one ← constant 1 1
  let leftFinite ← isNonzero y
  let rightFinite ← isNonzero v
  let bothFinite ← and leftFinite rightFinite
  let distinct ← isNonzero (← Limbs.zipWithM xor x u)
  let chord ← and bothFinite distinct
  let vertical ← xor bothFinite chord
  -- Finite points with the same `x` are equal or opposite, and opposite `y` differ in bit 0,
  -- the prime being odd: this rejects equal points.
  let lowBits ← xor (← slice y.limb0 0 1) (← slice v.limb0 0 1)
  assertAndZero vertical (← xor lowBits one)
  -- The chord's line.
  let rise ← subtract prime v y
  let run ← subtract prime u x
  let slope ← quotientHint prime rise run
  let slopeTimesRun ← productHint prime slope run
  let quotient ← productQuotientHint prime slope slope
  let square ← productHint prime slope slope
  let residues ← squareResidueHints slope quotient square
  canonical prime slope
  assertLimbsEqualWhere chord slopeTimesRun rise
  checkSquare slope quotient square residues
  let sumX ← subtract prime (← subtract prime square x) u
  let step ← subtract prime x sumX
  let slopeTimesStep ← productHint prime slope step
  let sumY ← subtract prime slopeTimesStep y
  -- The sum: the chord's, or the other point where one is at infinity, or the point at infinity
  -- for opposite points.
  let finitePointX ← select leftFinite x u
  let finitePointY ← select leftFinite y v
  let resultX ← keepWhere (← xor vertical one) (← select chord sumX finitePointX)
  let resultY ← keepWhere (← xor vertical one) (← select chord sumY finitePointY)
  slope.output "slope"
  slopeTimesRun.output "slope_times_run"
  slopeTimesStep.output "slope_times_step"
  run.output "run"
  step.output "step"
  resultX.output "sum_x"
  resultY.output "sum_y"

/-- The chip's program: the inputs, then the checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The chord chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def chordChip : Chip := build inputs checks

theorem chordChip_eq : chordChip = build inputs checks := by
  unfold chordChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The segments of a value's four limbs, `name0` to `name3`, with `id` finding each. -/
def limbSegments (id : String → Nat) (name : String) : List Segment :=
  [⟨64, 3, #v[id (name ++ "0"), id (name ++ "1"), id (name ++ "2")]⟩, ⟨63, 1, #v[id (name ++ "3")]⟩]

/-- The chip's inputs: the limbs of each value of `valueNames`. -/
def limbInputSegments : List Segment := valueNames.flatMap (limbSegments chordChip.input)

/-- The chip's outputs: the limbs of the slope and its two products, of `run` and `step`, and of
the sum's two coordinates. -/
def outputSegments : List Segment :=
  ["slope", "slope_times_run", "slope_times_step", "run", "step", "sum_x", "sum_y"].flatMap
    (limbSegments chordChip.output)

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨valueNames.flatMap (limbSegments declaredChip.input), outputSegments⟩ :
        Interface).InputsOf declaredChip ∧ declaredChip.Sound = true ∧
      declaredChip.committedWidths.all (· ≤ 64) = true := by decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨limbInputSegments, outputSegments⟩ : Interface).InputsOf chordChip ∧ chordChip.Sound = true ∧ chordChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : chordChip.input = declaredChip.input := by
    rw [chordChip_eq]; exact build_input inputs checks
  have hsegments : limbInputSegments = valueNames.flatMap (limbSegments declaredChip.input) := by
    rw [← hinput]; rfl
  rw [hsegments, chordChip_eq]
  exact build_sound declaredSoundChecks

/-- The chord chip, with its interface. -/
def chord : TypedChip where
  name := "pallas chord"
  chip := chordChip
  interface := ⟨limbInputSegments, outputSegments⟩
  sound := soundChecks

end Gadgets.Chord
