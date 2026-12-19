import Epoch.Gadgets.FieldLimbs
import Epoch.Gadgets.FieldValue
import Epoch.Gadgets.Chord
import Epoch.Gadgets.ChordAddition

/-!
# The curve point chip

A point given as a witness is checked to be a point of the curve `y^2 = x^3 + 5`, with
coordinates below the prime; the point at infinity, held as `(0, 0)`, is not one. The chip holds
the check but its three field products, `x^2`, `x^3` and `y^2`, and gives out `-y`, the `y` of
the point's negation.
-/

namespace Gadgets.CurvePoint

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.ChordAddition

/-- The values the chip takes, in order, by the names of their limbs' inputs. -/
def valueNames : List String := ["x", "y", "cube", "y_square"]

/-- The chip's inputs: the point, `x^3` and `y^2`. -/
structure Inputs where
  x       : Limbs
  y       : Limbs
  cube    : Limbs
  ySquare : Limbs

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  return ⟨← limbs "x", ← limbs "y", ← limbs "cube", ← limbs "y_square"⟩

/-- The chip's checks, of its inputs: the coordinates are below the prime, and
`y^2 = x^3 + 5`. It gives out `-y`. -/
def checks (inputs : Inputs) : BuilderM Unit := do
  let ⟨x, y, cube, ySquare⟩ := inputs
  canonical prime x
  canonical prime y
  let right ← addField prime cube (← constantLimbs 5)
  assertLimbsEqualWhere (← constant 1 1) right ySquare
  let negated ← subtract prime (← constantLimbs 0) y
  negated.output "negated_y"

/-- The chip's program: the inputs, then the checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The curve point chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def pointChip : Chip := build inputs checks

theorem pointChip_eq : pointChip = build inputs checks := by
  unfold pointChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs: the limbs of each value of `valueNames`. -/
def inputSegments : List Segment := valueNames.flatMap (Chord.limbSegments pointChip.input)

/-- The chip's output: the limbs of `-y`. -/
def outputSegments : List Segment := Chord.limbSegments pointChip.output "negated_y"

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨valueNames.flatMap (Chord.limbSegments declaredChip.input), outputSegments⟩ :
        Interface).InputsOf declaredChip ∧ declaredChip.Sound = true ∧
      declaredChip.committedWidths.all (· ≤ 64) = true := by decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨inputSegments, outputSegments⟩ : Interface).InputsOf pointChip ∧
      pointChip.Sound = true ∧ pointChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : pointChip.input = declaredChip.input := by
    rw [pointChip_eq]; exact build_input inputs checks
  have hsegments : inputSegments =
      valueNames.flatMap (Chord.limbSegments declaredChip.input) := by
    unfold inputSegments
    rw [hinput]
  rw [hsegments, pointChip_eq]
  exact build_sound declaredSoundChecks

/-- The curve point chip, with its interface. -/
def point : TypedChip where
  name := "pallas curve point"
  chip := pointChip
  interface := ⟨inputSegments, outputSegments⟩
  sound := soundChecks

/-- A point checked to be on the curve: with the square of its `x` and the `y` of its
negation. -/
structure CheckedPoint where
  square   : FieldValue
  negatedY : FieldValue

/-- Asserts that `point` is a point of the curve, not at infinity, with coordinates below the
prime: one call of the curve point chip and three field products. -/
def checkPoint (point : PointValue) : CircuitM CheckedPoint :=
  composite "pallas curve point check" do
    let square ← productInput point.x point.x
    let cube ← productInput square point.x
    let ySquare ← productInput point.y point.y
    let inputs : Values inputSegments :=
      (point.x.low, point.x.top, point.y.low, point.y.top, cube.low, cube.top, ySquare.low,
        ySquare.top, ())
    let (negatedLow, negatedTop, ()) ← callTyped CurvePoint.point inputs
    assertProduct point.x point.x square
    assertProduct square point.x cube
    assertProduct point.y point.y ySquare
    return ⟨square, ⟨negatedLow, negatedTop⟩⟩

end Gadgets.CurvePoint
