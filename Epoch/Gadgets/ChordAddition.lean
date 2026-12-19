import Epoch.Gadgets.Chord
import Epoch.Gadgets.FieldValue

/-!
# Pallas point addition by the chord

The addition of two Pallas points as a circuit program: one call of the chord chip, which holds
all of the addition but its two field products, and two calls of the field product chip, which
check them: the two product calls read the slope and the products the chord chip gave out, with
its `run` and `step`.
-/

namespace Gadgets.ChordAddition

open Arithmetization Gadgets.FieldProduct Gadgets.Chord

/-- A Pallas point of a circuit program: its affine coordinates, both zero at infinity. -/
structure PointValue where
  x : FieldValue
  y : FieldValue

/-- The sum of `left` and `right`, which must be points of the curve, or at infinity, with
coordinates below the prime, and not equal: equal finite points have no witness. -/
def chordAdd (left right : PointValue) : CircuitM PointValue := composite "pallas chord addition" do
  let limbs : Values Chord.limbInputSegments :=
    (left.x.low, left.x.top, left.y.low, left.y.top, right.x.low, right.x.top,
      right.y.low, right.y.top, ())
  let (slopeLow, slopeTop, firstLow, firstTop, secondLow, secondTop, runLow, runTop, stepLow,
    stepTop, xLow, xTop, yLow, yTop, ()) ← callTyped chord limbs
  assertProduct ⟨slopeLow, slopeTop⟩ ⟨runLow, runTop⟩ ⟨firstLow, firstTop⟩
  assertProduct ⟨slopeLow, slopeTop⟩ ⟨stepLow, stepTop⟩ ⟨secondLow, secondTop⟩
  return ⟨⟨xLow, xTop⟩, ⟨yLow, yTop⟩⟩

end Gadgets.ChordAddition
