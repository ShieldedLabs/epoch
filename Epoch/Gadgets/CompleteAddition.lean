import Epoch.Gadgets.ChordAddition
import Epoch.Gadgets.CompleteAdd
import Epoch.Gadgets.Square

/-!
# Pallas point addition, complete

The sum of two points of the curve as a circuit program, for every pair: one call of the
complete addition chip, two squares, of the left point's `x` and of the slope, and the slope's
two field products. The chord addition is smaller and has no witness for equal points; this is
for where the two points may be equal.
-/

namespace Gadgets.CompleteAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Square

/-- The sum of `left` and `right`, which must be points of the curve, or at infinity, with
coordinates below the prime. -/
def completeAdd (left right : PointValue) : CircuitM PointValue :=
  composite "pallas point addition" do
    let leftSquare ← productInput left.x left.x
    assertSquare left.x leftSquare
    let limbs : Values CompleteAdd.limbInputSegments :=
      (left.x.low, left.x.top, left.y.low, left.y.top, right.x.low, right.x.top,
        right.y.low, right.y.top, leftSquare.low, leftSquare.top, ())
    let (slopeLow, slopeTop, squareLow, squareTop, firstLow, firstTop, secondLow, secondTop,
      runLow, runTop, stepLow, stepTop, xLow, xTop, yLow, yTop, ()) ←
      callTyped CompleteAdd.addition limbs
    assertSquare ⟨slopeLow, slopeTop⟩ ⟨squareLow, squareTop⟩
    assertProduct ⟨slopeLow, slopeTop⟩ ⟨runLow, runTop⟩ ⟨firstLow, firstTop⟩
    assertProduct ⟨slopeLow, slopeTop⟩ ⟨stepLow, stepTop⟩ ⟨secondLow, secondTop⟩
    return ⟨⟨xLow, xTop⟩, ⟨yLow, yTop⟩⟩

end Gadgets.CompleteAddition
