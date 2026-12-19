import Epoch.Gadgets.ChordAddition
import Epoch.Gadgets.Lookup
import Epoch.Gadgets.TableStep
import Epoch.Spec.Pallas

/-!
# Adding a table's entry to a point

One step of a hash or a scalar multiplication over public tables: the entry a ten-bit digit
names, read by the table chip, is added to a point by the chord. The step has no witness where
the point equals the entry, since the chord addition rejects equal points.
-/

namespace Gadgets.TableAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition

/-- A point as a table's entry: its `x`, then its `y` from bit 255. The point at infinity is 0. -/
def pointEntry : Pallas.Point → Nat
  | .identity => 0
  | .affine x y => x.val + 2 ^ 255 * y.val

/-- The tables of a hash over the generators `S`, one for each position of a digit: table `j`
has at `m` the generator `S m` doubled `j` times. So each table holds the doubles of the one
before, and only the generators are data. -/
def positionPoint (S : Nat → Pallas.Point) : Nat → Nat → Pallas.Point
  | 0, m => S m
  | j + 1, m => (positionPoint S j m).add (positionPoint S j m)

/-- The entry of the table `entry` that `digit` names, as a point: one call of the table's
chip, `name`. -/
def entryPoint (name : String) (entry : Nat → Nat) (digit : Value 10) : CircuitM PointValue := do
  let (xLow, xTop, yLow, yTop, ()) ← callTyped (Lookup.table name entry) (#v[digit], ())
  return ⟨⟨xLow, xTop⟩, ⟨yLow, yTop⟩⟩

/-- `point` plus the entry of the table `entry` that `digit` names. -/
def addEntry (name : String) (entry : Nat → Nat) (point : PointValue) (digit : Value 10) :
    CircuitM PointValue := do
  chordAdd point (← entryPoint name entry digit)

/-- `point` plus `entry`, with `twice` the entry's double: one call of the table step chip, which
holds all of the step but its two field products, and two calls of the field product chip,
which check the products the step chip gave out. `point` must be a point of the curve, not at infinity, and `entry` and `twice` a table's
entry and its double. -/
def stepAdd (point entry twice : PointValue) : CircuitM PointValue :=
  composite "pallas table step addition" do
    let limbs : Values TableStep.limbInputSegments :=
      (point.x.low, point.x.top, point.y.low, point.y.top, entry.x.low, entry.x.top,
        entry.y.low, entry.y.top, twice.x.low, twice.x.top, twice.y.low, twice.y.top, ())
    let (slopeLow, slopeTop, firstLow, firstTop, secondLow, secondTop, runLow, runTop, stepLow,
      stepTop, xLow, xTop, yLow, yTop, ()) ← callTyped TableStep.step limbs
    assertProduct ⟨slopeLow, slopeTop⟩ ⟨runLow, runTop⟩ ⟨firstLow, firstTop⟩
    assertProduct ⟨slopeLow, slopeTop⟩ ⟨stepLow, stepTop⟩ ⟨secondLow, secondTop⟩
    return ⟨⟨xLow, xTop⟩, ⟨yLow, yTop⟩⟩

/-- One step of a hash over tables: `point` plus the entry of the table `entry` that `digit`
names, with that entry's double read from the table `entryTwice` by the same digit. -/
def hashStep (name nameTwice : String) (entry entryTwice : Nat → Nat) (point : PointValue)
    (digit : Value 10) : CircuitM PointValue := do
  stepAdd point (← entryPoint name entry digit) (← entryPoint nameTwice entryTwice digit)

/-- A hash's steps over its digits, most significant position first: each digit adds its entry
of the table of its position, which is the number of digits after it. `tables j` is the name and
the entries of the table of position `j`. -/
def hashSteps (tables : Nat → String × (Nat → Nat)) (point : PointValue) :
    List (Value 10) → CircuitM PointValue
  | [] => pure point
  | digit :: digits => do
    let next ← hashStep (tables digits.length).1 (tables (digits.length + 1)).1
      (tables digits.length).2 (tables (digits.length + 1)).2 point digit
    hashSteps tables next digits

/-- A hash over its digits, by tables: the first digit's entry of the start table, `start`, which
holds the hash's first point with the first digit's generator already added, then a step for each
of the other digits (`hashSteps`). -/
def hashDigits (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (first : Value 10) (rest : List (Value 10)) : CircuitM PointValue := do
  hashSteps tables (← entryPoint start.1 start.2 first) rest

end Gadgets.TableAddition
