import Epoch.Gadgets.DoubleAddStep

/-!
# Small checks on field values and points

What a circuit program needs between its larger chips and cannot do by wiring, each a chip of a
few rows: that a value is below the prime, that it is not zero, the choice between two values
by a bit, the sum of two values, and that a witness point is a point of the curve or the point
at infinity. Each is a chip body run once (`chipTemplate`).
-/

namespace Gadgets.FieldChecks

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.ChordAddition
open Gadgets.DoubleAddStep (materializeField exportField multiply)

/-- The body of the check that a value is below the prime. -/
def canonicalBody (x : FieldValue) : ChipM Unit := do
  canonical prime (← materializeField x)

@[irreducible] def canonicalTemplate : ChipTemplate FieldValue Unit :=
  chipTemplate "pallas canonical value" canonicalBody

theorem canonicalTemplate_eq :
    canonicalTemplate = chipTemplate "pallas canonical value" canonicalBody := by
  unfold canonicalTemplate; rfl

/-- Asserts that `x` is below the prime. -/
def assertCanonical (x : FieldValue) : CircuitM Unit := canonicalTemplate.call x

/-- The body of the check that a value is not zero. -/
def nonzeroBody (x : FieldValue) : ChipM Unit := do
  let flag ← isNonzero (← materializeField x)
  let one ← constant 1 1
  assertEqualWhere one flag one

@[irreducible] def nonzeroTemplate : ChipTemplate FieldValue Unit :=
  chipTemplate "pallas nonzero value" nonzeroBody

theorem nonzeroTemplate_eq :
    nonzeroTemplate = chipTemplate "pallas nonzero value" nonzeroBody := by
  unfold nonzeroTemplate; rfl

/-- Asserts that `x` is not zero. -/
def assertNonzero (x : FieldValue) : CircuitM Unit := nonzeroTemplate.call x

/-- The body of the choice between two values. -/
def selectBody (arguments : Value 1 × FieldValue × FieldValue) : ChipM FieldValue := do
  let choice ← materialize arguments.1
  let whenSet ← materializeField arguments.2.1
  let whenClear ← materializeField arguments.2.2
  exportField (← select choice whenSet whenClear)

@[irreducible] def selectTemplate : ChipTemplate (Value 1 × FieldValue × FieldValue) FieldValue :=
  chipTemplate "pallas value choice" selectBody

theorem selectTemplate_eq :
    selectTemplate = chipTemplate "pallas value choice" selectBody := by
  unfold selectTemplate; rfl

/-- `whenSet` if `choice` is 1, and `whenClear` if it is 0. -/
def selectField (choice : Value 1) (whenSet whenClear : FieldValue) : CircuitM FieldValue :=
  selectTemplate.call (choice, whenSet, whenClear)

/-- The body of the sum of two values. -/
def sumBody (arguments : FieldValue × FieldValue) : ChipM FieldValue := do
  let x ← materializeField arguments.1
  let y ← materializeField arguments.2
  exportField (← addField prime x y)

@[irreducible] def sumTemplate : ChipTemplate (FieldValue × FieldValue) FieldValue :=
  chipTemplate "pallas field sum" sumBody

theorem sumTemplate_eq : sumTemplate = chipTemplate "pallas field sum" sumBody := by
  unfold sumTemplate; rfl

/-- `x + y` in the base field, for `x` and `y` below the prime. -/
def addFields (x y : FieldValue) : CircuitM FieldValue := sumTemplate.call (x, y)

/-- The body of the check of a point that may be the point at infinity: its coordinates are
below the prime; where its `y` is not zero, `y^2 = x^3 + 5`; and where it is, its `x` is zero
too. -/
def pointBody (point : PointValue) : ChipM Unit := do
  let x ← materializeField point.x
  let y ← materializeField point.y
  canonical prime x
  canonical prime y
  let cube ← multiply (← multiply x x) x
  let ySquare ← multiply y y
  let right ← addField prime cube (← constantLimbs 5)
  let finite ← isNonzero y
  assertLimbsEqualWhere finite right ySquare
  assertLimbsEqualWhere (← xor finite (← constant 1 1)) x (← constantLimbs 0)

@[irreducible] def pointTemplate : ChipTemplate PointValue Unit :=
  chipTemplate "pallas point or infinity" pointBody

theorem pointTemplate_eq : pointTemplate = chipTemplate "pallas point or infinity" pointBody := by
  unfold pointTemplate; rfl

/-- Asserts that `point` is a point of the curve, with coordinates below the prime, or the
point at infinity, held as `(0, 0)`. -/
def checkPointOrInfinity (point : PointValue) : CircuitM Unit := pointTemplate.call point

end Gadgets.FieldChecks
