import Epoch.Arithmetization.ChipTemplate
import Epoch.Gadgets.ChordAddition
import Epoch.Gadgets.FieldSquare
import Epoch.Gadgets.FieldHint

/-!
# Doubling a point and adding a table's entry, as one chip body

One step of a scalar multiplication: from a point `A` and a table's entry `T`, the point
`2A + T`, as `(A + T) + A`, without the `y` of `A + T`. The body holds the step's rows and its
three field products, each one line, `multiply`, in the order the step computes them.

With `R = A + T` by a chord of slope `first`, the chord from `R` to `A` has slope `second` with
`(first + second) * (x_A - x_R) = 2 * y_A`, since both lines pass through `A`: so the body takes
`total = first + second` and never needs `y_R`.

The cases: `A` at infinity gives `T`; `A = -T` gives `A`; `A = T` uses the tangent at `T`, whose
numerator `3 * x_T^2` the caller supplies as `tangent`; `A + T = -A` gives the point at infinity;
and `T` at infinity gives the double of `A`, by the same squares and products.

Every argument is a field value below the prime, which is the caller's to check.
-/

namespace Gadgets.DoubleAddStep

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord
  Gadgets.ChordAddition

/-- A field value of the log as limbs of the frame. -/
def materializeField (x : FieldValue) : ChipM Limbs := do
  return ⟨← materialize x.low[0], ← materialize x.low[1], ← materialize x.low[2],
    ← materialize x.top[0]⟩

/-- Limbs of the frame as a field value of the log. -/
def exportField (x : Limbs) : ChipM FieldValue := do
  return ⟨#v[← exportVector x.limb0, ← exportVector x.limb1, ← exportVector x.limb2],
    #v[← exportVector x.limb3]⟩

/-- `a * b` in the base field, below the prime: limbs of the frame that a hint computes, which one
call of the field product chip makes the product. -/
def multiply (a b : Limbs) : ChipM Limbs := do
  let product ← productHint prime a b
  assertProduct (← exportField a) (← exportField b) (← exportField product)
  return product

/-- `a * a` in the base field, below the prime, by rows of the frame: hinted limbs for the
quotient, the square and their residues, and the square's checks. -/
def squareHere (a : Limbs) : BuilderM Limbs := do
  let quotient ← productQuotientHint prime a a
  let square ← productHint prime a a
  let residues ← squareResidueHints a quotient square
  checkSquare a quotient square residues
  return square

/-- Twice `point` plus `entry`, as `(point + entry) + point`. Both must be points of the curve or
at infinity, with coordinates below the prime, and `tangent` must be three times the square of
the entry's `x`. -/
def stepBody (point entry : PointValue) (tangent : FieldValue) : ChipM PointValue := do
    let x ← materializeField point.x
    let y ← materializeField point.y
    let u ← materializeField entry.x
    let v ← materializeField entry.y
    let tangent ← materializeField tangent
    let one ← constant 1 1
    -- The flags. A finite point has a nonzero `y`.
    let finite ← isNonzero y
    let entryFinite ← isNonzero v
    let sameX ← xor (← isNonzero (← Limbs.zipWithM xor x u)) one
    let differY ← isNonzero (← Limbs.zipWithM xor y v)
    let opposite ← and entryFinite (← and sameX differY)
    let active ← and finite (← xor opposite one)
    -- The first line: the chord to the entry, or the tangent where the point is the entry.
    let rise ← subtract prime v y
    let twiceY ← addField prime y y
    let numerator ← select sameX tangent rise
    let run ← choose sameX twiceY (← subtract prime u x)
    let first ← quotientHint prime numerator run
    canonical prime first
    let firstProduct ← multiply first run
    assertLimbsEqualWhere (← and entryFinite active) firstProduct numerator
    -- Its square, or the square of `x` where the entry is at infinity.
    let firstSquare ← squareHere (← select entryFinite first x)
    let middleX ← select entryFinite (← subtract prime (← subtract prime firstSquare x) u) x
    let back ← and entryFinite (← xor (← isNonzero (← Limbs.zipWithM xor middleX x)) one)
    let secondActive ← and active (← xor back one)
    -- The second line, by the sum of the two slopes; or the tangent at the point where the entry
    -- is at infinity.
    let gap ← subtract prime x middleX
    let triple ← addField prime firstSquare (← addField prime firstSquare firstSquare)
    let numeratorTotal ← select entryFinite twiceY triple
    let runTotal ← choose entryFinite gap twiceY
    let total ← quotientHint prime numeratorTotal runTotal
    canonical prime total
    let totalProduct ← multiply total runTotal
    assertLimbsEqualWhere secondActive totalProduct numeratorTotal
    let second ← subtract prime total (← keepWhere entryFinite first)
    let secondSquare ← squareHere second
    let sumX ← subtract prime (← subtract prime secondSquare middleX) x
    let step ← subtract prime x sumX
    let sumY ← subtract prime (← multiply second step) y
    -- The result.
    let forward ← xor back one
    let chosenX ← select opposite x (← keepWhere forward sumX)
    let chosenY ← select opposite y (← keepWhere forward sumY)
    let resultX ← choose finite chosenX u
    let resultY ← choose finite chosenY v
    return ⟨← exportField resultX, ← exportField resultY⟩

/-! ## The step as a template -/

instance : TemplateArgument FieldValue where
  relocate σ x := ⟨x.low.map σ.value, x.top.map σ.value⟩
  count := 4
  placeholder n :=
    ⟨#v[Value.whole 64 (.privateInput n), Value.whole 64 (.privateInput (n + 1)),
        Value.whole 64 (.privateInput (n + 2))], #v[Value.whole 63 (.privateInput (n + 3))]⟩
  terms x := [x.low[0].term, x.low[1].term, x.low[2].term, x.top[0].term]

instance : TemplateArgument PointValue where
  relocate σ p := ⟨Relocatable.relocate σ p.x, Relocatable.relocate σ p.y⟩
  count := 8
  placeholder n := ⟨TemplateArgument.placeholder n, TemplateArgument.placeholder (n + 4)⟩
  terms p := TemplateArgument.terms p.x ++ TemplateArgument.terms p.y

/-- The step's template: its body, run once. It is irreducible, so that elaboration never
evaluates it. -/
@[irreducible] def stepTemplate : ChipTemplate (PointValue × PointValue × FieldValue) PointValue :=
  chipTemplate "pallas double and add step" fun arguments =>
    stepBody arguments.1 arguments.2.1 arguments.2.2

theorem stepTemplate_eq : stepTemplate =
    chipTemplate "pallas double and add step" fun arguments =>
      stepBody arguments.1 arguments.2.1 arguments.2.2 := by
  unfold stepTemplate; rfl

/-- The step, as a call of its template. -/
def doubleAndAddOnce (point entry : PointValue) (tangent : FieldValue) : CircuitM PointValue :=
  stepTemplate.call (point, entry, tangent)

end Gadgets.DoubleAddStep
