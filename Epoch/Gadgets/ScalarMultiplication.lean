import Epoch.Gadgets.CompleteAddition
import Epoch.Gadgets.CurvePoint
import Epoch.Gadgets.DoubleAddStep
import Epoch.Gadgets.MaskedPair
import Epoch.Gadgets.ScalarSplit
import Epoch.Gadgets.SignedDigit

/-!
# Multiplying a point by a scalar

`Q = [k]P` for a point `P` of the curve and a 255-bit `k`, with `Q` a witness that is checked.
The scalar is split into four small sub-scalars `w₁` to `w₄` with
`w₁ + λ w₂ = k (w₃ + λ w₄)` modulo the group's order (`splitScalar`), and the check is
`w₁ P + w₂ φ(P) + w₃ N + w₄ φ(N) = O` for `N = -Q` and `φ` the curve's endomorphism, which
multiplies by `λ`.

Each `wᵢ + eᵢ` is 65 signed digits, `1` or `-1`, one for each bit of `Eᵢ`. A digit of the four
together is an entry of a table of eight sums of `P`, `φ(P)`, `N` and `φ(N)`, or its negation
(the signed digit chip); 64 steps double the sum so far and add a digit (the double-and-add
chip); and the sum is compared with `e₁ P + e₂ φ(P) + e₃ N + e₄ φ(N)`.

The table's eight entries and the last comparison's sum are made by the complete addition: for
some scalars, `1` among them, two of the points added there are the same point, which the chord
addition has no witness for. The six sums before them stay chords.

The design is ShieldedLabs/epoch-joinsplit's `jsVariable`.
-/

namespace Gadgets.ScalarMultiplication

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.CompleteAddition
  Gadgets.CurvePoint Gadgets.DoubleAddStep Gadgets.MaskedPair Gadgets.ScalarSplit

/-- The image of `point` under the curve's endomorphism: `(ζ x, y)`. -/
def endomorphism (point : PointValue) : CircuitM PointValue := do
  let x ← productInput (FieldValue.constant Pallas.zeta) point.x
  assertProduct (FieldValue.constant Pallas.zeta) point.x x
  return ⟨x, point.y⟩

/-- A table's entry: a point, and the square of its `x`. -/
structure TableEntry where
  point  : PointValue
  square : FieldValue

/-- The table's entry `left + right`, by the complete addition: for some scalars the two are the
same point, which the chord has no witness for. -/
def tableEntry (left right : PointValue) : CircuitM TableEntry := do
  let point ← completeAdd left right
  let square ← productInput point.x point.x
  assertProduct point.x point.x square
  return ⟨point, square⟩

/-- The table of a multiplication: entry `4 b₂ + 2 b₃ + b₄` is `eᵢ` for that number `i`. -/
structure Table where
  e0 : TableEntry
  e1 : TableEntry
  e2 : TableEntry
  e3 : TableEntry
  e4 : TableEntry
  e5 : TableEntry
  e6 : TableEntry
  e7 : TableEntry

/-- A digit and its tangent's numerator, from the four signs' bits and the table: one call of
the signed digit chip. -/
def signedDigit (s₁ s₂ s₃ s₄ : Value 1) (table : Table) : CircuitM (PointValue × FieldValue) := do
  let inputs : Values SignedDigit.inputSegments :=
    (#v[s₁], #v[s₂], #v[s₃], #v[s₄],
      table.e0.point.x.low, table.e0.point.x.top, table.e0.point.y.low, table.e0.point.y.top,
      table.e0.square.low, table.e0.square.top,
      table.e1.point.x.low, table.e1.point.x.top, table.e1.point.y.low, table.e1.point.y.top,
      table.e1.square.low, table.e1.square.top,
      table.e2.point.x.low, table.e2.point.x.top, table.e2.point.y.low, table.e2.point.y.top,
      table.e2.square.low, table.e2.square.top,
      table.e3.point.x.low, table.e3.point.x.top, table.e3.point.y.low, table.e3.point.y.top,
      table.e3.square.low, table.e3.square.top,
      table.e4.point.x.low, table.e4.point.x.top, table.e4.point.y.low, table.e4.point.y.top,
      table.e4.square.low, table.e4.square.top,
      table.e5.point.x.low, table.e5.point.x.top, table.e5.point.y.low, table.e5.point.y.top,
      table.e5.square.low, table.e5.square.top,
      table.e6.point.x.low, table.e6.point.x.top, table.e6.point.y.low, table.e6.point.y.top,
      table.e6.square.low, table.e6.square.top,
      table.e7.point.x.low, table.e7.point.x.top, table.e7.point.y.low, table.e7.point.y.top,
      table.e7.square.low, table.e7.square.top, ())
  let (xLow, xTop, yLow, yTop, tLow, tTop, ()) ← callTyped SignedDigit.digit inputs
  return (⟨⟨xLow, xTop⟩, ⟨yLow, yTop⟩⟩, ⟨tLow, tTop⟩)

/-- Bit `j` of the `E` of sub-scalar `i`, for `j` up to 64: the sign of its digit of weight
`2^j`. -/
def signBit (sub : SubScalars) (i : Fin 4) (j : Nat) : Value 1 :=
  if j < 64 then sub.digits[i].slice j 1 else sub.ends[i].slice 0 1

/-- The bit `e` of sub-scalar `i`. -/
def lowBit (sub : SubScalars) (i : Fin 4) : Value 1 := sub.ends[i].slice 1 1

/-- The digit of weight `2^j`, with its tangent's numerator. -/
def digitAt (sub : SubScalars) (table : Table) (j : Nat) : CircuitM (PointValue × FieldValue) :=
  signedDigit (signBit sub 0 j) (signBit sub 1 j) (signBit sub 2 j) (signBit sub 3 j) table

/-- The steps of the sum, for the digits of the weights `2^j` for `j` in `weights`, in order:
each doubles the sum so far and adds a digit. -/
def steps (sub : SubScalars) (table : Table) (sum : PointValue) : List Nat → CircuitM PointValue
  | [] => pure sum
  | j :: weights => do
    let (digit, tangent) ← digitAt sub table j
    steps sub table (← doubleAndAddOnce sum digit tangent) weights

/-- Asserts that two field values are equal, limb by limb. -/
def assertFieldEqual (a b : FieldValue) : CircuitM Unit := do
  assertValueZero (a.low[0].xor b.low[0])
  assertValueZero (a.low[1].xor b.low[1])
  assertValueZero (a.low[2].xor b.low[2])
  assertValueZero (a.top[0].xor b.top[0])

/-- `[k] point`, for `point` a point of the curve that is not the point at infinity: a private
input that a hint computes, and the multiplication checks. -/
def scalarMultiply (point : PointValue) (k : FieldValue) : CircuitM PointValue :=
  composite "pallas scalar multiplication" do
    let result : PointValue := ⟨← hintedFieldValue .multiplyPointX [point.x, point.y, k],
      ← hintedFieldValue .multiplyPointY [point.x, point.y, k]⟩
    let checkedPoint ← checkPoint point
    let checkedResult ← checkPoint result
    let negatedPoint : PointValue := ⟨point.x, checkedPoint.negatedY⟩
    let negated : PointValue := ⟨result.x, checkedResult.negatedY⟩
    let image ← endomorphism point
    let imageOfNegatedPoint : PointValue := ⟨image.x, negatedPoint.y⟩
    let imageOfResult ← endomorphism result
    let imageOfNegated : PointValue := ⟨imageOfResult.x, negated.y⟩
    -- `P` plus or minus its image.
    let plus ← chordAdd point image
    let minus ← chordAdd point imageOfNegatedPoint
    -- `Q` or `N`, plus the image of `Q` or of `N`.
    let right0 ← chordAdd result imageOfResult
    let right1 ← chordAdd result imageOfNegated
    let right2 ← chordAdd negated imageOfResult
    let right3 ← chordAdd negated imageOfNegated
    let table : Table := ⟨← tableEntry minus right0, ← tableEntry minus right1,
      ← tableEntry minus right2, ← tableEntry minus right3, ← tableEntry plus right0,
      ← tableEntry plus right1, ← tableEntry plus right2, ← tableEntry plus right3⟩
    let sub ← splitScalar k
    let (first, _) ← digitAt sub table 64
    let sum ← steps sub table first (List.range 64).reverse
    let left ← maskedPair (lowBit sub 0) (lowBit sub 1) point image plus
    let right ← maskedPair (lowBit sub 2) (lowBit sub 3) negated imageOfNegated right3
    -- The two can be the same point, so the addition is the complete one.
    let correction ← completeAdd left right
    assertFieldEqual sum.x correction.x
    assertFieldEqual sum.y correction.y
    return result

end Gadgets.ScalarMultiplication
