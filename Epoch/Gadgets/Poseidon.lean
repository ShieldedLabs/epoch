import Epoch.Gadgets.FullRound
import Epoch.Gadgets.PoseidonPlan
import Epoch.Gadgets.Square

/-!
# Poseidon, in a circuit program

Orchard's Poseidon permutation and hash, from the full round chip and the power round chip. The
56 partial rounds run in the basis of `Poseidon.Plan`, where they share one matrix: the state
enters the basis after the first four full rounds and leaves it before the last four, each by
one call of the full round chip's matrix alone.
-/

namespace Gadgets.Poseidon

open Arithmetization Gadgets.FieldProduct _root_.Poseidon _root_.Poseidon.Plan

/-- A state of the permutation: three field values. -/
structure StateValue where
  e0 : FieldValue
  e1 : FieldValue
  e2 : FieldValue

/-- The state holding three constants. -/
def constantState (s : State) : StateValue :=
  ⟨FieldValue.constant s[0].val, FieldValue.constant s[1].val, FieldValue.constant s[2].val⟩

/-- A matrix given by its entries, as the full round chip takes it. -/
def matrixOf (m : Nat → Nat → Pallas.Base) : FullRound.Matrix :=
  ⟨((m 0 0).val, (m 0 1).val, (m 0 2).val), ((m 1 0).val, (m 1 1).val, (m 1 2).val),
    ((m 2 0).val, (m 2 1).val, (m 2 2).val)⟩

/-- The partial rounds' matrix as the power round chip takes it: the row that starts with one,
and each other row as a combination of that row's result with the second and third elements. -/
def mixRows : PowerRound.Rows :=
  ⟨((mix 1 1).val, (mix 1 2).val),
    ((mix 0 0).val, (mix 0 1 - mix 0 0 * mix 1 1).val, (mix 0 2 - mix 0 0 * mix 1 2).val),
    ((mix 2 0).val, (mix 2 1 - mix 2 0 * mix 1 1).val, (mix 2 2 - mix 2 0 * mix 1 2).val)⟩

/-- The square of `a + b` in the base field, below the prime: a private input that a hint
computes, as `a a + a b + b a + b b` modulo the prime. -/
def sumSquareInput (a b : FieldValue) : CircuitM FieldValue :=
  hintedFieldValue (.sumProductsRemainder prime) [a, a, a, b, b, a, b, b]

/-- A row on a first value and two sums, `c₀ u + c₁ (w₁ + k₁) + c₂ (w₂ + k₂)` in the base field,
below the prime: a private input that a hint computes. -/
def sumsRowInput (c : Nat × Nat × Nat) (u w1 k1 w2 k2 : FieldValue) : CircuitM FieldValue :=
  hintedFieldValue (.sumProductsRemainder prime)
    [FieldValue.constant c.1, u, FieldValue.constant c.2.1, w1, FieldValue.constant c.2.1, k1,
      FieldValue.constant c.2.2, w2, FieldValue.constant c.2.2, k2]

/-- One call of the power round chip: the state after a partial round in the basis, for the
round's constants in the basis. The chip's inputs beside the state and the constants are private
inputs that hints compute from them: the square of `x = state₀ + constants₀`, its square with the
quotient, and each row's result, the first row's being `x * x^4 + c₁ v₁ + c₂ v₂` with each sum
multiplied out. -/
def powerRound (state constants : StateValue) : CircuitM StateValue := do
  let square ← sumSquareInput state.e0 constants.e0
  let fourth ← productInput square square
  let fourthQ ← hintedFieldValue (.productQuotient prime) [square, square]
  let unit ← hintedFieldValue (.sumProductsRemainder prime)
    [state.e0, fourth, constants.e0, fourth,
      FieldValue.constant mixRows.unit.1, state.e1, FieldValue.constant mixRows.unit.1,
      constants.e1, FieldValue.constant mixRows.unit.2, state.e2,
      FieldValue.constant mixRows.unit.2, constants.e2]
  let left ← sumsRowInput mixRows.left unit state.e1 constants.e1 state.e2 constants.e2
  let right ← sumsRowInput mixRows.right unit state.e1 constants.e1 state.e2 constants.e2
  let limbs : Values (PowerRound.valueNames.flatMap
      (Chord.limbSegments (PowerRound.roundChip mixRows).input)) :=
    (state.e0.low, state.e0.top, state.e1.low, state.e1.top, state.e2.low, state.e2.top,
      constants.e0.low, constants.e0.top, constants.e1.low, constants.e1.top, constants.e2.low,
      constants.e2.top, square.low, square.top, fourth.low, fourth.top, fourthQ.low, fourthQ.top,
      unit.low, unit.top, left.low, left.top, right.low, right.top, ())
  let _ ← callTyped (PowerRound.round "poseidon partial round" mixRows) limbs
  return ⟨left, unit, right⟩

/-- The top bits of three rows' quotients, bit `i` row `i`'s, as a private input that a hint
computes: the remainder modulo `topsModulus` of the sum of the products of `factors`, in pairs,
each a field value or a constant below `2^64`. -/
def topsInput (factors : List (Nat ⊕ FieldValue)) : CircuitM (Value 3) :=
  hintedInput 3 (.sumProductsRemainder topsModulus) (factors.map fun
    | .inl n => [(Value.constant 64 n).term]
    | .inr x => x.hintArgument) 0

/-- The quotient and the result of a matrix's row `c` on `powers`, `c₀ s₀ + c₁ s₁ + c₂ s₂` divided
by the prime, the quotient less its top bit: private inputs that hints compute. -/
def rowInputs (c : Nat × Nat × Nat) (powers : StateValue) :
    CircuitM (FieldValue × FieldValue) := do
  let products := [FieldValue.constant c.1, powers.e0, FieldValue.constant c.2.1, powers.e1,
    FieldValue.constant c.2.2, powers.e2]
  return (← hintedFieldValue (.sumProductsQuotient prime) products,
    ← hintedFieldValue (.sumProductsRemainder prime) products)

/-- One call of the full round chip for `matrix`, named `name`: the sums of `state` and
`constants`, which it gives out, and the matrix's rows on `powers`. Each row's quotient and
result and the quotients' top bits are private inputs that hints compute from `powers`. -/
def matrixCall (name : String) (matrix : FullRound.Matrix) (state constants powers : StateValue) :
    CircuitM (StateValue × StateValue) := do
  let (q0, r0) ← rowInputs matrix.row0 powers
  let (q1, r1) ← rowInputs matrix.row1 powers
  let (q2, r2) ← rowInputs matrix.row2 powers
  let terms := fun (c : Nat × Nat × Nat) => [(c.1, powers.e0), (c.2.1, powers.e1),
    (c.2.2, powers.e2)]
  let tops ← topsInput (topsTerms 0 (terms matrix.row0) q0 r0 ++
    topsTerms 1 (terms matrix.row1) q1 r1 ++ topsTerms 2 (terms matrix.row2) q2 r2)
  let limbs : Values (FullRound.valueNames.flatMap
      (Chord.limbSegments (FullRound.roundChip matrix).input)) :=
    (state.e0.low, state.e0.top, state.e1.low, state.e1.top, state.e2.low, state.e2.top,
      constants.e0.low, constants.e0.top, constants.e1.low, constants.e1.top, constants.e2.low,
      constants.e2.top, powers.e0.low, powers.e0.top, powers.e1.low, powers.e1.top,
      powers.e2.low, powers.e2.top, q0.low, q0.top, r0.low, r0.top, q1.low, q1.top, r1.low,
      r1.top, q2.low, q2.top, r2.low, r2.top, ())
  let (x0Low, x0Top, x1Low, x1Top, x2Low, x2Top, ()) ←
    callTyped (FullRound.round name matrix) (joinValues limbs (#v[tops], ()))
  return (⟨⟨x0Low, x0Top⟩, ⟨x1Low, x1Top⟩, ⟨x2Low, x2Top⟩⟩, ⟨r0, r1, r2⟩)

/-- The square, the fourth power and the fifth power of `state + constant` in the base field,
each below the prime: private inputs that hints compute, made before the call that gives the
sum out. -/
def fifthPowerInputs (state constant : FieldValue) :
    CircuitM (FieldValue × FieldValue × FieldValue) := do
  let square ← sumSquareInput state constant
  let fourth ← productInput square square
  let power ← hintedFieldValue (.sumProductsRemainder prime) [fourth, state, fourth, constant]
  return (square, fourth, power)

/-- Asserts that `power` is the fifth power of `x`, with `square` its square and `fourth` its
fourth power: two squares and a product. -/
def assertFifthPower (x square fourth power : FieldValue) : CircuitM Unit := do
  Square.assertSquare x square
  Square.assertSquare square fourth
  assertProduct fourth x power

/-- A full round: the constants added, the fifth power of each element, the matrix. -/
def fullRound (state constants : StateValue) : CircuitM StateValue := do
  let (square0, fourth0, power0) ← fifthPowerInputs state.e0 constants.e0
  let (square1, fourth1, power1) ← fifthPowerInputs state.e1 constants.e1
  let (square2, fourth2, power2) ← fifthPowerInputs state.e2 constants.e2
  let (sums, result) ← matrixCall "poseidon full round" (matrixOf entry) state constants
    ⟨power0, power1, power2⟩
  assertFifthPower sums.e0 square0 fourth0 power0
  assertFifthPower sums.e1 square1 fourth1 power1
  assertFifthPower sums.e2 square2 fourth2 power2
  return result

/-- A matrix applied to a state: the full round chip's matrix alone. -/
def linearMap (name : String) (m : Nat → Nat → Pallas.Base) (state : StateValue) :
    CircuitM StateValue := do
  let zero : StateValue := constantState #v[Pallas.field 0, Pallas.field 0, Pallas.field 0]
  let (_, result) ← matrixCall name (matrixOf m) zero zero state
  return result

/-- `n` full rounds from round `r`. -/
def fullRounds : Nat → Nat → StateValue → CircuitM StateValue
  | 0, _, state => pure state
  | n + 1, r, state => do
    fullRounds n (r + 1) (← fullRound state (constantState (roundConstant r)))

/-- `n` partial rounds in the basis, from round `r`. -/
def powerRounds : Nat → Nat → StateValue → CircuitM StateValue
  | 0, _, state => pure state
  | n + 1, r, state => do
    powerRounds n (r + 1)
      (← powerRound state (constantState (apply basis (roundConstant r))))

/-- The permutation: four full rounds, into the basis, 56 partial rounds, out of the basis, four
full rounds. -/
def permutation (state : StateValue) : CircuitM StateValue :=
  composite "poseidon permutation" do
    let state ← fullRounds 4 0 state
    let state ← linearMap "poseidon enter basis" basis state
    let state ← powerRounds 56 4 state
    let state ← linearMap "poseidon leave basis" unbasis state
    fullRounds 4 60 state

/-- The hash of two field values. -/
def hash (a b : FieldValue) : CircuitM FieldValue := do
  return (← permutation ⟨a, b, FieldValue.constant (2 ^ 65)⟩).e0

end Gadgets.Poseidon
