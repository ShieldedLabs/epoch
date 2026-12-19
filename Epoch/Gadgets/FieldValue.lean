import Epoch.Gadgets.FieldProduct
import Epoch.Arithmetization.Log

/-!
# Pallas field values in a circuit program

A field value as a circuit program holds it, in the limbs the field chips take, and the field
product as a program asserts it: one call of the product chip, whose quotient and residues are
private inputs of the call's own.
-/

namespace Gadgets.FieldProduct

open Arithmetization

/-- A 255-bit value of a circuit program, in a chip's limbs: three of 64 bits, least significant
first, and one of 63. -/
structure FieldValue where
  low : Vector (Value 64) 3
  top : Vector (Value 63) 1

/-- A field value that is a private input. -/
def privateFieldValue : CircuitM FieldValue := do
  return ⟨← privateInputs 3 64, ← privateInputs 1 63⟩

/-- The field value holding the constant `n`, for `n` below `2^255`. -/
def FieldValue.constant (n : Nat) : FieldValue :=
  ⟨#v[Value.constant 64 n, Value.constant 64 (n / 2 ^ 64), Value.constant 64 (n / 2 ^ 128)],
    #v[Value.constant 63 (n / 2 ^ 192)]⟩

/-- A private input for every vector of `segments`, in order. -/
def privateValues : (segments : List Segment) → CircuitM (Values segments)
  | [] => pure ()
  | g :: gs => do
    let values ← privateInputs g.count g.width
    return (values, ← privateValues gs)

/-- `x`'s limbs as a hint's argument, least significant first. -/
def FieldValue.hintArgument (x : FieldValue) : List Term :=
  [x.low[0].term, x.low[1].term, x.low[2].term, x.top[0].term]

/-- A field value that is a private input a hint computes: what `op` computes from `args`,
numbers in limbs. -/
def hintedLimbs (op : HintOp) (args : List (List Term)) : CircuitM FieldValue := do
  return ⟨#v[← hintedInput 64 op args 0, ← hintedInput 64 op args 64,
    ← hintedInput 64 op args 128], #v[← hintedInput 63 op args 192]⟩

/-- A field value that is a private input a hint computes: what `op` computes from
`arguments`. -/
def hintedFieldValue (op : HintOp) (arguments : List FieldValue) : CircuitM FieldValue :=
  hintedLimbs op (arguments.map (·.hintArgument))

/-- A private input for every vector of `segments`, in order, each a number a hint computes: a
segment's vectors are the next of `sources`, and plain private inputs once the sources run
out. -/
def hintedValues : (segments : List Segment) → List (HintOp × List (List Term)) →
    CircuitM (Values segments)
  | [], _ => pure ()
  | g :: gs, [] => do
    let values ← privateInputs g.count g.width
    return (values, ← hintedValues gs [])
  | g :: gs, (op, args) :: sources => do
    let values ← Vector.ofFnM fun _ : Fin g.count => hintedInput g.width op args 0
    return (values, ← hintedValues gs sources)

/-- The sources of the residues of `values`, numbers in limbs, in the order of a field chip's
residue inputs: for each width, each value's fold and its two residues. -/
def residueSources (values : List (List Term)) : List (HintOp × List (List Term)) :=
  pairWidths.flatMap fun j => values.flatMap fun x =>
    [(.fold j, [x]), (.cyclic j, [x]), (.negacyclic j, [x])]

/-- The values for two lists of segments, as values for the two joined. -/
def joinValues : {first second : List Segment} → Values first → Values second →
    Values (first ++ second)
  | [], _, (), values => values
  | _ :: _, _, (value, rest), values => (value, joinValues rest values)

/-- Asserts that `r` is `a * b` modulo `p` and below `p`: one call of the product chip for `p`,
named `name`, with the quotient and every residue a private input that a hint computes. -/
def assertProductModulo (name : String) (p : Nat) (a b r : FieldValue) : CircuitM Unit := do
  let q ← hintedFieldValue (.productQuotient p) [a, b]
  let limbs : Values (limbInputSegments p) :=
    (a.low, a.top, b.low, b.top, q.low, q.top, r.low, r.top, ())
  let _ ← callTyped (product name p) (joinValues limbs
    (← hintedValues residueInputSegments (residueSources ([a, b, q, r].map (·.hintArgument)))))

/-- Asserts that `a * b = r` in the base field and `r` is below the prime: one call of the field
product chip. -/
def assertProduct (a b r : FieldValue) : CircuitM Unit :=
  assertProductModulo "pallas field product" prime a b r

/-- `a * b` in the base field, below the prime: a private input that a hint computes, for a
product call to check. -/
def productInput (a b : FieldValue) : CircuitM FieldValue :=
  hintedFieldValue (.productRemainder prime) [a, b]

end Gadgets.FieldProduct
