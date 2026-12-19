import Epoch.Circuits.RecoveryJoinSplit
import Epoch.Check.HintWalk

/-!
# Check that hints satisfy the chips

`lake exe check-hints` runs small circuit programs, one gadget each, on given private inputs and
checks that an honest prover's witness satisfies them: every private input with a hint source is
what its hint computes, every call's vectors are what its chip computes from its inputs, its own
hints among them, and then every AND constraint of every call and every assertion of the log
must hold. A case names what fails: the call, its chip and how many constraints.

It reads a program's log and its chips, and neither assembles nor lowers a circuit, so a case
takes seconds. It checks the hints, which no proof does: to the rows a hinted vector is free.
That a satisfied circuit computes the right values is what the soundness proofs say.

`lake exe check-hints NAME` runs the cases whose names start with `NAME`; `all` adds the slow
ones.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition

namespace Check.Hints

/-! ## Cases -/

/-- A case: a program, the private inputs it is given, in order, and whether it must fail. -/
structure Case where
  name     : String
  program  : CircuitM Unit
  given    : List Nat
  rejected : Bool := false
  slow     : Bool := false

/-- A field value's four limbs, as given private inputs. -/
def limbs (n : Nat) : List Nat := [n % 2 ^ 64, n / 2 ^ 64 % 2 ^ 64, n / 2 ^ 128 % 2 ^ 64, n / 2 ^ 192]

/-- A point's eight limbs. -/
def pointLimbs (point : Nat × Nat) : List Nat := limbs point.1 ++ limbs point.2

/-- A point that is a private input. -/
def privatePoint : CircuitM PointValue := do
  return ⟨← privateFieldValue, ← privateFieldValue⟩

/-- `[k]` the curve's generator `(-1, 2)`. -/
def multiple (k : Nat) : Nat × Nat := pointCoordinates (multiplyPoint (prime - 1) 2 k)

def negate (point : Nat × Nat) : Nat × Nat := (point.1, (prime - point.2) % prime)

def infinity : Nat × Nat := (0, 0)

/-- Two numbers below the prime with every limb large. -/
def large : Nat := prime - 12345
def other : Nat := prime / 3 * 2 + 987654321

open Gadgets in
def cases : List Case :=
  let q := Pallas.scalarModulus
  let twoPoints (f : PointValue → PointValue → CircuitM PointValue) : CircuitM Unit := do
    let left ← privatePoint
    let right ← privatePoint
    let _ ← f left right
  let stepCase (point entry : Nat × Nat) (twice : Nat × Nat) : CircuitM Unit × List Nat :=
    (do
      let p ← privatePoint
      let e ← privatePoint
      let t ← privatePoint
      let _ ← TableAddition.stepAdd p e t,
     pointLimbs point ++ pointLimbs entry ++ pointLimbs twice)
  let doubleAdd (point entry : Nat × Nat) : CircuitM Unit × List Nat :=
    (do
      let p ← privatePoint
      let e ← privatePoint
      let tangent ← privateFieldValue
      let _ ← DoubleAddStep.doubleAndAddOnce p e tangent,
     pointLimbs point ++ pointLimbs entry ++ limbs (3 * (entry.1 * entry.1 % prime) % prime))
  let split (k : Nat) : Case :=
    { name := s!"split {k % 1000}"
      program := do
        let k ← privateFieldValue
        let _ ← ScalarSplit.splitScalar k
      given := limbs k }
  let state (a b c : Nat) : List Nat := limbs a ++ limbs b ++ limbs c
  let privateState : CircuitM Gadgets.Poseidon.StateValue := do
    return ⟨← privateFieldValue, ← privateFieldValue, ← privateFieldValue⟩
  [ { name := "product"
      program := do
        let a ← privateFieldValue
        let b ← privateFieldValue
        assertProduct a b (← productInput a b)
      given := limbs large ++ limbs other },
    { name := "product wrong"
      program := do
        let a ← privateFieldValue
        let b ← privateFieldValue
        assertProduct a b (← privateFieldValue)
      given := limbs large ++ limbs other ++ limbs 7
      rejected := true },
    { name := "square"
      program := do
        let a ← privateFieldValue
        Square.assertSquare a (← productInput a a)
      given := limbs large },
    { name := "scalar product"
      program := do
        let a ← privateFieldValue
        let b ← privateFieldValue
        assertProductModulo "pallas scalar product" q a b
          (← hintedFieldValue (.productRemainder q) [a, b])
      given := limbs (q - 5) ++ limbs (q / 7 * 5) },
    { name := "wide reduction, every bit set"
      program := do
        let words ← privateInputs 8 64
        let _ ← ExpandSeed.toScalar words
        let _ ← ExpandSeed.toBase words
      given := List.replicate 8 (2 ^ 64 - 1) },
    { name := "wide reduction, mixed"
      program := do
        let words ← privateInputs 8 64
        let _ ← ExpandSeed.toScalar words
        let _ ← ExpandSeed.toBase words
      given := [3, 2 ^ 63, 0, 12345678901234567890, 1, 0, 2 ^ 64 - 2, 77] },
    { name := "chord", program := twoPoints chordAdd
      given := pointLimbs (multiple 3) ++ pointLimbs (multiple 5) },
    { name := "chord, left at infinity", program := twoPoints chordAdd
      given := pointLimbs infinity ++ pointLimbs (multiple 5) },
    { name := "chord, right at infinity", program := twoPoints chordAdd
      given := pointLimbs (multiple 3) ++ pointLimbs infinity },
    { name := "chord, opposite points", program := twoPoints chordAdd
      given := pointLimbs (multiple 3) ++ pointLimbs (negate (multiple 3)) },
    { name := "chord, equal points", program := twoPoints chordAdd
      given := pointLimbs (multiple 3) ++ pointLimbs (multiple 3)
      rejected := true },
    { name := "table step", program := (stepCase (multiple 3) (multiple 5) (multiple 10)).1
      given := (stepCase (multiple 3) (multiple 5) (multiple 10)).2 },
    { name := "table step, equal points"
      program := (stepCase (multiple 5) (multiple 5) (multiple 10)).1
      given := (stepCase (multiple 5) (multiple 5) (multiple 10)).2 },
    { name := "complete addition", program := twoPoints CompleteAddition.completeAdd
      given := pointLimbs (multiple 3) ++ pointLimbs (multiple 5) },
    { name := "complete addition, equal points"
      program := twoPoints CompleteAddition.completeAdd
      given := pointLimbs (multiple 3) ++ pointLimbs (multiple 3) },
    { name := "complete addition, opposite points"
      program := twoPoints CompleteAddition.completeAdd
      given := pointLimbs (multiple 3) ++ pointLimbs (negate (multiple 3)) },
    { name := "complete addition, left at infinity"
      program := twoPoints CompleteAddition.completeAdd
      given := pointLimbs infinity ++ pointLimbs (multiple 5) },
    { name := "complete addition, right at infinity"
      program := twoPoints CompleteAddition.completeAdd
      given := pointLimbs (multiple 3) ++ pointLimbs infinity },
    { name := "complete addition, both at infinity"
      program := twoPoints CompleteAddition.completeAdd
      given := pointLimbs infinity ++ pointLimbs infinity },
    { name := "curve point and endomorphism"
      program := do
        let point ← privatePoint
        let _ ← CurvePoint.checkPoint point
        let _ ← ScalarMultiplication.endomorphism point
      given := pointLimbs (multiple 7) },
    { name := "double and add", program := (doubleAdd (multiple 3) (multiple 5)).1
      given := (doubleAdd (multiple 3) (multiple 5)).2 },
    { name := "double and add, equal points", program := (doubleAdd (multiple 5) (multiple 5)).1
      given := (doubleAdd (multiple 5) (multiple 5)).2 },
    { name := "double and add, entry at infinity", program := (doubleAdd (multiple 3) infinity).1
      given := (doubleAdd (multiple 3) infinity).2 },
    split 1, split (q - 1), split (q / 3 + 271828), split 0,
    { name := "poseidon partial round"
      program := do
        let s ← privateState
        let _ ← Gadgets.Poseidon.powerRound s (Gadgets.Poseidon.constantState
          (_root_.Poseidon.apply _root_.Poseidon.Plan.basis (_root_.Poseidon.roundConstant 4)))
      given := state large other 7 },
    { name := "poseidon full round"
      program := do
        let s ← privateState
        let _ ← Gadgets.Poseidon.fullRound s (Gadgets.Poseidon.constantState (_root_.Poseidon.roundConstant 0))
      given := state large other 7 },
    { name := "poseidon basis map"
      program := do
        let s ← privateState
        let _ ← Gadgets.Poseidon.linearMap "poseidon enter basis" _root_.Poseidon.Plan.basis s
      given := state large other 7 },
    { name := "poseidon basis map, small state"
      program := do
        let s ← privateState
        let _ ← Gadgets.Poseidon.linearMap "poseidon enter basis" _root_.Poseidon.Plan.basis s
      given := state 1 2 3 },
    { name := "poseidon basis map, zero state"
      program := do
        let s ← privateState
        let _ ← Gadgets.Poseidon.linearMap "poseidon enter basis" _root_.Poseidon.Plan.basis s
      given := state 0 0 0 },
    { name := "poseidon leave basis map"
      program := do
        let s ← privateState
        let _ ← Gadgets.Poseidon.linearMap "poseidon leave basis" _root_.Poseidon.Plan.unbasis s
      given := state large other 7 },
    { name := "poseidon hash"
      program := do
        let a ← privateFieldValue
        let b ← privateFieldValue
        let _ ← Gadgets.Poseidon.hash a b
      given := limbs large ++ limbs other
      slow := true },
    { name := "scalar multiplication"
      program := do
        let point ← privatePoint
        let k ← privateFieldValue
        let _ ← ScalarMultiplication.scalarMultiply point k
      given := pointLimbs (multiple 7) ++ limbs (q / 5 + 31415926)
      slow := true },
    { name := "scalar multiplication by one"
      program := do
        let point ← privatePoint
        let k ← privateFieldValue
        let _ ← ScalarMultiplication.scalarMultiply point k
      given := pointLimbs (multiple 7) ++ limbs 1
      slow := true } ]

/-- Runs a case. Returns whether it did what it must. -/
def run (c : Case) : IO Bool := do
  let start ← IO.monoMsNow
  let log := (c.program {}).2.2
  let s := log.foldl (step "") { given := c.given }
  let failures := if s.given.isEmpty then s.failures
    else s.failures.push s!"{s.given.length} given private inputs were not taken"
  let ok := if c.rejected then !failures.isEmpty else failures.isEmpty
  let verdict := if ok then "ok" else "FAILED"
  let expected := if c.rejected then " (must fail)" else ""
  IO.println s!"{verdict}  {c.name}{expected}: {s.calls.size} calls, {s.hinted} hinted inputs, \
    {failures.size} failures, {(← IO.monoMsNow) - start} ms"
  if !ok || (c.rejected && failures.size > 0 && !ok) then
    for f in failures.toList.take 5 do IO.println s!"      {f}"
  if !ok && c.rejected then IO.println "      it was accepted"
  if !ok then IO.println s!"      private inputs: {s.privates.toList.take 60}"
  return ok

end Check.Hints

def main (args : List String) : IO UInt32 := do
  let all := args == ["all"]
  let selected := Check.Hints.cases.filter fun c =>
    if all then true
    else match args with
      | [] => !c.slow
      | name :: _ => c.name.startsWith name
  let mut failed := 0
  for c in selected do
    unless ← Check.Hints.run c do failed := failed + 1
  IO.println s!"{selected.length} cases, {failed} failed"
  return if failed = 0 then 0 else 1
