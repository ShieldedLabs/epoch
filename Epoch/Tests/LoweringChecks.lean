import Epoch.Gadgets.Blake3
import Epoch.Arithmetization.Lowering

/-!
# What lowering rejects

A program calls a chip only through a `TypedChip`, so a call's region exists and its inputs are
its chip's, in number and width, and a hash's length is at most a chunk, by their types. What a
program can still get wrong, lowering rejects: a circuit lowers only if each value placed in a copy
constraint fits, at most 64 bits, its constant below `2 ^ width`, and each placement inside its
source, which exists, and inside the value (`Circuit.errors`); and every private input lives in a
call input (`Circuit.privatesHomed`). Lowering also checks what the types
ensure, for a circuit built by writing the builder's state directly: a call's inputs, and every
chip vector at most 64 bits.

Each test breaks only its rule (`breaksOne`): its circuit has that one error, and would lower
without it, beside circuits that keep every rule and lower.

Tests run by compiled evaluation.
-/

namespace Arithmetization.Tests

open Arithmetization.Builder

/-- A chip whose output `y` is its 8-bit input `x`. -/
def idChip : Chip := build do
  let x ← input "x" 8
  let y ← and x x
  output "y" y

/-- `idChip`, with its interface. -/
def idTyped : TypedChip where
  name := "id"
  chip := idChip
  interface := ⟨[⟨8, 1, #v[0]⟩], [⟨8, 1, #v[1]⟩]⟩
  checks := by decide +kernel

/-- A chip with no inputs, whose output is a constant. -/
def constantTyped : TypedChip where
  name := "constant"
  chip := build do
    let c ← constant 8 1
    output "c" c
  interface := ⟨[], [⟨8, 1, #v[0]⟩]⟩
  checks := by decide +kernel

/-- A chip with a 128-bit input it asserts is zero. -/
def wideChip : Chip := build do
  let x ← input "x" 128
  assertZero x

/-- Whether the circuit `program` builds lowers. -/
def lowers (program : CircuitM Unit) : Bool :=
  ((program.run {}).2.finish.lower).isSome

/-- The circuit `program` builds breaks exactly one rule: it has one error, and would lower
without it. -/
def breaksOne (program : CircuitM Unit) : Bool :=
  let c := (program.run {}).2.finish
  c.errors.length == 1 && ({ c with errors := [] }).lower.isSome

/-- One call of `idChip` with `input`, any expression, as a value. -/
def callId (input : LinearExpression) : CircuitM Unit := do
  let _ ← callTyped idTyped (#v[⟨⟨8, input.terms, input.constant⟩, rfl⟩], ())

/-- An 8-bit private input 0, living in one call of `idChip`, then a second call with
`input`. -/
def callIdAfterPrivate (input : LinearExpression) : CircuitM Unit := do
  let x ← privateInput 8
  let _ ← callTyped idTyped (#v[x], ())
  callId input

/-- A region of `chip`, added by writing the builder's state directly, past the types. -/
def rawRegion (chip : Chip) : CircuitM Nat := modifyGet fun s =>
  (s.regions.size, { s with regions := s.regions.push ⟨"raw", chip, 0, #[]⟩ })

-- Keeps every rule.
#guard lowers (callId (Value.constant 8 3).expr)
#guard lowers (callIdAfterPrivate ⟨8, [⟨.privateInput 0, 4, 0, 4⟩], 0⟩)
#guard lowers (do
  let x ← privateInput 8
  let (y, ()) ← callTyped idTyped (#v[x], ())
  let _ ← publicOutput y)
#guard lowers (do let _ ← callTyped constantTyped ())

-- Each value fits: its constant, its placements' rows, and their sources.
#guard breaksOne (callId ⟨8, [], 0x1FF⟩)
-- Private input 0's 8 bits placed at rows 4 to 11 of an 8-bit value.
#guard breaksOne (callIdAfterPrivate ⟨8, [⟨.privateInput 0, 0, 4, 8⟩], 0⟩)
-- Bits 4 to 11 of the 8-bit private input 0.
#guard breaksOne (callIdAfterPrivate ⟨8, [⟨.privateInput 0, 4, 0, 8⟩], 0⟩)
-- A private input that does not exist.
#guard breaksOne (callIdAfterPrivate (Value.whole 8 (.privateInput 7)).expr)

-- Every private input lives in a call input: here one lives nowhere (`Circuit.privatesHomed`).
#guard !lowers (do let _ ← privateInput 8)

-- Past the types, lowering still checks a call's inputs, in number and width.
#guard breaksOne (do
  let r ← rawRegion idChip
  let _ ← Internal.callRegion r [(Value.constant 8 3).expr, (Value.constant 8 3).expr])
#guard breaksOne (do
  let r ← rawRegion idChip
  let _ ← Internal.callRegion r [(Value.constant 16 0).expr])

-- Past the types, every chip vector is at most 64 bits: a 128-bit private input, passed whole,
-- lives in one.
#guard breaksOne (do
  let r ← rawRegion wideChip
  let x ← privateInput 128
  let _ ← Internal.callRegion r [x.expr])

end Arithmetization.Tests
