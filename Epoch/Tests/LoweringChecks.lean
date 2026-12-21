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

Tests run by Lean's interpreter (`#guard`).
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
  assertAndZero x x

/-- Whether the circuit `program` assembles, with public values `publics`, lowers. -/
def lowers {α : Type} (program : CircuitM α) (publics : α → List Term := fun _ => []) : Bool :=
  (assemble program publics).lower.isSome

/-- The circuit `program` assembles breaks exactly one rule: it has one error, and would lower
without it. -/
def breaksOne {α : Type} (program : CircuitM α) : Bool :=
  let c := assemble program fun _ => []
  c.errors.length == 1 && ({ c with errors := [] }).lower.isSome

/-- One call of `idChip` with `input`, any term, as a value. -/
def callId (input : Term) : CircuitM Unit := do
  let _ ← callTyped idTyped (#v[⟨⟨8, input.terms, input.constant⟩, rfl⟩], ())

/-- An 8-bit private input 0, living in one call of `idChip`, then a second call with
`input`. -/
def callIdAfterPrivate (input : Term) : CircuitM Unit := do
  let x ← privateInput 8
  let _ ← callTyped idTyped (#v[x], ())
  callId input

-- Keeps every rule.
#guard lowers (callId (Value.constant 8 3).term)
#guard lowers (callIdAfterPrivate ⟨8, [⟨.privateInput 0, 4, 0, 4⟩], 0⟩)
#guard lowers (do
    let x ← privateInput 8
    let (y, ()) ← callTyped idTyped (#v[x], ())
    return y)
  fun y => y.toList.map (·.term)
#guard lowers (do let _ ← callTyped constantTyped ())

-- Each value fits: its constant, its placements' rows, and their sources.
#guard breaksOne (callId ⟨8, [], 0x1FF⟩)
-- Private input 0's 8 bits placed at rows 4 to 11 of an 8-bit value.
#guard breaksOne (callIdAfterPrivate ⟨8, [⟨.privateInput 0, 0, 4, 8⟩], 0⟩)
-- Bits 4 to 11 of the 8-bit private input 0.
#guard breaksOne (callIdAfterPrivate ⟨8, [⟨.privateInput 0, 4, 0, 8⟩], 0⟩)

-- A value reads only what is made before it: here a private input that does not exist
-- (`logErrors`, and the placement's source does not fit either).
#guard !lowers (callIdAfterPrivate (Value.whole 8 (.privateInput 7)).term)

-- A value reads only calls made before it: here a call's input reads its own output, and then
-- a later call's. Each lowers but for the log's error alone.
#guard breaksOne (do let _ ← callTyped idTyped (#v[Value.whole 8 (.call 0 1)], ()))
#guard breaksOne (do
  let _ ← callTyped idTyped (#v[Value.whole 8 (.call 1 1)], ())
  let _ ← callTyped idTyped (#v[Value.constant 8 3], ()))

-- Every private input lives in a call input: here one lives nowhere (`Circuit.privatesHomed`).
#guard !lowers (do let _ ← privateInput 8)

/-! Past the log, writing the builder's state directly, lowering still checks what assembly
ensures. -/

/-- Whether the circuit `program` builds directly breaks exactly one rule. -/
def breaksOneDirectly (program : AssemblyM Unit) : Bool :=
  let c := (program.run {}).2.finish
  c.errors.length == 1 && ({ c with errors := [] }).lower.isSome

/-- A region of `chip`, added by writing the builder's state directly. -/
def rawRegion (chip : Chip) : AssemblyM Nat := modifyGet fun s =>
  (s.regions.size, { s with regions := s.regions.push ⟨"raw", chip, 0, #[]⟩ })

/-- The constant `value`, of `w` bits. -/
def constant (w value : Nat) : LinearExpression := ⟨w, [], value⟩

-- A call's inputs, in number and width.
#guard breaksOneDirectly (do
  let r ← rawRegion idChip
  let _ ← Internal.callRegion r [constant 8 3, constant 8 3])
#guard breaksOneDirectly (do
  let r ← rawRegion idChip
  let _ ← Internal.callRegion r [constant 16 0])

-- Every chip vector is at most 64 bits: a 128-bit private input, passed whole, lives in one.
#guard breaksOneDirectly (do
  let r ← rawRegion wideChip
  let x ← Internal.privateInput 128
  let _ ← Internal.callRegion r [x])

end Arithmetization.Tests
