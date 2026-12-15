import Epoch.Gadgets.Blake3
import Epoch.Arithmetization.Lowering

/-!
# What lowering rejects

A circuit lowers only if it means what its program wrote: each test below breaks one rule and
checks that the circuit does not lower, beside a circuit that keeps every rule and lowers. The
rules are those the proofs assume of a call and its values (`Circuit.errors`):

- a call's region exists, and its inputs are its chip's in number and width;
- a typed call's interface is its chip's;
- every vector and public value is at most 64 bits;
- each value placed in a copy constraint fits: its constant below `2 ^ width`, and each placement
  inside its source, which exists, and inside the value;
- a hash is at most one chunk.

Tests run by compiled evaluation.
-/

namespace Arithmetization.Tests

open Arithmetization.Builder

/-- A chip whose output `y` is its 8-bit input `x`. -/
def idChip : Chip := build do
  let x ← input "x" 8
  let y ← and x x
  output "y" y

/-- `idChip`'s interface. -/
def idInterface : Interface := ⟨[⟨8, 1, #v[0]⟩], [⟨8, 1, #v[1]⟩]⟩

/-- A chip with no inputs, whose output is a constant. -/
def constantChip : Chip := build do
  let c ← constant 8 1
  output "c" c

/-- A chip with a 128-bit input it asserts is zero. -/
def wideChip : Chip := build do
  let x ← input "x" 128
  assertZero x

/-- Whether the circuit `program` builds lowers. -/
def lowers (program : CircuitM Unit) : Bool :=
  ((program.run {}).2.finish.lower).isSome

/-- One call of `idChip` with the inputs `inputs` builds. -/
def callId (inputs : CircuitM (List LinearExpression)) : CircuitM Unit := do
  let r ← addRegion "id" idChip
  let _ ← call r (← inputs)

def byte : LinearExpression := (Value.constant 8 3).expr

/-- An 8-bit private input 0, living in one call of `idChip`, then a second call with `inputs`. -/
def callIdAfterPrivate (inputs : List LinearExpression) : CircuitM Unit := do
  let r ← addRegion "id" idChip
  let x ← privateInput 8
  let _ ← call r [x.expr]
  let _ ← call r inputs

-- Keeps every rule.
#guard lowers (callId (pure [byte]))
#guard lowers (callIdAfterPrivate [⟨8, [⟨.privateInput 0, 4, 0, 4⟩], 0⟩])
#guard lowers (do
  let r ← addRegion "id" idChip
  let x ← privateInput 8
  let (y, ()) ← callTyped r idInterface (#v[x], ())
  let _ ← publicOutput y)
#guard lowers (do let r ← addRegion "constant" constantChip; let _ ← call r [])

-- A call's inputs are its chip's, in number and width.
#guard !lowers (callId (pure []))
#guard !lowers (callId (pure [byte, byte]))
#guard !lowers (do let r ← addRegion "constant" constantChip; let _ ← call r [byte])
-- A 4-bit private input as the 8-bit input: its upper bits would be unconstrained.
#guard !lowers (callId (do pure [(← privateInput 4).expr]))

-- A call's region exists.
#guard !lowers (do let _ ← call 5 [byte])

-- A typed call's interface is its chip's: here it says the 8-bit output has 16 bits.
#guard !lowers (do
  let r ← addRegion "id" idChip
  let x ← privateInput 8
  let (y, ()) ← callTyped r ⟨[⟨8, 1, #v[0]⟩], [⟨16, 1, #v[1]⟩]⟩ (#v[x], ())
  let _ ← publicOutput y)

-- Every vector and public value is at most 64 bits.
#guard !lowers (do
  let r ← addRegion "wide" wideChip
  let _ ← call r [(Value.constant 128 (2 ^ 64)).expr])
#guard !lowers (do let _ ← publicOutput #v[Value.constant 128 0])

-- Each value fits: its constant, its placements' rows, and their sources.
#guard !lowers (callId (pure [⟨8, [], 0x1FF⟩]))
-- Private input 0's 8 bits placed at rows 4 to 11 of an 8-bit value.
#guard !lowers (callIdAfterPrivate [⟨8, [⟨.privateInput 0, 0, 4, 8⟩], 0⟩])
-- Bits 4 to 11 of the 8-bit private input 0.
#guard !lowers (callIdAfterPrivate [⟨8, [⟨.privateInput 0, 4, 0, 8⟩], 0⟩])
-- A private input that does not exist.
#guard !lowers (callIdAfterPrivate [(Value.whole 8 (.privateInput 7)).expr])

-- A hash is at most one chunk.
#guard !(((do
    let r ← Gadgets.Blake3.new
    let _ ← Gadgets.Blake3.hash r (Vector.replicate 8 (Value.constant 32 0)) [] 1025 .none
    pure () : CircuitM Unit).run {}).2.finish.errors.isEmpty)

end Arithmetization.Tests
