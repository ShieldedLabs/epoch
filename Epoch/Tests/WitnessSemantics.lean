import Epoch.Arithmetization.Witness

/-!
# Witness generation against the semantics the proofs use

Witness generation evaluates on machine words; the proofs read the same operations as
functions on bits (`Op.eval`, `LinearExpression.eval`). These tests compare the two, bit by bit
below each width, on edge cases the Merkle path's own check does not reach: rotations and
shifts by 0, by the width, by 64 and past it, widths 1 to 64, constants wider than their width,
and placements at offsets that run past 64. They are tests run by compiled evaluation, not
proofs; a disagreement could only make an honest witness fail to satisfy a system.
-/

namespace Arithmetization.Witness.Tests

/-- The bits of a word. -/
def bitsOf (x : UInt64) : Bits := fun i => i < 64 && (x >>> i.toUInt64) &&& 1 == 1

/-- Word `x` and bits `b` agree below `w`. -/
def agree (w : Nat) (x : UInt64) (b : Bits) : Bool :=
  (List.range w).all fun i => bitsOf x i == b i

def words : List UInt64 :=
  [0, 1, 0xFFFFFFFFFFFFFFFF, 0x8000000000000001, 0x0123456789ABCDEF, 0xDEADBEEFCAFEBABE]

/-- Operations at width `w`, reading expressions 0 and 1, both of width `w` (1 for broadcast). -/
def ops : List (Nat × Op) := Id.run do
  let mut out := []
  for w in [1, 7, 32, 63, 64] do
    for n in [0, 1, 7, 31, 32, 63, 64, 65] do
      out := (w, .rotateRight 0 n) :: (w, .shiftLeft 0 n) :: out
    out := (w, .broadcast 0) :: (w, .xor 0 1) :: out
    for c in [0, 1, 2 ^ w - 1, 2 ^ 64 - 1, 2 ^ 70 + 5] do
      out := (w, .constant c) :: out
  return out

/-- Each operation gives the bits `Op.eval` gives below its width, and none above it. -/
def opsAgree : Bool := ops.all fun (w, op) => words.all fun x => words.all fun y =>
  let wx := if op matches .broadcast _ then 1 else w
  let values := #[x &&& mask wx, y &&& mask wx]
  let got := evalOp w values op
  let prior : Nat → Bits := fun j => bitsOf (values[j]?.getD 0)
  agree w got (op.eval (fun _ _ => false) prior w) && (w == 64 || got >>> w.toUInt64 == 0)

/-- Each placement and constant gives the bits `LinearExpression.eval` gives below the width. -/
def placementsAgree : Bool := words.all fun x =>
  [0, 1, 13, 32, 63].all fun sourceLow => [0, 1, 13, 32, 63].all fun destinationLow =>
  [1, 5, 32, 64].all fun length => [8, 32, 64].all fun w => [0, 3, 2 ^ 64 - 1].all fun c =>
    let e : LinearExpression :=
      ⟨w, [⟨.privateInput 0, sourceLow, destinationLow, length⟩, ⟨.privateInput 1, 0, 0, 64⟩], c⟩
    let other : UInt64 := 0x0F0F0F0F0F0F0F0F
    let origin : Origin → Except String UInt64
      | .privateInput 0 => pure x
      | _ => pure other
    let val : Origin → Bits
      | .privateInput 0 => bitsOf x
      | _ => bitsOf other
    match linear origin e with
    | .ok got => agree w got (e.eval val)
    | .error _ => false

#guard opsAgree
#guard placementsAgree

end Arithmetization.Witness.Tests
