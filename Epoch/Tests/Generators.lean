import Epoch.Check.Witness
import Epoch.Proofs.R1CS

/-!
# The three witness generators compute one witness

The witness the completeness theorems name is `Circuit.generate`, a function of a place in the
witness. The check programs run `Entry.fillAll`, which it reads, and the exporter's generator
(`Check.Witness.agreedWords`), and compare those two on circuits of any size. Computing every word
of the first is too slow for a large circuit, so all three are compared here, word by word, on
a small one that has a call, values stored from it, a sum, an AND and an assertion.

It is a test, run by compiled evaluation, not a proof.
-/

namespace Check.Witness.Tests

open Arithmetization R1CS

/-- A chip that returns the AND of its inputs, and the first with the second's bits flipped
in it. -/
def mix : Template (Value 32 × Value 32) (Value 32 × Value 32) :=
  Template.of "mix" fun (x, y) => do
    let z ← and x y
    return (z, x.xor y)

/-- Two calls of `mix` on private inputs, the second on the first's results; the sum of what
the second returns, whose low half the public word is asserted to have. -/
def small : Circuit := Circuit.of 1 fun publics => do
  let x ← privateInput 32
  let y ← privateInput 32
  let (a, b) ← call mix (x, y)
  let a ← own a
  let b ← own b
  let (c, d) ← call mix (a, b)
  let c ← own c
  let d ← own d
  let sum ← wrappingAdd c d
  assertEqual (publics[0].slice 0 32) sum

/-- The witness for private inputs `x` and `y` and public word `z`, if the three generators
agree on it, and whether it satisfies the system. -/
def run (x y z : Nat) : Except String Bool := do
  let some C := small.compile | throw "the circuit does not compile"
  let pub : PublicInput C.publicWords := fun _ => BitVec.ofNat 64 z
  let words ← agreedWords small C pub [fun i => x.testBit i, fun i => y.testBit i] [x, y]
    (whole := true)
  let W : R1CS.Witness C.wordLog := fun i => BitVec.ofNat 64 (words.getD i.val 0).toNat
  return C.toSystem.check pub W

/-- The public word of `small` on `x` and `y`. -/
def expected (x y : Nat) : Nat :=
  let (a, b) := (x &&& y, x ^^^ y)
  ((a &&& b) + (a ^^^ b)) % 2 ^ 32

/-- Whether the run on `x`, `y` and `z` is `ok`. -/
def is (ok : Bool) (x y z : Nat) : Bool :=
  match run x y z with
  | .ok got => got == ok
  | .error _ => false

#guard is true 0xDEADBEEF 0x12345678 (expected 0xDEADBEEF 0x12345678)
#guard is true 0xFFFFFFFF 1 (expected 0xFFFFFFFF 1)
#guard is false 0xDEADBEEF 0x12345678 (expected 0xDEADBEEF 0x12345678 ^^^ 1)

end Check.Witness.Tests
