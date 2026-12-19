import Epoch.Gadgets.FieldValue
import Epoch.Check.Circuit
import Epoch.Check.FieldHints
import Epoch.Arithmetization.Encoding

/-!
# Check the field product chip

`lake exe check-field-product` checks the Pallas field product chip, run as a circuit of one
call whose inputs are private: with the quotient, remainder and residues of a true product, the
witness satisfies the lowered system, and with the remainder one more it does not. It checks a
few products, among them the largest and zero, and that an invocation of the chip takes 512 words
and 512 gates of 64 rows, which the Recovery JoinSplit's size rests on. The chip's completeness
is not proved yet, so this is what says today that the chip accepts what it should.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization

namespace Check.FieldProduct

open Gadgets.FieldProduct Check.FieldHints

/-- The circuit: one call of the chip, every input private. -/
def circuit : CircuitM Unit := do
  let _ ← callTyped fieldProduct (← privateValues fieldProduct.interface.inputs)

/-- The chip's inputs for `a * b`, in order, with `r` the remainder plus `bump`: the limbs of
`a`, `b`, `q` and `r`, then each width's fold and residues of the four. -/
def inputs (a b bump : Nat) : Array Nat :=
  let q := a * b / prime
  let r := a * b % prime + bump
  (limbsOf a ++ limbsOf b ++ limbsOf q ++ limbsOf r ++ residuesOf [a, b, q, r]).toArray

def lcg (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A few pairs of field elements: the largest, zero, and one pair spread over the field. Each takes seconds: the witness of one call is computed twice. -/
def products : List (Nat × Nat) := Id.run do
  let mut seed := 12345
  let mut out := [(prime - 1, prime - 1), (0, 0)]
  for _ in [:1] do
    let mut a := 0
    let mut b := 0
    for _ in [:4] do
      seed := lcg seed
      a := a * 2 ^ 64 + seed
      seed := lcg seed
      b := b * 2 ^ 64 + seed
    out := out ++ [(a % prime, b % prime)]
  return out

def check : Out Unit := do
  let publics : Unit → List Term := fun _ => []
  let some C := (assemble circuit publics).lower | throw "the circuit does not lower"
  let sizes := C.regions.toList.map fun region => (region.chip.wordLog, region.chip.gateLog)
  unless sizes == [(9, 9)] do
    fail s!"the chip's invocations take 2^(words, gates) {sizes}, not one chip's 2^9 of each"
  let satisfied := fun (values : Array Nat) =>
    let a := assembledAssignment circuit publics (fun id => (values.getD id 0).testBit)
      fun _ _ => false
    let words := assembledWords circuit publics C a
    let W : R1CS.Witness C.wordLog := fun i => words[i.val]!
    C.toSystem.check (publicInput C #[]) W
  for (a, b) in products do
    unless satisfied (inputs a b 0) do fail s!"the product of {a} and {b} is rejected"
    if satisfied (inputs a b 1) then fail s!"a wrong remainder for {a} times {b} is accepted"

end Check.FieldProduct

def main : IO UInt32 := Check.report Check.FieldProduct.check
