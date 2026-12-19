import Epoch.Gadgets.ChordAddition
import Epoch.Check.Circuit
import Epoch.Check.FieldHints
import Epoch.Check.HintWalk
import Epoch.Arithmetization.Encoding

/-!
# Check the chord addition

`lake exe check-chord` checks the Pallas point addition by the chord, run as a circuit whose two
points are private inputs and whose sum is public. For two points with different `x` and an
honest prover's hints, the witness satisfies the lowered system and the public sum is the
curve's, and a sum one bit off is rejected. It also checks that an invocation of the chord chip,
like one of the field product chip, takes 512 words and 512 gates of 64 rows. The chips'
completeness is not proved yet, so this is what says today that the addition accepts what it
should.

`lake exe check-chord all` also checks the other cases: a point at infinity and opposite points
give the curve's sum, and two equal points are rejected. The program takes minutes, most of them
before the first case, and each further case about half a minute more, so only the first runs by
default.

The sums it expects come from the curve's addition law computed here on integers, with the
points reached by a different route than the circuit's addition takes.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization

namespace Check.Chord

open Gadgets.FieldProduct Gadgets.ChordAddition Check.FieldHints

/-! ## The curve, on integers -/

/-- `a - b` in the field. -/
def subtract (a b : Nat) : Nat := (a + prime - b % prime) % prime

/-- `1 / a` in the field, as `a ^ (prime - 2)`. -/
def inverse (a : Nat) : Nat := Id.run do
  let mut result := 1
  let mut power := a % prime
  for i in [:255] do
    if (prime - 2).testBit i then result := result * power % prime
    power := power * power % prime
  return result

/-- A point of Pallas, `y^2 = x^3 + 5`, in affine coordinates; `(0, 0)` is the point at infinity. -/
abbrev Point := Nat × Nat

def infinity : Point := (0, 0)

/-- The curve's generator, `(-1, 2)`. -/
def generator : Point := (prime - 1, 2)

def negate (point : Point) : Point := (point.1, subtract 0 point.2)

/-- The point the line of slope `slope` through `left` meets the curve in, beside `left` and
`right`, reflected. -/
def third (slope : Nat) (left right : Point) : Point :=
  let x := subtract (subtract (slope * slope) left.1) right.1
  (x, subtract (slope * subtract left.1 x) left.2)

/-- The sum of two points, by the curve's addition law. -/
def add (left right : Point) : Point :=
  if left == infinity then right
  else if right == infinity then left
  else if left.1 != right.1 then
    third (subtract right.2 left.2 * inverse (subtract right.1 left.1) % prime) left right
  else if left.2 != right.2 then infinity
  else third (3 * left.1 * left.1 * inverse (2 * left.2) % prime) left right

/-! ## The circuit and its hints -/

/-- The circuit: the two points private inputs, then the addition. -/
def circuit : CircuitM PointValue := do
  let left : PointValue := ⟨← privateFieldValue, ← privateFieldValue⟩
  let right : PointValue := ⟨← privateFieldValue, ← privateFieldValue⟩
  chordAdd left right

/-- The sum's limbs, made public: those of `x`, then those of `y`. -/
def sumLimbs (sum : PointValue) : List Term :=
  [sum.x, sum.y].flatMap fun value => value.low.toList.map (·.term) ++ value.top.toList.map (·.term)

/-- The circuit's private inputs for `left + right`: the two points, and what an honest prover's
hints compute for the rest. -/
def privateInputs (left right : Point) : Array Nat :=
  Check.Hints.privates circuit ([left.1, left.2, right.1, right.2].flatMap limbsOf)

/-! ## The checks -/

/-- The checks; with `all`, those of every case, and else of the chord alone. -/
def check (all : Bool) : Out Unit := do
  let some C := (assemble circuit sumLimbs).lower | throw "the circuit does not lower"
  let sizes := C.regions.toList.map fun region => (region.chip.wordLog, region.chip.gateLog)
  unless sizes == [(9, 9), (9, 9)] do
    fail s!"the chord and product chips' invocations take 2^(words, gates) {sizes}, not 2^9 of each"
  -- The public sum an honest witness gives, and whether the witness satisfies the system with a
  -- claimed public sum.
  let run := fun (left right : Point) =>
    let values := privateInputs left right
    let a := assembledAssignment circuit sumLimbs (fun id => (values.getD id 0).testBit)
      fun _ _ => false
    let words := assembledWords circuit sumLimbs C a
    let W : R1CS.Witness C.wordLog := fun i => words[i.val]!
    (assembledPublicWords C a, fun (claimed : Array R1CS.Word) =>
      C.toSystem.check (publicInput C claimed) W)
  let expected := fun (sum : Point) =>
    ((limbsOf sum.1 ++ limbsOf sum.2).map (BitVec.ofNat 64)).toArray
  let two := add generator generator
  let three := add two generator
  let five := add (add two two) generator
  let (publics, satisfied) := run two three
  unless satisfied publics do fail "the sum of two points with different x is rejected"
  unless publics == expected five do
    fail "the sum of two points with different x is not the curve's"
  if satisfied (publics.modify 0 (· ^^^ 1)) then fail "a sum one bit off is accepted"
  if all then
    for (name, left, right, sum) in [("a point at infinity", infinity, three, three),
        ("opposite points", two, negate two, infinity)] do
      let (publics, satisfied) := run left right
      unless satisfied publics do fail s!"the sum of {name} is rejected"
      unless publics == expected sum do fail s!"the sum of {name} is not the curve's"
    let (publics, satisfied) := run two two
    if satisfied publics then fail "the sum of two equal points is accepted"

end Check.Chord

def main (args : List String) : IO UInt32 :=
  match args with
  | [] => Check.report (Check.Chord.check false)
  | ["all"] => Check.report (Check.Chord.check true)
  | _ => do IO.eprintln "usage: check-chord [all]"; return 2
