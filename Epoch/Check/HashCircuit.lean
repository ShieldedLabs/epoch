import Epoch.Gadgets.TableAddition
import Epoch.Check.FieldHints

/-!
# A hash over tables, as a test circuit, with its hints

The circuit the export programs write: `hashes` hashes in the shape of
ShieldedLabs/epoch-joinsplit's Sinsemilla hash of the ivk domain, each a start table's entry its
first digit names, then 50 hash steps (`TableAddition.stepAdd` of the entries of two tables by
one digit, as `TableAddition.hashStep` reads them). The tables' entries are pseudo-random
coordinates below the prime, not
curve points: the chips check field relations, not the curve, so every step has a witness, and the
tables' bits are as dense as a curve point's. Every hash reads the same digits.

Its private inputs are the digits and each step's hints (the slope, the square's quotient and
remainder, the two products, their quotients and every residue), computed here on integers.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization

namespace Check.HashCircuit

open Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.TableAddition Check.FieldHints

/-! ## The circuit -/

/-- A step of a 64-bit linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A pseudo-random field element from `seed`. -/
def coordinate (seed : Nat) : Nat := Id.run do
  let mut s := seed
  let mut acc := 0
  for _ in [:4] do
    s := lcg s
    acc := acc * 2 ^ 64 + s
  return acc % prime

/-- The digits of a hash: a start digit, then one per step, as ShieldedLabs/epoch-joinsplit's
Sinsemilla hash of the ivk domain has them. -/
def chunks : Nat := 51

/-- The entries of each table, as the table chip takes them: `x + 2 ^ 255 * y`. Tables `0` to
`chunks - 1` are the position tables, and table `chunks` the start table. -/
def tables : Array (Array Nat) :=
  Array.ofFn fun t : Fin (chunks + 1) => Array.ofFn fun m : Fin 1024 =>
    let seed := 1000003 * (t.val + 1) + 2 * m.val
    coordinate seed + 2 ^ 255 * coordinate (seed + 1)

/-- The entries of table `j`. -/
def entries (j : Nat) : Nat → Nat := fun m => (tables[j]!)[m]!

/-- The name of table `j`. -/
def tableName (j : Nat) : String := if j = chunks then "start" else s!"table{j}"

/-- The digit `i` of hash `h`: the same in every hash, so that every hash computes the same
calls and witness generation computes each once (`computeCalls`). -/
def digit (_h i : Nat) : Nat := (137 * i + 5) % 1024

/-- Table `j` as the hash calls it. -/
def tableAt (j : Nat) : TypedChip := Gadgets.Lookup.table (tableName j) (entries j)

/-- Every table's chip, built once. -/
def tableChips : Array TypedChip := Array.ofFn fun j : Fin (chunks + 1) => tableAt j.val

/-- `tableAt`, read from `tableChips`. -/
unsafe def tableAtCached (j : Nat) : TypedChip :=
  match tableChips[j]? with
  | some T => T
  | none => tableAt j

/-- Table `j`, which compiled code reads from `tableChips`: a program run builds the chip of each
call, and the circuit is run several times (to assemble, lower and compute the witness), so
building each table at each call builds 101 tables per hash per run. -/
@[implemented_by tableAtCached] def table (j : Nat) : TypedChip := tableAt j

/-- `TableAddition.entryPoint` for table `j`. -/
def entryOf (j : Nat) (digit : Value 10) : CircuitM PointValue := do
  let (xLow, xTop, yLow, yTop, ()) ← callTyped (table j) (#v[digit], ())
  return ⟨⟨xLow, xTop⟩, ⟨yLow, yTop⟩⟩

/-- The circuit: `hashes` hashes over tables, each in ShieldedLabs/epoch-joinsplit's step shape:
the start table's entry its first digit names, then for each further digit `i` a hash step with
the entries of tables `chunks - 1 - i` and `chunks - i` that the digit names
(`TableAddition.hashStep`, with the tables' chips built once). -/
def circuit (hashes : Nat) : CircuitM Unit := do
  for _ in [:hashes] do
    let digits ← privateInputs chunks 10
    let mut point ← entryOf chunks digits[0]!
    for i in [1:chunks] do
      point ← stepAdd point (← entryOf (chunks - 1 - i) digits[i]!)
        (← entryOf (chunks - i) digits[i]!)

/-! ## Its hints, on integers -/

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

/-- The private inputs of a field product call for `a * b`: the quotient's limbs, then each
width's fold and residues of `a`, `b`, the quotient and the remainder. -/
def productHints (a b : Nat) : List Nat :=
  limbsOf (a * b / prime) ++ residuesOf [a, b, a * b / prime, a * b % prime]

/-- The private inputs of the chord addition of `(x, y)` and `(u, v)`, with `x ≠ u`, in the
order `chordAdd` takes them, and the sum. -/
def chordHints (x y u v : Nat) : List Nat × Nat × Nat :=
  let run := subtract u x
  let slope := subtract v y * inverse run % prime
  let quotient := slope * slope / prime
  let square := slope * slope % prime
  let sumX := subtract (subtract square x) u
  let step := subtract x sumX
  let sumY := subtract (slope * step % prime) y
  ([slope, quotient, square, slope * run % prime, slope * step % prime].flatMap limbsOf
    ++ residuesOf [slope, quotient, square] ++ productHints slope run
    ++ productHints slope step, sumX, sumY)

/-- The circuit's private inputs, in order: for each hash its digits, then for each step the
hints of its addition. -/
def privateValues (hashes : Nat) : Array Nat := Id.run do
  let mut values : Array Nat := #[]
  for h in [:hashes] do
    values := values ++ (List.range chunks).toArray.map (digit h)
    let start := (tables[chunks]!)[digit h 0]!
    let mut x := start % 2 ^ 255
    let mut y := start / 2 ^ 255
    for i in [1:chunks] do
      let entry := (tables[chunks - 1 - i]!)[digit h i]!
      let (hints, sumX, sumY) := chordHints x y (entry % 2 ^ 255) (entry / 2 ^ 255)
      values := values ++ hints.toArray
      x := sumX
      y := sumY
  return values


end Check.HashCircuit
