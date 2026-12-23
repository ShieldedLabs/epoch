import Epoch.Arithmetization.Log

/-!
# Value balance

Sums of 64-bit values, over the integers. A sum is kept in 128 bits, two whole words, which
sums of fewer than `2 ^ 63` values cannot wrap. A signed 64-bit balance is compared in offset
binary: `2 ^ 63` is added to both sides, which on the balance flips its top bit and costs
nothing. Each step adds one spent value and one new value to their running sums, in a chip of
its own, and checks that a value is zero unless its kind is enabled.
-/

namespace Gadgets

open Arithmetization

/-- A 64-bit value as 128 bits, zero above. -/
def widen (v : Value 64) : Value 128 := v.place 0 64 0 128

/-- Asserts that `v` is zero unless `enabled` is set. -/
def assertZeroUnless (enabled : Value 1) (v : Value 64) : CircuitM Unit :=
  assertAndZero ((enabled.xor (Value.constant 1 1)).broadcast 64) v

/-- What a balance step takes: a spent value and a new value, the sums of those before them,
and the word of flags: bit 0 is whether spends of non-zero value are enabled, and bit 1 whether
outputs are. -/
abbrev BalanceInputs := Value 64 × Value 64 × Value 128 × Value 128 × Value 64

/-- One step of a value balance whose word of flags is known to be zero above its two flags:
each value is zero unless its kind is enabled, and each sum has its value added. -/
def addValues : BalanceInputs → CircuitM (Value 128 × Value 128)
  | (old, new, sumOld, sumNew, flags) => do
    assertZeroUnless (flags.slice 0 1) old
    assertZeroUnless (flags.slice 1 1) new
    let sumOld ← wrappingAdd sumOld (widen old)
    let sumNew ← wrappingAdd sumNew (widen new)
    return (sumOld, sumNew)

/-- Asserts that the word `flags` is zero above its two flags. -/
def assertFlags (flags : Value 64) : CircuitM Unit :=
  assertAndZero (Value.constant 62 (2 ^ 62 - 1)) (flags.slice 2 62)

/-- One step of a value balance: the word of flags is zero above its two flags, each value is
zero unless its kind is enabled, and each sum has its value added.

The flags are checked here, in every step, and not once by the caller: a check in the caller is
a row of the root chip, which is the only one of its kind, and a row here is one more of a
chip's that has many. -/
def balanceStepOf : BalanceInputs → CircuitM (Value 128 × Value 128)
  | (old, new, sumOld, sumNew, flags) => do
    assertFlags flags
    addValues (old, new, sumOld, sumNew, flags)

/-- The balance step as a chip. -/
def balanceChip : Template BalanceInputs (Value 128 × Value 128) :=
  Template.of "value balance step" balanceStepOf

/-- A balance step on the sums `sums`, whose spent and new values are private inputs of the
chip. Returns the two values, then the sums with them added. -/
def balanceStep (flags : Value 64) (sums : Value 128 × Value 128) :
    CircuitM ((Value 64 × Value 64) × (Value 128 × Value 128)) := do
  let (inputs, out) ← callWhere balanceChip fun (old, new, _, _, _) =>
    (old, new, sums.1, sums.2, flags)
  return ((inputs.1, inputs.2.1), out)

/-- The sums a value balance starts from: `2 ^ 63` for the spent values, and for the new values
the signed 64-bit `balance` with its top bit flipped, which is the balance plus `2 ^ 63`. -/
def startSums (balance : Value 64) : Value 128 × Value 128 :=
  (Value.constant 128 (2 ^ 63), widen (balance.xor (Value.constant 64 (2 ^ 63))))

/-- Asserts that the spent values of `n` steps, less the new values, are the signed 64-bit
`balance`, over the integers, for fewer than `2 ^ 63` steps. The sum of the spent values starts
at `2 ^ 63` and that of the new values at the balance with its top bit flipped, which is the
balance plus `2 ^ 63`; they end equal. A value is zero unless its kind is enabled in the word
`flags`, which every step checks is zero above its two flags. Returns each step's values. -/
def valueBalance (n : Nat) (flags balance : Value 64) :
    CircuitM (Vector (Value 64 × Value 64) n) := do
  let (values, sums) ← chainM (fun (_ : Fin n) sums => balanceStep flags sums)
    (startSums balance)
  assertEqual sums.1 sums.2
  return values

/-- The private inputs of a value balance: each step's spent value, then its new value. -/
def balanceInputs {n : Nat} (values : Vector (BitVec 64 × BitVec 64) n) : List Bits :=
  (List.ofFn fun i : Fin n =>
    [fun j => values[i].1.getLsbD j, fun j => values[i].2.getLsbD j]).flatten

end Gadgets
