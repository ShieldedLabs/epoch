import Epoch.Arithmetization.Log

/-!
# Value balance

Sums of 64-bit values, over the integers. A sum is kept in 128 bits, two whole words, which
sums of fewer than `2 ^ 63` values cannot wrap. A signed 64-bit balance is compared in offset
binary: `2 ^ 63` is added to both sides, which on the balance flips its top bit and costs
nothing. So a circuit starts at `startSums`, adds each spent and new value with `addValues`, which
checks that a value is zero unless its kind is enabled, checks the word of flags once with
`assertFlags`, and asserts that the two sums it ends with are equal.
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

/-- The sums a value balance starts from: `2 ^ 63` for the spent values, and for the new values
the signed 64-bit `balance` with its top bit flipped, which is the balance plus `2 ^ 63`. -/
def startSums (balance : Value 64) : Value 128 × Value 128 :=
  (Value.constant 128 (2 ^ 63), widen (balance.xor (Value.constant 64 (2 ^ 63))))

end Gadgets
