import Epoch.Arithmetization.Builder
import Epoch.Arithmetization.Log

/-!
# The value checks

The anchor and flag rules of each Action, and the balance across all of them, as one chip with
one call per Action.

The inputs are `value_old` and `value_new` (64 bits each), `root_xor_anchor` (8 words: the
spent note's root XOR the anchor), `enable_spends` and `enable_outputs` (1 bit each), and the
balance so far as `balance_low` and `balance_high` (64 bits each). The outputs are the next
balance, `next_balance_low` and `next_balance_high`. With `nz(v)` the OR of the bits of `v`:

- `nz(value_old) · root_xor_anchor = 0`: a spent note of non-zero value is in the tree;
- `nz(value_old) · ¬enable_spends = 0` and `nz(value_new) · ¬enable_outputs = 0`;
- the next balance is `balance + value_old − value_new` modulo `2 ^ 128`, two's complement.

The balance has 128 bits, so no prefix of a sum of at most 16 Actions wraps: the true sum is in
`(−2 ^ 68, 2 ^ 68)`.
-/

namespace Gadgets.ValueChecks

open Arithmetization Arithmetization.Builder

/-- The OR of the bits of `v`, as one bit: halves are ORed, `low ⊕ high ⊕ (low ∧ high)`, until
one bit is left. -/
def isNonZero : (k : Nat) → Vec (2 ^ k) → BuilderM (Vec 1)
  | 0, v => pure v
  | k + 1, v => do
    let low ← slice v 0 (2 ^ k)
    let high ← slice v (2 ^ k) (2 ^ k)
    let both ← and low high
    let either ← xor low high
    let folded ← xor either both
    isNonZero k folded

/-- The value checks chip's builder program. -/
def valueChecksProgram : BuilderM Unit := do
  let valueOld ← input "value_old" 64
  let valueNew ← input "value_new" 64
  let rootXorAnchor ← inputs "root_xor_anchor" 8 32
  let enableSpends ← input "enable_spends" 1
  let enableOutputs ← input "enable_outputs" 1
  let balanceLow ← input "balance_low" 64
  let balanceHigh ← input "balance_high" 64
  let spendIsNonZero ← isNonZero 6 valueOld
  let outputIsNonZero ← isNonZero 6 valueNew
  -- nz(v_old) · (root ⊕ anchor) = 0
  let spendWord ← broadcast spendIsNonZero 32
  let _ ← Vector.ofFnM fun k : Fin 8 => assertAndZero spendWord rootXorAnchor[k]
  -- nz(v_old) · ¬enS = 0 and nz(v_new) · ¬enO = 0
  let one ← constant 1 1
  assertEqualWhere spendIsNonZero enableSpends one
  assertEqualWhere outputIsNonZero enableOutputs one
  -- balance' = balance + v_old + ¬zext(v_new) + 1 modulo 2 ^ 128
  let zero ← constant 64 0
  let ones ← constant 64 (2 ^ 64 - 1)
  let noCarry ← constant 1 0
  let (low, carry) ← addWithCarryOut balanceLow valueOld noCarry
  let high ← addWithCarry balanceHigh zero carry
  let complement ← xor valueNew ones
  let (nextLow, borrow) ← addWithCarryOut low complement one
  let nextHigh ← addWithCarry high ones borrow
  output "next_balance_low" nextLow
  output "next_balance_high" nextHigh

/-- The value checks chip. It is irreducible, so that elaboration never evaluates it;
`valueChecksChip_eq` unfolds it. -/
@[irreducible] def valueChecksChip : Chip := build valueChecksProgram

theorem valueChecksChip_eq : valueChecksChip = build valueChecksProgram := by
  unfold valueChecksChip; rfl

/-! ## Interface -/

/-- The committed vector of input `value_old`. -/
def valueOldId : Nat := valueChecksChip.input "value_old"
/-- The committed vector of input `value_new`. -/
def valueNewId : Nat := valueChecksChip.input "value_new"
/-- The committed vector of input `root_xor_anchor_k`, word `k` of the root XOR the anchor. -/
def rootXorAnchorId (k : Fin 8) : Nat :=
  valueChecksChip.input ("root_xor_anchor" ++ "_" ++ toString k.val)
/-- The committed vector of input `enable_spends`. -/
def enableSpendsId : Nat := valueChecksChip.input "enable_spends"
/-- The committed vector of input `enable_outputs`. -/
def enableOutputsId : Nat := valueChecksChip.input "enable_outputs"
/-- The committed vector of input `balance_low`, the low 64 bits of the balance so far. -/
def balanceLowId : Nat := valueChecksChip.input "balance_low"
/-- The committed vector of input `balance_high`, the high 64 bits of the balance so far. -/
def balanceHighId : Nat := valueChecksChip.input "balance_high"
/-- The committed vector of output `next_balance_low`, the low 64 bits of the next balance. -/
def nextBalanceLowId : Nat := valueChecksChip.output "next_balance_low"
/-- The committed vector of output `next_balance_high`, the high 64 bits of the next balance. -/
def nextBalanceHighId : Nat := valueChecksChip.output "next_balance_high"

/-- The chip's interface: the two values, the root XOR the anchor, the two flags and the
balance, then the next balance. -/
def valueChecksInterface : Interface where
  inputs := [⟨64, 2, #v[valueOldId, valueNewId]⟩, ⟨32, 8, Vector.ofFn rootXorAnchorId⟩,
    ⟨1, 2, #v[enableSpendsId, enableOutputsId]⟩, ⟨64, 2, #v[balanceLowId, balanceHighId]⟩]
  outputs := [⟨64, 2, #v[nextBalanceLowId, nextBalanceHighId]⟩]

/-- The value checks chip, with its interface: one kernel check, which builds the chip once. -/
def valueChecks : TypedChip where
  name := "value checks"
  chip := valueChecksChip
  interface := valueChecksInterface
  checks := by decide +kernel

/-! ## In a circuit -/

/-- Checks one Action's values, and adds them to `balance`, as two 64-bit limbs, least
significant first: one call. Returns the balance after the Action. -/
def checkAction (valueOld valueNew : Value 64) (rootXorAnchor : Vector (Value 32) 8)
    (enableSpends enableOutputs : Value 1) (balance : Vector (Value 64) 2) :
    CircuitM (Vector (Value 64) 2) := do
  let outputs ← callTyped valueChecks
    (#v[valueOld, valueNew], rootXorAnchor, #v[enableSpends, enableOutputs], balance, ())
  return outputs.1

end Gadgets.ValueChecks
