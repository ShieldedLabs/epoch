import Epoch.Arithmetization.ChipTemplate

/-!
# The value balance

Two 64-bit values spent are two made plus a net value, a 64-bit integer in two's complement:
`in0 + in1 = out0 + out1 + net` over the integers. The chip adds each pair with its carry, adds
the net value's bits to the sum of the values made, and compares: the low 64 bits are equal, and
the carries on one side, with the net value's sign on the other, count the same.
-/

namespace Gadgets.Balance

open Arithmetization Arithmetization.Builder

/-- The body of the balance check. -/
def balanceBody (arguments : Value 64 × Value 64 × Value 64 × Value 64 × Value 64) :
    ChipM Unit := do
  let spent0 ← materialize arguments.1
  let spent1 ← materialize arguments.2.1
  let made0 ← materialize arguments.2.2.1
  let made1 ← materialize arguments.2.2.2.1
  let net ← materialize arguments.2.2.2.2
  let zero ← constant 1 0
  let one ← constant 1 1
  let spent ← addWithCarryOut spent0 spent1 zero
  let made ← addWithCarryOut made0 made1 zero
  let total ← addWithCarryOut made.1 net zero
  let negative ← slice net 63 1
  assertEqualWhere one spent.1 total.1
  assertEqualWhere one (← xor spent.2 negative) (← xor made.2 total.2)
  assertEqualWhere one (← and spent.2 negative) (← and made.2 total.2)

@[irreducible] def balanceTemplate :
    ChipTemplate (Value 64 × Value 64 × Value 64 × Value 64 × Value 64) Unit :=
  chipTemplate "value balance" balanceBody

theorem balanceTemplate_eq : balanceTemplate = chipTemplate "value balance" balanceBody := by
  unfold balanceTemplate; rfl

/-- Asserts that `spent0 + spent1 = made0 + made1 + net`, with `net` a signed integer. -/
def assertBalance (spent0 spent1 made0 made1 net : Value 64) : CircuitM Unit :=
  balanceTemplate.call (spent0, spent1, made0, made1, net)

end Gadgets.Balance
