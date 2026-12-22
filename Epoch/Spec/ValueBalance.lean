import Epoch.Spec.R1CS

/-!
# What the value balance circuit proves

The value rules of the transaction statement, for `n` actions: the spent values less the new
values are the public balance, over the integers, and a value is zero unless its kind is
enabled. There are two public words: the balance, a signed 64-bit integer, and a word of
flags, whose bit 0 enables spends and bit 1 outputs.
-/

namespace Examples.ValueBalance

/-- What is public: the balance and what is enabled. -/
structure Statement where
  /-- The spent values less the new values: a signed integer, in two's complement. -/
  balance : BitVec 64
  /-- Whether a spent value may be other than zero. -/
  enableSpends : Bool
  /-- Whether a new value may be other than zero. -/
  enableOutputs : Bool

/-- A private witness: each action's spent value and new value. -/
abbrev Values (n : Nat) := Vector (BitVec 64 × BitVec 64) n

/-- The relation the statement proves: a value is zero unless its kind is enabled, and the spent
values less the new values are the balance, over the integers. -/
def Relation (n : Nat) (x : Statement) (w : Values n) : Prop :=
  (∀ i : Fin n, (w[i].1 = 0 ∨ x.enableSpends = true) ∧ (w[i].2 = 0 ∨ x.enableOutputs = true)) ∧
    ((w.toList.map (·.1.toNat)).sum : Int) - ((w.toList.map (·.2.toNat)).sum : Int) =
      x.balance.toInt

/-- The number of bits `n` actions' values are written as. -/
def valuesBitCount (n : Nat) : Nat := 128 * n

/-- Values, as bits: for each action, its spent value's 64 bits, then its new value's. -/
def valuesBits {n : Nat} (w : Values n) (i : Nat) : Bool :=
  if h : i / 128 < n then
    if i % 128 < 64 then w[i / 128].1.getLsbD (i % 128) else w[i / 128].2.getLsbD (i % 128 - 64)
  else false

/-- The word of flags: bit 0 is whether spends are enabled, bit 1 whether outputs are. -/
def flagsWord (x : Statement) : BitVec 64 :=
  BitVec.ofNat 64 (x.enableSpends.toNat + 2 * x.enableOutputs.toNat)

/-- The public input of a statement: the balance, then the word of flags. -/
def encodePublic (x : Statement) : R1CS.PublicInput 2 :=
  fun j => if j.val = 0 then x.balance else flagsWord x

end Examples.ValueBalance
