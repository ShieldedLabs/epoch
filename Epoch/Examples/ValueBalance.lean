import Epoch.Gadgets.Balance
import Epoch.Arithmetization.Exported
import Epoch.Spec.ValueBalance

/-!
# A value balance as a circuit

The value rules of the transaction statement, for `n` actions: the spent values less the new
values are the public balance, over the integers, and a value is zero unless its kind is
enabled. Each action's spent and new values are private. There are two public words: the
balance, a signed 64-bit integer, and a word of flags, whose bit 0 enables spends and bit 1
outputs.

Every step checks that the flags' word is zero above those two bits (`Gadgets.balanceStepOf`).
So with at least one action the system is satisfied only on the public input of a statement
(`encodePublic`); with none, nothing reads the word.

Unlike the Merkle path it has carries, guards, inputs of mixed widths and public values
narrower than a word.
-/

namespace Examples.ValueBalance

open Arithmetization Gadgets

/-- The circuit program for `n` actions, given its two public words: the balance, then the
flags. Returns each action's spent and new values. -/
def program (n : Nat) (publics : Vector (Value 64) 2) :
    CircuitM (Vector (Value 64 × Value 64) n) :=
  valueBalance n publics[1] publics[0]

/-- The program's handles: each action's spent and new values. It is irreducible, so that no
proof evaluates the program; `handles_eq` unfolds it. -/
@[irreducible] def handles (n : Nat) : Vector (Value 64 × Value 64) n :=
  ((program n (publicValues 2)).run (Circuit.start 2)).1

theorem handles_eq (n : Nat) :
    handles n = ((program n (publicValues 2)).run (Circuit.start 2)).1 := by unfold handles; rfl

/-- The circuit of `n` actions' values: 2 public words of 64 bits. -/
def circuit (n : Nat) : Circuit := Circuit.of 2 (program n)

/-! ## Its witness -/

/-- The private witness an environment holds: the values of the program's handles. -/
def extract (n : Nat) (env : Env) : Values n :=
  Vector.ofFn fun i => (wordOf env (handles n)[i].1, wordOf env (handles n)[i].2)

end Examples.ValueBalance
