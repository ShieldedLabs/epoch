import Epoch.Gadgets.Blake3
import Epoch.Arithmetization.Lowering

/-!
# A call must bind every input, at its width

A circuit with a call that passes fewer or more inputs than its chip has, or an input of another
width than the chip's, does not lower: the untyped `call` binds none of its inputs, and lowering
checks that every input of every invocation has a source. A call that passes the chip's inputs
lowers. Tests run by compiled evaluation.
-/

namespace Arithmetization.Tests

open Gadgets.Blake3

/-- One compression call, with `first` as its first input, then `words` zero words, then the two
1-bit swap bits zero. The chip has 26 inputs of 32 bits, then the two swap bits. -/
def callWith (first : CircuitM LinearExpression) (words : Nat) : Circuit :=
  ((do
    let region ← Gadgets.Blake3.new
    let x ← first
    let _ ← call region (x :: List.replicate words (Value.constant 32 0).expr ++
      List.replicate 2 (Value.constant 1 0).expr)
    pure () : CircuitM Unit).run {}).2.finish

/-- A zero word. -/
def zero : CircuitM LinearExpression := pure (Value.constant 32 0).expr

#guard (callWith zero 24).lower.isNone
#guard (callWith zero 26).lower.isNone
-- An 8-bit private input as a 32-bit input: its upper 24 bits would go unconstrained.
#guard (callWith (do pure (← privateInput 8).expr) 25).lower.isNone
#guard (callWith zero 25).lower.isSome

end Arithmetization.Tests
