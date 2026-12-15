import Epoch.Gadgets.Blake3
import Epoch.Arithmetization.Lowering

/-!
# A call must bind every input

A statement with a call that passes fewer or more inputs than its chip has does not lower: the
untyped `call` binds none of them, and lowering checks every input of every invocation has a
source. The Merkle path check covers a statement whose calls bind every input. A test run by
compiled evaluation.
-/

namespace Arithmetization.Tests

open Gadgets.Blake3

/-- One compression call with `inputs` zero words, of the chip's 28 inputs. -/
def callWith (inputs : Nat) : Statement :=
  ((do
    let region ← Gadgets.Blake3.new
    let _ ← call region (List.replicate inputs (Value.constant 32 0).expr)
    pure () : StatementM Unit).run {}).2.finish

#guard (callWith 27).lower.isNone
#guard (callWith 29).lower.isNone

end Arithmetization.Tests
