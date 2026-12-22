import Epoch.Proofs.Arithmetization.Placement
import Epoch.Arithmetization.Exported

/-!
# The chip system a circuit compiles to

Every circuit compiles: the placement of its regions is valid (`Circuit.valid`). So the proofs
are about `Circuit.compiled`, with no hypothesis that `compile` returned a system, and the
system the statements name (`Circuit.flat`) is its lowering.
-/

namespace Arithmetization

open R1CS

/-- **The chip system a circuit compiles to**: its regions, placed, with its checks. -/
def Circuit.compiled (circuit : Circuit) : ChipSystem := circuit.system circuit.valid

/-- `compile` returns the circuit's chip system. -/
theorem Circuit.compile_eq_compiled (circuit : Circuit) :
    circuit.compile = some circuit.compiled := circuit.compile_eq_some

/-- The system the statements name is the compiled chip system's. -/
theorem Circuit.flat_eq (circuit : Circuit) : circuit.flat = circuit.compiled.toSystem := by
  unfold Circuit.flat
  rw [circuit.compile_eq_compiled]

/-- The system a circuit is exported as is the compiled chip system's. -/
theorem Circuit.exported_eq (circuit : Circuit) (forProver : Bool) :
    circuit.exported forProver = exportedSystem circuit.compiled forProver := by
  unfold Circuit.exported
  rw [circuit.compile_eq_compiled]

end Arithmetization
