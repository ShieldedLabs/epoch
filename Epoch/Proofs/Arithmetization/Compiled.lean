import Epoch.Proofs.Arithmetization.Placement
import Epoch.Arithmetization.Exported

/-!
# The chip system a circuit compiles to

Every circuit compiles: the placement of its regions is valid (`Circuit.valid`). So the proofs
are about `Circuit.compiled`, with no hypothesis that `compile` returned a system, and the
system the statements name (`Circuit.exported`) is its lowering, over one vector.

`Circuit.sound_compiled` and `Circuit.sound_public_compiled` restate soundness about
`Circuit.compiled`. A proof about a circuit uses them, and not `Circuit.sound` at
`circuit.valid`: the kernel would otherwise compare `2 ^ circuit.compiled.wordLog` with
`2 ^ (circuit.system circuit.valid).wordLog`, and to compare two powers it first reduces each
exponent to a numeral, which compiles the circuit. Proved here, over any circuit, the
comparison unfolds no circuit. `Circuit.decodes` takes its witnesses over `Circuit.compiled`
for the same reason.
-/

namespace Arithmetization

open R1CS

/-- **The chip system a circuit compiles to**: its regions, placed, with its checks. -/
def Circuit.compiled (circuit : Circuit) : ChipSystem := circuit.system circuit.valid

/-- `compile` returns the circuit's chip system. -/
theorem Circuit.compile_eq_compiled (circuit : Circuit) :
    circuit.compile = some circuit.compiled := circuit.compile_eq_some

/-- The system a circuit is exported as is the compiled chip system's. -/
theorem Circuit.exported_eq (circuit : Circuit) (forProver : Bool) :
    circuit.exported forProver = exportedSystem circuit.compiled forProver := by
  unfold Circuit.exported
  rw [circuit.compile_eq_compiled]

/-- **The compiler is sound** (`Circuit.sound`), for the compiled chip system. -/
theorem Circuit.sound_compiled (circuit : Circuit)
    (pub : PublicInput circuit.compiled.publicWords) (W : Witness circuit.compiled.wordLog) (hsat : circuit.compiled.Satisfies pub W) :
    Entry.HoldsAll (circuit.env circuit.compiled W) circuit.log :=
  circuit.sound circuit.valid pub W hsat

/-- **The public words are the public input's** (`Circuit.sound_public`), for the compiled chip
system. -/
theorem Circuit.sound_public_compiled (circuit : Circuit)
    (pub : PublicInput circuit.compiled.publicWords) (W : Witness circuit.compiled.wordLog)
    (hsat : circuit.compiled.Satisfies pub W) (j : Fin circuit.publicWords) :
    wordOf (circuit.env circuit.compiled W) (publicValues circuit.publicWords)[j] = pub j :=
  circuit.sound_public circuit.valid pub W hsat j

end Arithmetization
