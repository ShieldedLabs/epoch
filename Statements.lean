import Epoch.Examples.MerklePath
import Epoch.Circuits.Transaction
import Epoch.Spec.Transaction.Statement

/-!
# The statements the circuit proofs establish

Each theorem here is stated with `sorry`. `lake comparator` (see `comparator.json`) checks that
`Epoch.Theorems` proves each with exactly this statement, using only the standard axioms, and
that the kernel accepts it. So no change to a proof can weaken one of them. A change to a
definition one of them reads can: `Epoch/Spec`, what a reduction's soundness and completeness and
a system's satisfaction mean (`Epoch/R1CS.lean`), and each circuit's definition, relation and
encodings, down through assembly and lowering (`Epoch/Arithmetization`). Review changes to those,
and to this file, as changes to what is proved.

This module is not part of the `Epoch` library: it is built only by `lake comparator`.
-/

namespace Examples.MerklePath
open R1CS (ChipSystem PublicInput)
open Arithmetization

theorem sound (n : Nat) (C : ChipSystem) (hC : (circuit n).lower = some C) :
    (reduction n C).Sound (Relation n) := sorry

theorem complete (n : Nat) (C : ChipSystem) (hC : (circuit n).lower = some C) :
    (reduction n C).Complete (Relation n) := sorry

theorem encodePublic_rootOf (n : Nat) (C : ChipSystem) (hC : (circuit n).lower = some C)
    (pub : PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (rootOf C pub) = pub := sorry

end Examples.MerklePath

namespace Circuits.Transaction
open R1CS (ChipSystem)
open Arithmetization

theorem sound (N : Nat) (hN : N ≤ 16) (C : ChipSystem) (hC : (circuit N).lower = some C) :
    (reduction N C).Sound (_root_.Transaction.RelationWithoutSpendAuthority N) := sorry

theorem encodePublic_publicOf (N : Nat) (C : ChipSystem)
    (hC : (circuit N).lower = some C) (pub : R1CS.PublicInput C.publicWords)
    (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (publicOf N C pub) = pub := sorry

end Circuits.Transaction

namespace Arithmetization

/-- The witness the check programs compute and check is the one completeness is proved of. -/
theorem assembledWords_eq {α : Type} {program : CircuitM α} {publics : α → List Term}
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C)
    (privates publicValues : Nat → Bits) :
    assembledWords program publics C (assembledAssignment program publics privates publicValues) =
      Array.ofFn (assembledWitness program publics C privates publicValues) := sorry

end Arithmetization

namespace Transaction
open Blake3

theorem decode?_encode {N : Nat} (x : PublicInput N) :
    PublicInput.decode? N x.encode = some x := sorry

theorem encode_of_decode? {N : Nat} {bytes : List Byte} {x : PublicInput N}
    (h : PublicInput.decode? N bytes = some x) : x.encode = bytes := sorry

end Transaction
