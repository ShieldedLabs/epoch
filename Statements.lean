import Epoch.Examples.MerklePath
import Epoch.Examples.ValueBalance
import Epoch.Examples.Chains
import Epoch.Check.VK

/-!
# The statements the circuit proofs establish

Each theorem here is stated with `sorry`. `lake comparator` (see `comparator.json`) checks that
`Epoch.Theorems` proves each with exactly this statement, using only the standard axioms, and
that the kernel accepts it. So no change to a proof can weaken one of them.

A statement names a system and says which public inputs it accepts (`System.Decides`,
`System.DecidesAsPrefix`). What a statement means is fixed by this file and
`Epoch/Spec`: the systems' own definitions, the circuits, their gadgets and the compiler, are
not read, because whichever system they define, the theorem says what it accepts.
`Surface.lean` checks that, and `Statements.pinned` records the
statements as elaborated, so that nothing imported here can change how this file is read.
The last theorem is about a file's bytes, and assumes that a program, `VK.check`, accepted them.
Its definition is not read either: whatever it does, the theorem says what follows.

This module is not part of the `Epoch` library: it is built only by `lake comparator`.
-/

namespace Examples.MerklePath

/-- The Merkle path's system, at depth `n`, has the root's four public words, and accepts
exactly the public inputs of the roots that some leaf, position and path have as their Merkle
root. -/
theorem decides (n : Nat) : (circuit n).flat.Decides encodePublic (Relation n) := sorry

end Examples.MerklePath

namespace Examples.ValueBalance

/-- The value balance's system, for at least one action and fewer than `2 ^ 63`, has two public
words, and accepts exactly the public inputs of the statements for which some values are zero
unless their kind is enabled and have the statement's balance. -/
theorem decides (n : Nat) (h0 : 0 < n) (hn : n < 2 ^ 63) :
    (circuit n).flat.Decides encodePublic (Relation n) := sorry

end Examples.ValueBalance

namespace Examples.Chains

/-- The chains' system has eight public words, the seed's, the message's and the key's, and
accepts exactly the public inputs of the statements for which some one-time signature, under
some leaf, has digits that sum as they must and chain ends whose hash is the key. -/
theorem decides : circuit.flat.Decides encodePublic Relation := sorry

end Examples.Chains

namespace VK

/-- Bytes that the check accepts as the verifying key of a circuit for `Spec` are a system, as
`readSystem` reads them, that is a circuit for `Spec` over one vector: between the unit and the
padding a verifier gives, it accepts exactly the encodings of the statements that have a witness
meeting `Spec`. With a theorem above for the circuit, this says what a proof under the key
means, in terms of the specification alone. -/
theorem check_decides {Stmt SemWit : Type} {publicWords : Nat}
    (circuit : Arithmetization.Circuit) (forProver : Bool) (bytes : ByteArray)
    (encodePublic : Stmt → R1CS.PublicInput publicWords) (Spec : Stmt → SemWit → Prop)
    (h : check circuit forProver bytes = true)
    (decides : circuit.flat.Decides encodePublic Spec) :
    ∃ S, readSystem bytes = some S ∧ S.DecidesAsPrefix encodePublic Spec := sorry

end VK
