import Epoch.Examples.MerklePath
import Epoch.Examples.ValueBalance
import Epoch.Examples.Chains
import Epoch.Check.VK

/-!
# The statements the circuit proofs establish

Each theorem here is stated with `sorry`. `lake comparator` (see `comparator.json`) checks that
`Epoch.Theorems` proves each with exactly this statement, using only the standard axioms, and
that the kernel accepts it. So no change to a proof can weaken one of them.

A statement names a system and says which public inputs it accepts and what a witness that
satisfies it holds (`System.Decodes`, `System.DecodesAsPrefix`). What a statement means is
fixed by this file and `Epoch/Spec`: the systems' own definitions, the circuits, their gadgets and the compiler, are
not read, because whichever system they define, the theorem says what it accepts.
`Surface.lean` checks that, and `Statements.pinned` records the
statements as elaborated, so that nothing imported here can change how this file is read.
The last theorem is about a file's bytes, and assumes that a program, `VK.check`, accepted them.
Its definition is not read either: whatever it does, the theorem says what follows.

This module is not part of the `Epoch` library: it is built only by `lake comparator`.
-/

namespace Examples.MerklePath

/-- The Merkle path's system, at depth `n`, has the root's four public words. It accepts every
root that some leaf, position and path have as their Merkle root; and whatever satisfies it
holds, at fixed places, a leaf, position and path whose Merkle root is the public input's. -/
theorem decodes (n : Nat) : (circuit n).flat.Decodes encodePublic (PathWitness.bitCount n)
    PathWitness.toBits (Relation n) := sorry

end Examples.MerklePath

namespace Examples.ValueBalance

/-- The value balance's system, for at least one action and fewer than `2 ^ 63`, has two public
words. It accepts every statement for which some values are zero unless their kind is enabled
and have the statement's balance; and whatever satisfies it holds such values, at fixed places,
for the public input's statement. -/
theorem decodes (n : Nat) (h0 : 0 < n) (hn : n < 2 ^ 63) :
    (circuit n).flat.Decodes encodePublic (valuesBitCount n) valuesBits (Relation n) := sorry

end Examples.ValueBalance

namespace Examples.Chains

/-- The chains' system has eight public words, the seed's, the message's and the key's. It
accepts every statement for which some one-time signature, under some leaf, has digits that sum
as they must and chain ends whose hash is the key; and whatever satisfies it holds such a
signature, at fixed places, for the public input's statement. -/
theorem decodes :
    circuit.flat.Decodes encodePublic signatureBitCount signatureBits Relation := sorry

end Examples.Chains

namespace VK

/-- Bytes that the check accepts as the verifying key of a circuit whose witnesses hold a
witness of `Spec` are a system, as `readSystem` reads them, that is such a circuit over one
vector: between the unit and the padding a verifier gives, it accepts every statement that has
a witness meeting `Spec`, and whatever satisfies it holds one at fixed places. With a theorem
above for the circuit, this says what a proof under the key means, in terms of the
specification alone. -/
theorem check_decodes {Stmt SemWit : Type} {publicWords : Nat}
    (circuit : Arithmetization.Circuit) (forProver : Bool) (bytes : ByteArray)
    (encodePublic : Stmt → R1CS.PublicInput publicWords) (bits : Nat)
    (toBits : SemWit → Nat → Bool) (Spec : Stmt → SemWit → Prop)
    (h : check circuit forProver bytes = true)
    (decodes : circuit.flat.Decodes encodePublic bits toBits Spec) :
    ∃ S, readSystem bytes = some S ∧ S.DecodesAsPrefix encodePublic bits toBits Spec := sorry

end VK
