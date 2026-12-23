import Epoch.Examples.Chains
import Epoch.Circuits.TransactionWithoutSpendAuthority
import Epoch.Check.VK

/-!
# The statements the circuit proofs establish

Each theorem here is stated with `sorry`. `lake comparator` (see `comparator.json`) checks that
`Epoch.Theorems` proves each with exactly this statement, using only the standard axioms, and
that the kernel accepts it. So no change to a proof can weaken one of them.

A statement names a system and says which statements it can be satisfied on and what a vector
that satisfies it holds (`System.Decodes`). What a statement means is fixed by this file and
`Epoch/Spec`: the systems' own definitions, the circuits, their gadgets, the compiler and the
exporter, are not read, because whichever system they define, the theorem says what it accepts.
`Surface.lean` checks that, and `Statements.pinned` records the statements as elaborated, so
that nothing imported here can change how this file is read. The last theorem is about a
file's bytes, and assumes that a program, `VK.check`, accepted them. Its definition is not read
either: whatever it does, the theorem says what follows.

This module is not part of the `Epoch` library: it is built only by `lake comparator`.
-/

namespace Examples.Chains

/-- The chains' system, as it is exported, takes eight public words, the seed's, the message's
and the key's. A one-time signature, under some leaf, whose digits sum as they must and whose
chain ends hash to the key is held, at fixed places, by a vector that satisfies it on the
statement; and whatever satisfies it holds such a signature, at those places, for the public
input's statement. -/
theorem decodes (forProver : Bool) :
    (circuit.exported forProver).Decodes encodePublic signatureBitCount signatureBits
      Relation := sorry

end Examples.Chains

namespace TransactionWithoutSpendAuthority

/-- **WARNING: this does not say that a spend is authorized.** `Relation` is the transaction's
relation without the signature by `ak` over `sighash`: the system accepts any `sighash`, and the
theorem neither checks nor assumes a signature. A signature on `sighash` checked separately is
not enough either: `ak` is private, so nothing says that signature's key is the `ak` here.

The transaction's system, for fewer than `2 ^ 63` Actions, as it is exported, takes `10 + 8 N`
public words. Every witness in `Relation` with a statement is held, at fixed places, by a vector
that satisfies it on the statement; and whatever satisfies it holds such a witness, at those
places, for the public input's statement. -/
theorem decodes (N : Nat) (hN : N < 2 ^ 63) (forProver : Bool) :
    ((circuit N).exported forProver).Decodes encodePublic (witnessBitCount N) witnessBits
      (Relation N) := sorry

end TransactionWithoutSpendAuthority

namespace VK

/-- Bytes that the check accepts as the verifying key of a circuit are a system, as
`readSystem` reads them, that holds a witness of `Spec` wherever the system the circuit is
exported as does. With a theorem above for the circuit, this says what a proof under the key
means, in terms of the specification alone. -/
theorem check_decodes {Stmt SemWit : Type} {publicWords : Nat}
    (circuit : Arithmetization.Circuit) (forProver : Bool) (bytes : ByteArray)
    (encodePublic : Stmt → R1CS.PublicInput publicWords) (bits : Nat)
    (toBits : SemWit → Nat → Bool) (Spec : Stmt → SemWit → Prop)
    (h : check circuit forProver bytes = true)
    (decodes : (circuit.exported forProver).Decodes encodePublic bits toBits Spec) :
    ∃ S, readSystem bytes = some S ∧ S.Decodes encodePublic bits toBits Spec := sorry

end VK
