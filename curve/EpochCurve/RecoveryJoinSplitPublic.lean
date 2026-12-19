import EpochCurve.JoinSplitTables
import Epoch.Proofs.Circuits.RecoveryJoinSplitBytes

/-!
# Soundness of the Recovery JoinSplit circuit, from any public input

`valid_of_satisfies` starts from a statement and its encoding. Here soundness starts from the
public input alone: for every chip system `C` the circuit lowers to, a public input on which
some witness satisfies `C` is the encoding of a statement, and that statement is valid
(`valid_of_satisfies_public`). So a public input that encodes no statement, such as one with a
nullifier that is not below the field's prime, has no satisfying witness.

A verifier holds a statement as its 200 bytes. `valid_of_satisfies_bytes` starts from those:
if some witness satisfies `C` on the public input the bytes give (`publicOfBytes`), the bytes
are the encoding of a valid statement.

The assumptions are those of `valid_of_satisfies`.
-/

namespace Circuits.RecoveryJoinSplit

open R1CS (ChipSystem)
open Arithmetization Gadgets.JoinSplit
open _root_.RecoveryJoinSplit (Parameters)

-- The specification's relation stays a name: nothing here computes it.
attribute [local irreducible] _root_.RecoveryJoinSplit.opens

/-- **A satisfiable public input encodes a valid statement.** For parameters whose points are
on the curve, tables that are those parameters', and every chip system `C` the circuit lowers
to: if some witness satisfies `C` on the public input `pub`, then `pub` is the encoding of a
statement that admits a transfer. -/
theorem valid_of_satisfies_public {T : Tables} {p : Parameters} (hp : OnCurve p)
    (hT : TablesFor T p) (C : ChipSystem) (hC : (circuit T).lower = some C)
    (pub : R1CS.PublicInput C.publicWords) (W : R1CS.Witness C.wordLog)
    (hsat : C.Satisfies pub W) :
    ∃ s : _root_.RecoveryJoinSplit.Statement,
      encodePublic C s = pub ∧ _root_.RecoveryJoinSplit.valid p s := by
  obtain ⟨hlog, -⟩ := assemble_sound (program T) publics hC pub W hsat
  have hholds : ProgramHolds p (assembledVal (program T) publics
      ⟨vectorBits (circuit T) C W, publicBits C pub⟩) (handles T) := by
    rw [handles_eq]; exact program_sound hp hT {} _ hlog
  obtain ⟨s, t, hopens, hanchor, hnullifier₀, hnullifier₁, hcommitment₀, hcommitment₁, hnet,
    hsigHash⟩ := hholds
  exact ⟨s, encodePublic_eq_of_holds T hC pub W hsat hanchor hnullifier₀ hnullifier₁
    hcommitment₀ hcommitment₁ hnet hsigHash, t, hopens⟩

/-- **A satisfiable public input encodes a valid statement**, for the circuit with the tables
of a parameter set. -/
theorem valid_of_satisfies_public_ofParameters {p : Parameters} (hp : OnCurve p)
    (hs : SinsemillaDefined p) (C : ChipSystem)
    (hC : (circuit (Tables.ofParameters p)).lower = some C)
    (pub : R1CS.PublicInput C.publicWords) (W : R1CS.Witness C.wordLog)
    (hsat : C.Satisfies pub W) :
    ∃ s : _root_.RecoveryJoinSplit.Statement,
      encodePublic C s = pub ∧ _root_.RecoveryJoinSplit.valid p s :=
  valid_of_satisfies_public hp (tablesFor_ofParameters hp hs) C hC pub W hsat

/-- **Bytes with a satisfying witness are a valid statement's.** For every chip system `C` the
circuit lowers to: if some witness satisfies `C` on the public input of 200 bytes, then those
bytes are the encoding of a statement that admits a transfer. -/
theorem valid_of_satisfies_bytes {T : Tables} {p : Parameters} (hp : OnCurve p)
    (hT : TablesFor T p) (C : ChipSystem) (hC : (circuit T).lower = some C)
    (bytes : List _root_.RecoveryJoinSplit.Byte) (hbytes : bytes.length = 200)
    (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies (publicOfBytes C bytes) W) :
    ∃ s : _root_.RecoveryJoinSplit.Statement,
      s.encode = bytes ∧ _root_.RecoveryJoinSplit.valid p s := by
  obtain ⟨s, hpub, hvalid⟩ := valid_of_satisfies_public hp hT C hC _ W hsat
  have hpw := publicWords_eq T hC
  rw [encodePublic_eq_publicOfBytes hpw] at hpub
  exact ⟨s, publicOfBytes_injective hpw (length_encode s) hbytes hpub, hvalid⟩

/-- **Bytes with a satisfying witness are a valid statement's**, for the circuit with the tables
of a parameter set. -/
theorem valid_of_satisfies_bytes_ofParameters {p : Parameters} (hp : OnCurve p)
    (hs : SinsemillaDefined p) (C : ChipSystem)
    (hC : (circuit (Tables.ofParameters p)).lower = some C)
    (bytes : List _root_.RecoveryJoinSplit.Byte) (hbytes : bytes.length = 200)
    (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies (publicOfBytes C bytes) W) :
    ∃ s : _root_.RecoveryJoinSplit.Statement,
      s.encode = bytes ∧ _root_.RecoveryJoinSplit.valid p s :=
  valid_of_satisfies_bytes hp (tablesFor_ofParameters hp hs) C hC bytes hbytes W hsat

end Circuits.RecoveryJoinSplit
