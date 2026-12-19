import EpochCurve.RecoveryJoinSplitCircuit
import EpochCurve.SinsemillaHash

/-!
# The circuit's tables for a parameter set

`tablesFor_of`: the tables `Tables.of` makes for parameters whose points are on the curve are
those parameters', given that the two Sinsemilla hash programs are.
`tablesFor_ofParameters`: so are the tables and hashes of `Tables.ofParameters`, for parameters
whose Sinsemilla generators and start points make every first digit's additions defined
(`SinsemillaDefined`). `Circuits.RecoveryJoinSplit.program_sound_ofParameters` is then the
program's soundness with no hypothesis on tables.
-/

namespace Gadgets.JoinSplit

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Blake2b
  Gadgets.FixedBase Pallas
open RecoveryJoinSplit (Parameters sinsemillaHash bits)

/-- **The tables made for a parameter set are that set's.** -/
theorem tablesFor_of {p : Parameters} (hp : OnCurve p)
    {ivkHash : FieldValue → FieldValue → CircuitM PointValue}
    {noteHash : List Part → FieldValue → FieldValue → CircuitM PointValue}
    (hivk : ∀ ak nk : FieldValue, Spec (ivkHash ak nk) (fun r env =>
      ∀ a b : Base, ak.value env = a.val → nk.value env = b.val →
        Encodes env r (sinsemillaHash p p.qIvk (bits a.val 255 ++ bits b.val 255)) ∧
        (RecoveryJoinSplit.Sequential.hash p p.qIvk
          (bits a.val 255 ++ bits b.val 255)).isSome))
    (hnote : ∀ (fields : List Part) (rho psi : FieldValue),
      Spec (noteHash fields rho psi) (fun r env =>
        ∀ (bytes : List (BitVec 8)) (a b : Base), HoldsBytes env fields bytes →
          bytes.length = 72 → rho.value env = a.val → psi.value env = b.val →
          Encodes env r (sinsemillaHash p p.qNote
            (bits (RecoveryJoinSplit.ofLittleEndian bytes) 576 ++ bits a.val 255 ++
              bits b.val 255)) ∧
          (RecoveryJoinSplit.Sequential.hash p p.qNote
            (bits (RecoveryJoinSplit.ofLittleEndian bytes) 576 ++ bits a.val 255 ++
              bits b.val 255)).isSome)) :
    TablesFor (Tables.of p ivkHash noteHash) p where
  spend := tablesOf_windowEntry hp.spendGenerator _
  nullifier := tablesOf_windowEntry hp.nullifierGenerator _
  ivkBlinder := tablesOf_windowEntry hp.ivkBlinder _
  noteBlinder := tablesOf_windowEntry hp.noteBlinder _
  ivkHash := hivk
  noteHash := hnote

/-- The parameters' Sinsemilla hashes can be defined: each generator is a point of the curve,
not the point at infinity, and from each of the two start points the first digit's two additions
are defined, whatever the digit. -/
structure SinsemillaDefined (p : Parameters) : Prop where
  generators : Sinsemilla.GeneratorsFinite p.sinsemilla
  qIvk       : Sinsemilla.FirstDefined p.sinsemilla p.qIvk
  qNote      : Sinsemilla.FirstDefined p.sinsemilla p.qNote

/-- **The tables and hashes made for a parameter set are that set's.** -/
theorem tablesFor_ofParameters {p : Parameters} (hp : OnCurve p) (hs : SinsemillaDefined p) :
    TablesFor (Tables.ofParameters p) p := by
  refine tablesFor_of hp (fun ak nk => Sinsemilla.incomingViewingKeyHash_sound p hp.qIvk
    hs.generators hs.qIvk _ _ (Sinsemilla.startTableOf_startTable _ _ _ _)
    (Sinsemilla.positionTablesOf_positionTables _ _) ak nk) fun fields rho psi => ?_
  by_cases hwidth : messageWidth fields = 576
  · have hsize : Sinsemilla.messageSize (partsMessage fields ++
        (Sinsemilla.Message.ofField rho ++ Sinsemilla.Message.ofField psi)) = 1086 := by
      rw [Sinsemilla.messageSize_append, Sinsemilla.messageSize_append,
        Sinsemilla.messageSize_ofField, Sinsemilla.messageSize_ofField,
        messageSize_partsMessage, hwidth]
    unfold Sinsemilla.noteCommitmentHash
    refine (Sinsemilla.hashMessage_sound p p.qNote hp.qNote hs.generators hs.qNote _ _ _
      (by rw [hsize]; decide)
      (by rw [hsize]; exact Sinsemilla.startTableOf_startTable _ _ _ _)
      (by rw [hsize]; exact Sinsemilla.positionTablesOf_positionTables _ _)).mono
      fun r env h bytes a b hbytes hlength hrho hpsi => ?_
    rw [Sinsemilla.messageBits_append, Sinsemilla.messageBits_append,
      Sinsemilla.messageBits_ofField, Sinsemilla.messageBits_ofField,
      messageBits_of_holdsBytes hbytes, hlength, hrho, hpsi, ← List.append_assoc] at h
    exact h
  · exact (Spec.true _).mono fun r env _ bytes a b hbytes hlength => by
      exact absurd (by rw [hbytes.1, hlength]) hwidth

end Gadgets.JoinSplit

namespace Circuits.RecoveryJoinSplit

open Arithmetization Gadgets.JoinSplit

/-- **The Recovery JoinSplit program, with the tables of a parameter set, is sound**: for
parameters whose points are on the curve and whose Sinsemilla hashes can be defined, where the
program's constraints hold there are a statement and a transfer that the relation holds of, the
statement being the one the program's public values hold. -/
theorem program_sound_ofParameters {p : _root_.RecoveryJoinSplit.Parameters} (hp : OnCurve p)
    (hs : SinsemillaDefined p) :
    Spec (program (Tables.ofParameters p)) (fun h env => ProgramHolds p env h) :=
  program_sound hp (tablesFor_ofParameters hp hs)

end Circuits.RecoveryJoinSplit

namespace Circuits.RecoveryJoinSplit

open Arithmetization Gadgets.JoinSplit

/-- **A statement with a satisfying witness is valid**, for the circuit with the tables of a
parameter set: for parameters whose points are on the curve and whose Sinsemilla hashes can be
defined, and every chip system the circuit lowers to, a witness that satisfies the system on a
statement's encoding shows that the statement admits a transfer. -/
theorem valid_of_satisfies_ofParameters {p : _root_.RecoveryJoinSplit.Parameters}
    (hp : OnCurve p) (hs : SinsemillaDefined p) (C : R1CS.ChipSystem)
    (hC : (circuit (Tables.ofParameters p)).lower = some C)
    (s : _root_.RecoveryJoinSplit.Statement) (W : R1CS.Witness C.wordLog)
    (hsat : C.Satisfies (encodePublic C s) W) : _root_.RecoveryJoinSplit.valid p s :=
  valid_of_satisfies hp (tablesFor_ofParameters hp hs) C hC s W hsat

end Circuits.RecoveryJoinSplit
