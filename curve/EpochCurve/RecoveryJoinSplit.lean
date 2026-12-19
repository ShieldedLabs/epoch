import EpochCurve.JoinSplit
import Epoch.Circuits.RecoveryJoinSplit

/-!
# The Recovery JoinSplit program is sound

`program_sound`: where the program's constraints hold, there are a statement and a transfer that
the Recovery JoinSplit relation holds of (`RecoveryJoinSplit.opens`), the statement being the
one the program's public values hold: the anchor, the nullifiers, the commitments' `x`, the net
value and the signature hash.

It holds for parameters whose points are on the curve and for tables and hashes that are those
parameters' (`OnCurve`, `TablesFor`).
-/

namespace Circuits.RecoveryJoinSplit

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Blake2b
  Gadgets.JoinSplit Gadgets.Balance Pallas
open _root_.RecoveryJoinSplit (Parameters scalar)

-- The specification's hashes and multiples stay names: nothing here computes them.
attribute [local irreducible] _root_.RecoveryJoinSplit.expandSeed Pallas.Point.multiple
  _root_.RecoveryJoinSplit.sinsemillaHash _root_.RecoveryJoinSplit.Sequential.hash Pallas.Point.add
  _root_.RecoveryJoinSplit.membershipRoot _root_.Poseidon.hash _root_.RecoveryJoinSplit.openNote
  _root_.RecoveryJoinSplit.keys _root_.RecoveryJoinSplit.openInput
  _root_.RecoveryJoinSplit.outputCommitment
  _root_.RecoveryJoinSplit.noteBits

/-- What a pair of notes' values hold, under keys `K` and the anchor `root`: a spent note and a
new one that the specification's rules for a pair hold of, with their hashes defined. -/
def PairHolds (p : Parameters) (K : _root_.RecoveryJoinSplit.Keys) (env : Env) (h : PairHandles)
    (root : _root_.RecoveryJoinSplit.Digest) : Prop :=
  ∃ (P G Q : Point) (a : Base),
    (inputOf env h.spent P a).toOpening.valid ∧ (outputOf env h.made G Q).toOpening.valid ∧
    Q.onCurve ∧
    h.nullifier.value env =
      (_root_.RecoveryJoinSplit.openInput p K (inputOf env h.spent P a).toInputNote).nf.val ∧
    ((inputOf env h.spent P a).value = 0 ∨ _root_.RecoveryJoinSplit.membershipRoot
      (_root_.RecoveryJoinSplit.openInput p K (inputOf env h.spent P a).toInputNote).cmx a
      (inputOf env h.spent P a).position (inputOf env h.spent P a).siblings = root) ∧
    h.commitmentX.value env = (_root_.RecoveryJoinSplit.outputCommitment p (outputOf env h.made G Q)
      (_root_.RecoveryJoinSplit.openInput p K (inputOf env h.spent P a).toInputNote).nf).val ∧
    (_root_.RecoveryJoinSplit.Sequential.hash p p.qNote
      (_root_.RecoveryJoinSplit.noteBits (inputOf env h.spent P a).toOpening
        (P.multiple (scalar (K.ivk (inputOf env h.spent P a).toInputNote).val)) a)).isSome ∧
    (_root_.RecoveryJoinSplit.Sequential.hash p p.qNote
      (_root_.RecoveryJoinSplit.noteBits (outputOf env h.made G Q).toOpening Q
        (_root_.RecoveryJoinSplit.openInput p K (inputOf env h.spent P a).toInputNote).nf)).isSome

/-- **A pair of notes is the specification's.** -/
theorem pair_sound {T : Tables} {p : Parameters} (hp : OnCurve p) (hT : TablesFor T p)
    (k : KeyValues) :
    Spec (pair T k) (fun h env => ∀ K : _root_.RecoveryJoinSplit.Keys,
      k.nk.value env = K.nk.val → k.externalIvk.value env = K.externalIvk.val →
      k.internalIvk.value env = K.internalIvk.val →
        PairHolds p K env h (Blake3.digest (wordsOf env anchor))) := by
  unfold pair
  refine Spec.seq (Spec.true _) fun spent => ?_
  refine Spec.seq (spend_sound hp hT k spent anchor) fun nullifier => ?_
  refine Spec.seq (Spec.true _) fun made => ?_
  refine Spec.seq (output_sound hp hT made nullifier) fun commitmentX => ?_
  refine Spec.pure fun env houtput _ hspend _ K hnk hexternal hinternal => ?_
  obtain ⟨P, a, hvalid, hnullifier, hmember, hdefined⟩ := hspend K hnk hexternal hinternal
  obtain ⟨G, Q, hmade, hQ, hcommitment, hmadeDefined⟩ := houtput _ hnullifier
  exact ⟨P, G, Q, a, hvalid, hmade, hQ, hnullifier, hmember, hcommitment, hdefined,
    hmadeDefined⟩

/-- What the program's values hold: a statement and a transfer that the Recovery JoinSplit
relation holds of, the statement being the one the public values hold. -/
def ProgramHolds (p : Parameters) (env : Env) (h : Handles) : Prop :=
  ∃ (s : _root_.RecoveryJoinSplit.Statement) (t : _root_.RecoveryJoinSplit.Transfer),
    _root_.RecoveryJoinSplit.opens p s t ∧
    s.anchor = Blake3.digest (wordsOf env anchor) ∧
    (s.nullifier 0).val = h.first.nullifier.value env ∧
    (s.nullifier 1).val = h.second.nullifier.value env ∧
    (s.commitmentX 0).val = h.first.commitmentX.value env ∧
    (s.commitmentX 1).val = h.second.commitmentX.value env ∧
    s.net = wordOf env net ∧
    s.sigHash = Blake3.digest (wordsOf env sigHash)

/-- **The Recovery JoinSplit program is sound.** -/
theorem program_sound {T : Tables} {p : Parameters} (hp : OnCurve p) (hT : TablesFor T p) :
    Spec (program T) (fun h env => ProgramHolds p env h) := by
  unfold program
  refine Spec.seq (Spec.true _) fun spendingKey => ?_
  refine Spec.seq (keys_sound hp hT spendingKey) fun k => ?_
  refine Spec.seq (pair_sound hp hT k) fun first => ?_
  refine Spec.seq (pair_sound hp hT k) fun second => ?_
  refine Spec.seq (assertBalance_spec first.spent.value second.spent.value first.made.value
    second.made.value net) fun _ => ?_
  refine Spec.pure fun env hbalance hsecond hfirst hkeys _ => ?_
  unfold KeysHold at hkeys
  obtain ⟨hvalid, -, hnk, hexternal, hinternal, hkeyDefined⟩ := hkeys
  obtain ⟨P₀, G₀, Q₀, a₀, hv₀, hm₀, hQ₀, hnf₀, hroot₀, hcm₀, hd₀, hmd₀⟩ :=
    hfirst _ hnk hexternal hinternal
  obtain ⟨P₁, G₁, Q₁, a₁, hv₁, hm₁, hQ₁, hnf₁, hroot₁, hcm₁, hd₁, hmd₁⟩ :=
    hsecond _ hnk hexternal hinternal
  let K := _root_.RecoveryJoinSplit.keys p (wordBytes (wordsOf env spendingKey))
  let i₀ := inputOf env first.spent P₀ a₀
  let i₁ := inputOf env second.spent P₁ a₁
  let o₀ := outputOf env first.made G₀ Q₀
  let o₁ := outputOf env second.made G₁ Q₁
  let n₀ := (_root_.RecoveryJoinSplit.openInput p K i₀.toInputNote).nf
  let n₁ := (_root_.RecoveryJoinSplit.openInput p K i₁.toInputNote).nf
  refine ⟨⟨Blake3.digest (wordsOf env anchor), ![n₀, n₁],
      ![_root_.RecoveryJoinSplit.outputCommitment p o₀ n₀,
        _root_.RecoveryJoinSplit.outputCommitment p o₁ n₁],
      wordOf env net, Blake3.digest (wordsOf env sigHash)⟩,
    ⟨wordBytes (wordsOf env spendingKey), ![i₀, i₁], ![o₀, o₁]⟩,
    ⟨⟨hvalid, hbalance, fun j => ?_⟩, hkeyDefined, fun j => ?_⟩, rfl, hnf₀.symm, hnf₁.symm,
    hcm₀.symm, hcm₁.symm, rfl, rfl⟩
  · fin_cases j
    · exact ⟨hv₀, hm₀, hQ₀, rfl, hroot₀, rfl⟩
    · exact ⟨hv₁, hm₁, hQ₁, rfl, hroot₁, rfl⟩
  · fin_cases j
    · exact ⟨hd₀, hmd₀⟩
    · exact ⟨hd₁, hmd₁⟩

end Circuits.RecoveryJoinSplit
