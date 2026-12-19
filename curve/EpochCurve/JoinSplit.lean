import EpochCurve.FixedBase
import EpochCurve.FieldChecks
import EpochCurve.Poseidon
import EpochCurve.ScalarMultiplication
import EpochCurve.CurvePoint
import Epoch.Gadgets.JoinSplit
import Epoch.Proofs.Gadgets.JoinSplit
import Epoch.Proofs.Gadgets.Balance
import Epoch.Proofs.Gadgets.Membership
import Epoch.Spec.RecoveryJoinSplit

/-!
# The Recovery JoinSplit's parts are the specification's

Each of the circuit programs of `Gadgets.JoinSplit` is sound against the relation of
`RecoveryJoinSplit` it stands for, for parameters whose points are on the curve (`OnCurve`) and
tables and hashes that are those parameters' (`TablesFor`).
-/

namespace Gadgets.JoinSplit

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Blake2b
  Gadgets.ExpandSeed Gadgets.PointEncoding Gadgets.FixedBase Gadgets.FieldChecks
  Gadgets.CompleteAddition Gadgets.Membership Gadgets.ScalarMultiplication Pallas
  Pallas.Addition
open RecoveryJoinSplit (Parameters sinsemillaHash bits scalar extract expandSeed littleEndian)

/-! ## Parameters -/

/-- The parameters' points are points of the curve. -/
structure OnCurve (p : Parameters) : Prop where
  spendGenerator     : p.spendGenerator.onCurve
  nullifierGenerator : p.nullifierGenerator.onCurve
  ivkBlinder         : p.ivkBlinder.onCurve
  noteBlinder        : p.noteBlinder.onCurve
  qIvk               : p.qIvk.onCurve
  qNote              : p.qNote.onCurve
  sinsemilla         : ∀ m, (p.sinsemilla m).onCurve

/-- A Sinsemilla hash's point is a point of the curve. -/
theorem sinsemillaHash_onCurve {p : Parameters} (hp : OnCurve p) {Q : Point} (hQ : Q.onCurve)
    (message : List Bool) : (sinsemillaHash p Q message).onCurve := by
  unfold sinsemillaHash sinsemillaPoint
  generalize RecoveryJoinSplit.digits message = digits
  induction digits generalizing Q with
  | nil => exact hQ
  | cons d digits ih =>
    exact ih (Group.add_onCurve _ _ (Group.add_onCurve _ _ hQ (hp.sinsemilla d)) hQ)

/-- The circuit's tables and hashes are the parameters': each window table is its point's, and
each hash gives the Sinsemilla hash of its message, which is defined step by step. -/
structure TablesFor (T : Tables) (p : Parameters) : Prop where
  spend       : TablesOf T.spend p.spendGenerator
  nullifier   : TablesOf T.nullifier p.nullifierGenerator
  ivkBlinder  : TablesOf T.ivkBlinder p.ivkBlinder
  noteBlinder : TablesOf T.noteBlinder p.noteBlinder
  ivkHash     : ∀ ak nk : FieldValue, Spec (T.ivkHash ak nk) (fun r env =>
    ∀ a b : Base, ak.value env = a.val → nk.value env = b.val →
      Encodes env r (sinsemillaHash p p.qIvk (bits a.val 255 ++ bits b.val 255)) ∧
      (RecoveryJoinSplit.Sequential.hash p p.qIvk
        (bits a.val 255 ++ bits b.val 255)).isSome)
  noteHash    : ∀ (fields : List Part) (rho psi : FieldValue),
    Spec (T.noteHash fields rho psi) (fun r env =>
      ∀ (bytes : List (BitVec 8)) (a b : Base), HoldsBytes env fields bytes →
        bytes.length = 72 → rho.value env = a.val → psi.value env = b.val →
        Encodes env r (sinsemillaHash p p.qNote
          (bits (RecoveryJoinSplit.ofLittleEndian bytes) 576 ++ bits a.val 255 ++
            bits b.val 255)) ∧
        (RecoveryJoinSplit.Sequential.hash p p.qNote
          (bits (RecoveryJoinSplit.ofLittleEndian bytes) 576 ++ bits a.val 255 ++
            bits b.val 255)).isSome)

/-! ## Points and their values -/

/-- A point's `x` is its first coordinate. -/
theorem extract_val (P : Point) : (extract P).val = (coordinates P).1.val := by
  cases P <;> rfl

/-- The `x` of a value that holds a point is the point's `x`. -/
theorem Encodes.x {env : Env} {point : PointValue} {P : Point} (h : Encodes env point P) :
    point.x.value env = (extract P).val := h.1.trans (extract_val P).symm

/-- A value that holds a point with a `y` that is not zero does not hold the point at
infinity. -/
theorem Encodes.ne_identity {env : Env} {point : PointValue} {P : Point}
    (h : Encodes env point P) (hy : point.y.value env ≠ 0) : P ≠ .identity := by
  rintro rfl
  exact hy (h.2.trans ZMod.val_zero)

/-! ## Keys -/

-- The specification's hashes and multiples stay names: nothing here computes them.
attribute [local irreducible] RecoveryJoinSplit.expandSeed Pallas.Point.multiple
  RecoveryJoinSplit.sinsemillaHash RecoveryJoinSplit.Sequential.hash Pallas.Point.add

/-- What the keys' program says of what it returns: they are the specification's keys of the
spending key's bytes, they are valid, and the hash of the viewing key is defined. -/
def KeysHold (p : Parameters) (env : Env) (sk : Vector (Value 64) 4) (r : KeyValues) : Prop :=
  let k := RecoveryJoinSplit.keys p (wordBytes (wordsOf env sk))
  k.valid ∧ Encodes env r.ak k.authorizationPoint ∧ r.nk.value env = k.nk.val ∧
    r.externalIvk.value env = k.externalIvk.val ∧ r.internalIvk.value env = k.internalIvk.val ∧
    (RecoveryJoinSplit.Sequential.hash p p.qIvk
      (bits (extract k.authorizationPoint).val 255 ++ bits k.nk.val 255)).isSome

/-- **The keys are the specification's.** -/
theorem keys_sound {T : Tables} {p : Parameters} (hp : OnCurve p) (hT : TablesFor T p)
    (sk : Vector (Value 64) 4) : Spec (keys T sk) (fun r env => KeysHold p env sk r) := by
  unfold keys
  refine composite_spec ?_
  refine Spec.seq (spendAuthorizingKey_spec sk) fun ask => ?_
  refine Spec.seq (fixedMultiply_sound hp.spendGenerator hT.spend ask) fun ak => ?_
  refine Spec.seq (assertNonzero_spec ak.y) fun _ => ?_
  refine Spec.seq (nullifierKey_spec sk) fun nk => ?_
  refine Spec.seq (externalRivk_spec sk) fun external => ?_
  refine Spec.seq (internalRivk_spec external ak.x nk) fun internal => ?_
  refine Spec.seq (hT.ivkHash ak.x nk) fun hash => ?_
  refine Spec.seq (fixedMultiply_sound hp.ivkBlinder hT.ivkBlinder external) fun eb => ?_
  refine Spec.seq (completeAdd_sound hash eb) fun externalPoint => ?_
  refine Spec.seq (fixedMultiply_sound hp.ivkBlinder hT.ivkBlinder internal) fun ib => ?_
  refine Spec.seq (completeAdd_sound hash ib) fun internalPoint => ?_
  refine Spec.seq (assertNonzero_spec externalPoint.x) fun _ => ?_
  refine Spec.seq (assertNonzero_spec internalPoint.x) fun _ => ?_
  refine Spec.pure fun env hinternalNonzero hexternalNonzero hinternalPoint hib hexternalPoint
    heb hhash hinternal hexternal hnk hakNonzero hak hask => ?_
  rw [hask.2] at hak
  rw [hexternal.2] at heb
  rw [hinternal.2, hexternal.2, Encodes.x hak, hnk.2] at hib
  obtain ⟨hhashPoint, hdefined⟩ := hhash _ _ (Encodes.x hak) hnk.2
  have hhashCurve := sinsemillaHash_onCurve hp hp.qIvk
    (bits (extract (p.spendGenerator.multiple (scalar (expandSeed (wordBytes (wordsOf env sk))
      0x06)))).val 255 ++ bits (field (expandSeed (wordBytes (wordsOf env sk)) 0x07)).val 255)
  have hext := hexternalPoint _ _ hhashCurve (multiple_onCurve hp.ivkBlinder _) hhashPoint heb
  have hint := hinternalPoint _ _ hhashCurve (multiple_onCurve hp.ivkBlinder _) hhashPoint hib
  have hexternalIvk := Encodes.x hext
  have hinternalIvk := Encodes.x hint
  rw [hexternalIvk] at hexternalNonzero
  rw [hinternalIvk] at hinternalNonzero
  unfold KeysHold RecoveryJoinSplit.keys
  exact ⟨⟨Encodes.ne_identity hak hakNonzero, hexternalNonzero, hinternalNonzero⟩, hak, hnk.2,
    hexternalIvk, hinternalIvk, hdefined⟩

/-! ## A note's commitment -/

/-- A point's bytes are the little-endian bytes of its `x` with the parity of its `y`. -/
theorem encode_eq (P : Point) : RecoveryJoinSplit.encode P =
    littleEndian 32 ((coordinates P).1.val + 2 ^ 255 * ((coordinates P).2.val % 2)) := by
  cases P <;> rfl

/-- **A point's parts hold the specification's bytes of the point.** -/
theorem holdsBytes_encode {env : Env} {point : PointValue} {P : Point}
    (h : Encodes env point P) :
    HoldsBytes env (pointParts point) (RecoveryJoinSplit.encode P).toList := by
  have hbytes := holdsBytes_pointParts env point
  rw [h.1, h.2] at hbytes
  rw [encode_eq]
  exact hbytes

/-- **A note's commitment is the specification's.** For a note whose values hold an opening, a
transmission key and a `rho`: the program returns the specification's commitment and `psi`, and
the commitment's hash is defined. -/
theorem noteCommitment_sound {T : Tables} {p : Parameters} (hp : OnCurve p)
    (hT : TablesFor T p) (gd pk : PointValue) (value : Value 64) (seed : Vector (Value 64) 4)
    (rho : FieldValue) :
    Spec (noteCommitment T gd pk value seed rho) (fun r env =>
      ∀ (o : RecoveryJoinSplit.Opening) (P : Point) (a : Base), Encodes env gd o.gd →
        Encodes env pk P → wordBytes (wordsOf env seed) = o.seed → wordOf env value = o.value →
        rho.value env = a.val →
          Encodes env r.1 (RecoveryJoinSplit.openNote p o P a).1 ∧
          r.2.value env = (RecoveryJoinSplit.openNote p o P a).2.val ∧
          (RecoveryJoinSplit.Sequential.hash p p.qNote
            (RecoveryJoinSplit.noteBits o P a)).isSome) := by
  unfold noteCommitment
  dsimp only
  refine Spec.seq (notePsi_spec seed rho) fun psi => ?_
  refine Spec.seq (noteRandomness_spec seed (noteFields gd pk value) rho psi) fun randomness => ?_
  refine Spec.seq (hT.noteHash (noteFields gd pk value) rho psi) fun hash => ?_
  refine Spec.seq (fixedMultiply_sound hp.noteBlinder hT.noteBlinder randomness) fun blind => ?_
  refine Spec.seq (completeAdd_sound hash blind) fun commitment => ?_
  refine Spec.pure fun env hcommitment hblind hhash hrandomness hpsi o P a hgd hpk hseed hvalue
    hrho => ?_
  have hfields : HoldsBytes env (noteFields gd pk value) (RecoveryJoinSplit.noteFields o P) := by
    have hword := holdsBytes_value env value
    rw [hvalue] at hword
    exact ((holdsBytes_encode hgd).append (holdsBytes_encode hpk)).append hword
  have hlength : (RecoveryJoinSplit.noteFields o P).length = 72 := by
    simp [RecoveryJoinSplit.noteFields]
  have hpsiValue := hpsi o a hseed hrho
  obtain ⟨hhashPoint, hdefined⟩ := hhash _ a _ hfields hlength hrho hpsiValue
  rw [hrandomness _ hfields, hseed, hrho, hpsiValue] at hblind
  have hsum := hcommitment _ _ (sinsemillaHash_onCurve hp hp.qNote _)
    (multiple_onCurve hp.noteBlinder _) hhashPoint hblind
  unfold RecoveryJoinSplit.openNote RecoveryJoinSplit.noteBits
  exact ⟨hsum, hpsiValue, hdefined⟩

/-! ## A spent note -/

attribute [local irreducible] RecoveryJoinSplit.membershipRoot _root_.Poseidon.hash
  RecoveryJoinSplit.openNote

/-- A base field element is its own scalar: the base field's prime is below the group's
order. -/
theorem scalar_val (b : Base) : scalar b.val = b.val :=
  Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))

/-- A note's commitment is a point of the curve. -/
theorem openNote_onCurve {p : Parameters} (hp : OnCurve p) (o : RecoveryJoinSplit.Opening)
    (P : Point) (a : Base) : (RecoveryJoinSplit.openNote p o P a).1.onCurve := by
  unfold RecoveryJoinSplit.openNote
  exact Group.add_onCurve _ _ (sinsemillaHash_onCurve hp hp.qNote _)
    (multiple_onCurve hp.noteBlinder _)

/-- The position the 32 one-bit values hold. -/
def positionOf (env : Env) (position : Vector (Value 1) 32) : BitVec 32 :=
  toWord 32 fun l => if h : l < 32 then position[l].term.eval env 0 else false

/-- The spent note that a program's values hold, with `gd` the point `P` and `rho` the field
element `a`. -/
def inputOf (env : Env) (note : SpentNote) (P : Point) (a : Base) : RecoveryJoinSplit.Input where
  gd := P
  seed := wordBytes (wordsOf env note.seed)
  value := wordOf env note.value
  internal := (wordOf env note.internal).getLsbD 0
  rho := a
  position := positionOf env note.position
  siblings := fun i => Blake3.digest (wordsOf env note.siblings[i])

/-- **A spent note is the specification's.** With keys that hold the specification's: the
values hold an input whose `gd` is a point of the curve, not the point at infinity; the result
is its nullifier; it is in the tree under the anchor unless its value is zero; and its
commitment's hash is defined. -/
theorem spend_sound {T : Tables} {p : Parameters} (hp : OnCurve p) (hT : TablesFor T p)
    (k : KeyValues) (note : SpentNote) (anchor : Vector (Value 32) 8) :
    Spec (spend T k note anchor) (fun nullifier env => ∀ K : RecoveryJoinSplit.Keys,
      k.nk.value env = K.nk.val → k.externalIvk.value env = K.externalIvk.val →
      k.internalIvk.value env = K.internalIvk.val →
        ∃ (P : Point) (a : Base), (inputOf env note P a).toOpening.valid ∧
          nullifier.value env =
            (RecoveryJoinSplit.openInput p K (inputOf env note P a).toInputNote).nf.val ∧
          ((inputOf env note P a).value = 0 ∨
            RecoveryJoinSplit.membershipRoot
              (RecoveryJoinSplit.openInput p K (inputOf env note P a).toInputNote).cmx a
              (inputOf env note P a).position (inputOf env note P a).siblings =
                Blake3.digest (wordsOf env anchor)) ∧
          (RecoveryJoinSplit.Sequential.hash p p.qNote
            (RecoveryJoinSplit.noteBits (inputOf env note P a).toOpening
              (P.multiple (scalar (K.ivk (inputOf env note P a).toInputNote).val)) a)).isSome) := by
  unfold spend
  refine composite_spec ?_
  refine Spec.seq (assertCanonical_spec note.rho) fun _ => ?_
  refine Spec.seq (selectField_spec note.internal k.internalIvk k.externalIvk) fun ivk => ?_
  refine Spec.seq (scalarMultiply_multiple note.gd ivk) fun pk => ?_
  refine Spec.seq (noteCommitment_sound hp hT note.gd pk note.value note.seed note.rho)
    fun opened => ?_
  refine Spec.seq (Gadgets.Poseidon.hash_sound k.nk note.rho) fun hashed => ?_
  refine Spec.seq (addFields_spec hashed opened.2) fun scalarValue => ?_
  refine Spec.seq (fixedMultiply_sound hp.nullifierGenerator hT.nullifier scalarValue)
    fun blind => ?_
  refine Spec.seq (completeAdd_sound opened.1 blind) fun nullifierPoint => ?_
  refine Spec.seq (membership_spec opened.1.x note.rho note.value note.position note.siblings
    anchor) fun _ => ?_
  refine Spec.pure fun env hmember hnullifier hblind hsum hposeidon hopened
    ⟨P, hP, hfinite, hgd, hpk⟩ hivk hcanonical K hnk hexternal hinternal => ?_
  have hprime : prime = baseModulus := rfl
  rw [hprime] at hcanonical hsum
  refine ⟨P, ⟨note.rho.value env, hcanonical⟩, ⟨hP, hfinite⟩, ?_⟩
  have hivkValue : ivk.value env =
      (K.ivk (inputOf env note P ⟨note.rho.value env, hcanonical⟩).toInputNote).val := by
    rw [hivk]
    show _ = (if (wordOf env note.internal).getLsbD 0 = true then K.internalIvk
      else K.externalIvk).val
    split
    · exact hinternal
    · exact hexternal
  rw [hivkValue, ← scalar_val] at hpk
  obtain ⟨hcommitment, hpsi, hdefined⟩ := hopened
    (inputOf env note P ⟨note.rho.value env, hcanonical⟩).toOpening _
    ⟨note.rho.value env, hcanonical⟩ hgd hpk rfl rfl rfl
  have hhashed := hposeidon K.nk ⟨note.rho.value env, hcanonical⟩ hnk rfl
  have hscalar := hsum (by rw [hhashed]; exact Fin.isLt _) (by rw [hpsi]; exact Fin.isLt _)
  rw [hhashed, hpsi, ← Fin.val_add, ← scalar_val] at hscalar
  rw [hscalar] at hblind
  have hpoint := hnullifier _ _ (openNote_onCurve hp _ _ _)
    (multiple_onCurve hp.nullifierGenerator _) hcommitment hblind
  refine ⟨?_, ?_, hdefined⟩
  · unfold RecoveryJoinSplit.openInput
    exact Encodes.x hpoint
  · have hposition : ∀ level : Fin 32,
        (positionOf env note.position).getLsbD level.val =
          note.position[level].term.eval env 0 := fun level => by
      simp [positionOf, level.isLt]
    have := hmember (extract (RecoveryJoinSplit.openNote p
        (inputOf env note P ⟨note.rho.value env, hcanonical⟩).toOpening
        (P.multiple (scalar (K.ivk
          (inputOf env note P ⟨note.rho.value env, hcanonical⟩).toInputNote).val))
        ⟨note.rho.value env, hcanonical⟩).1)
      ⟨note.rho.value env, hcanonical⟩ (positionOf env note.position) (Encodes.x hcommitment)
      rfl hposition
    unfold RecoveryJoinSplit.openInput
    exact this

/-! ## A new note -/

/-- The new note that a program's values hold, with `gd` the point `G` and `pk` the point
`P`. -/
def outputOf (env : Env) (note : MadeNote) (G P : Point) : RecoveryJoinSplit.Output where
  gd := G
  seed := wordBytes (wordsOf env note.seed)
  value := wordOf env note.value
  pk := P

/-- **A new note is the specification's.** With `rho` a field element: the values hold an
output whose `gd` is a point of the curve, not the point at infinity, and whose `pk` is a point
of the curve or the point at infinity; the result is the `x` of its commitment; and the
commitment's hash is defined. -/
theorem output_sound {T : Tables} {p : Parameters} (hp : OnCurve p) (hT : TablesFor T p)
    (note : MadeNote) (rho : FieldValue) :
    Spec (output T note rho) (fun commitmentX env => ∀ a : Base, rho.value env = a.val →
      ∃ G P : Point, (outputOf env note G P).toOpening.valid ∧ P.onCurve ∧
        commitmentX.value env =
          (RecoveryJoinSplit.outputCommitment p (outputOf env note G P) a).val ∧
        (RecoveryJoinSplit.Sequential.hash p p.qNote
          (RecoveryJoinSplit.noteBits (outputOf env note G P).toOpening P a)).isSome) := by
  unfold output
  refine composite_spec ?_
  refine Spec.seq (CurvePoint.checkPoint_sound note.gd) fun _ => ?_
  refine Spec.seq (checkPointOrInfinity_sound note.pk) fun _ => ?_
  refine Spec.seq (noteCommitment_sound hp hT note.gd note.pk note.value note.seed rho)
    fun opened => ?_
  refine Spec.pure fun env hopened ⟨P, hP, hpk⟩ ⟨x, y, hG, hgd, _, _⟩ a hrho => ?_
  obtain ⟨hcommitment, -, hdefined⟩ := hopened (outputOf env note (.affine x y) P).toOpening P a
    hgd hpk rfl rfl hrho
  refine ⟨.affine x y, P, ⟨hG, fun h => by cases h⟩, hP, ?_, hdefined⟩
  unfold RecoveryJoinSplit.outputCommitment
  exact Encodes.x hcommitment

end Gadgets.JoinSplit
