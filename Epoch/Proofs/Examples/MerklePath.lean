import Epoch.Examples.MerklePath
import Epoch.Proofs.Gadgets.Blake3
import Epoch.Proofs.Spec.Blake3
import Epoch.Proofs.Arithmetization.Lowering

/-!
# Soundness of the Merkle path

At every depth `n`, for every chip system `C` the statement lowers to, and on every root, every
witness that satisfies `C` on the root's public input holds a leaf, position and path whose
Merkle root, as the transaction statement defines it, is that root (`sound`). A public input `C`
accepts is the encoding of the root it states (`encodePublic_rootOf`). At depth 0 the statement
does not lower, since the leaf's private inputs live in no call, so the theorems say nothing
there.

The proof composes the program's specification from those of its operations and of
`merkleRoot`, then reads the program's handles as the statement's witness.
-/

namespace Examples.MerklePath

open R1CS (ChipSystem PublicInput)
open Arithmetization Gadgets.Blake3 Transaction

theorem testBit_posOf : ∀ (bs : List Bool) (l : Nat) (h : l < bs.length),
    (posOf bs).testBit l = bs[l] := by
  intro bs
  induction bs with
  | nil => intro l h; simp at h
  | cons b bs ih =>
    intro l h
    cases l with
    | zero => cases b <;> simp [posOf, Nat.testBit_zero]
    | succ l =>
      rw [Nat.testBit_succ, show (posOf (b :: bs)) / 2 = posOf bs by
        cases b <;> simp [posOf] <;> omega]
      exact ih l (by simpa using h)

theorem wordsOf_nodeKey (F : StatementBuilder) (e : Assignment) (l : Nat) :
    wordsOf F e (nodeKey l) = Blake3.keyWords (domainKey (nodeDomain l)) := by
  apply Vector.ext; intro k hk
  simp [wordsOf, nodeKey, wordOf_constant]

theorem toList_bytesOfWords (ws : Vector Blake3.Word 8) :
    (bytesOfWords ws).toList = Blake3.digestBytes ws := by
  apply List.ext_getElem (by simp [Blake3.length_digestBytes]); intro i h₁ h₂
  simp [bytesOfWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-! ## The program -/

/-- One layer's private inputs keep the frame. -/
theorem layerInputs_spec (regions : List (Nat × Chip)) (P : Array Nat) :
    StatementSpec (Frame regions P) layerInputs (fun _ _ t => Frame regions P t)
      (fun _ _ _ => True) := by
  refine Logic.Spec.intro fun s wf hF => ?_
  unfold layerInputs
  refine Logic.step (privateInputs_spec regions P 32 8) wf hF fun _ t wf _ ⟨hF, _⟩ => ?_
  refine Logic.step (privateInputs_spec regions P 1 1) wf hF fun _ t wf _ ⟨hF, _⟩ => ?_
  exact Logic.done wf hF fun _ _ _ _ _ _ => trivial

/-- **What the program builds.** From a statement whose compression region is `blake3` and whose
public values have widths `P`, the program adds the root's 8 public values, of 32 bits, and in
every statement it grows into, their bytes are the Merkle root of the leaf's bytes with the
path's, at any position whose bits are the path's. -/
theorem body_spec (n blake3 : Nat) (P : Array Nat) :
    StatementSpec (Frame [(blake3, compressionChip)] P) (body n blake3)
      (fun _ h t => Frame [(blake3, compressionChip)] (P ++ Array.replicate 8 32) t ∧
        ∀ k : Fin 8, h.root[k].id = P.size + k)
      (fun h F e => ∀ pos : Nat,
        (∀ l (hl : l < n), pos.testBit l = F.eval e h.path[l].2.expr 0) →
        Blake3.digestBytes (publicWordsOf e h.root) =
          merkleRoot (Blake3.digestBytes (wordsOf F e h.leaf)) pos
            (h.path.toList.map fun layer => Blake3.digestBytes (wordsOf F e layer.1))) := by
  refine Logic.Spec.intro fun s wf hF => ?_
  unfold body
  refine Logic.step (privateInputs_spec _ P 32 8) wf hF fun leaf t wf _ ⟨hF, _⟩ => ?_
  refine Logic.step (Logic.ofFnM (fun _ => Frame [(blake3, compressionChip)] P)
    fun _ => layerInputs_spec [(blake3, compressionChip)] P) wf hF
    fun path t wf _ hF => ?_
  refine Logic.step (merkleRoot_spec blake3 (List.mem_singleton_self _) P _ leaf path) wf hF
    fun root t wf _ hF => ?_
  refine Logic.step (publicOutput_spec _ P (by decide) root) wf hF
    fun ids t wf _ hR => ?_
  refine Logic.done wf hR ?_
  intro_facts F e _ _ _ _ hroot hpub pos hpos
  rw [hpub, hroot pos fun l hl => ⟨by simp [wordsOf_nodeKey], hpos l hl⟩]

/-- The statement after the compression region. -/
def afterNew : StatementBuilder := (Gadgets.Blake3.new.run {}).2

theorem afterNew_frame : Frame [(0, compressionChip)] #[] afterNew :=
  ⟨fun _ h => (List.mem_singleton.mp h) ▸ ⟨by decide, rfl⟩, rfl⟩

theorem afterNew_wf : afterNew.WF :=
  (addRegion_spec (fun _ => True) "blake3 compression" compressionChip {}
    (fun _ h => absurd h (by simp)) trivial).1

theorem run_program (n : Nat) : (body n 0).run afterNew = (program n).run {} := rfl

/-! ## Soundness -/

/-- The program's facts, in the statement it builds. -/
theorem program_spec (n : Nat) :
    (∀ k : Fin 8, (handles n).root[k].id = k) ∧
      (built n).publicWidths = Array.replicate 8 32 ∧
      ∀ e, (built n).Holds e → ∀ pos : Nat,
        (∀ l (hl : l < n),
          pos.testBit l = (built n).eval e (handles n).path[l].2.expr 0) →
        Blake3.digestBytes (publicWordsOf e (handles n).root) =
          merkleRoot (Blake3.digestBytes (wordsOf (built n) e (handles n).leaf)) pos
            ((handles n).path.toList.map fun layer =>
              Blake3.digestBytes (wordsOf (built n) e layer.1)) := by
  obtain ⟨-, -, ⟨hF, hroot⟩, sem⟩ := body_spec n 0 #[] afterNew afterNew_wf afterNew_frame
  rw [run_program] at hF hroot sem
  rw [← handles_eq] at hroot sem
  rw [← built_eq] at hF sem
  refine ⟨fun k => by simpa using hroot k, by simpa using hF.2,
    fun e hH pos hpos => sem (built n) e (StatementBuilder.Grows.refl _) hH pos hpos⟩

theorem publicWords_eq (n : Nat) {C : ChipSystem} (hC : (statement n).lower = some C) :
    C.publicWords = 8 :=
  (Statement.lower_publicWords _ hC).trans (by
    show (built n).publicWidths.size = 8
    simp [(program_spec n).2.1])

/-- **Soundness of the Merkle path, at every depth.** For every chip system `C` the statement
lowers to, every witness that satisfies `C` on the public input of `root` decodes to a leaf,
position and path whose Merkle root, as the transaction statement defines it, is `root`. -/
theorem sound (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C) :
    (reduction n C).Sound (Relation n) := by
  intro root (W : R1CS.Witness C.wordLog) hsat
  refine ⟨extract n C (encodePublic C root) W, rfl, ?_⟩
  obtain ⟨hchips, hcopies, -⟩ := Statement.lower_sound _ hC (encodePublic C root) W hsat
  have hpw := publicWords_eq n hC
  -- The assignment the witness gives.
  let e : Assignment := ⟨vectorBits (statement n) C W, publicBits C (encodePublic C root)⟩
  have hfold := (program_spec n).2.2 e ⟨hchips, hcopies⟩
    (posOf (extract n C (encodePublic C root) W).bits.toList) fun l hl => by
      rw [testBit_posOf _ _ (by simpa using hl)]
      simp [extract, e]
  -- The extracted leaf and siblings are the bytes of the handles' words.
  have hleaf : (extract n C (encodePublic C root) W).leaf.toList =
      Blake3.digestBytes (wordsOf (built n) e (handles n).leaf) :=
    toList_bytesOfWords _
  have hsib : (extract n C (encodePublic C root) W).sib.toList.map (·.toList) =
      (handles n).path.toList.map fun layer => Blake3.digestBytes (wordsOf (built n) e layer.1) :=
    List.ext_getElem (by simp) fun l _ _ => by simp [extract, toList_bytesOfWords, wordsOf, e]
  -- The root's public words are the root's words.
  have hpub : publicWordsOf e (handles n).root = Blake3.keyWords root.toList := by
    apply Vector.ext; intro k hk
    have hid : (handles n).root[k].id = k := by simpa using (program_spec n).1 ⟨k, hk⟩
    apply BitVec.eq_of_getLsbD_eq; intro row hrow
    simp [e, hid, publicBits, hpw, hk, encodePublic, encodeWords, hrow, show row < 64 by omega]
  show merkleRoot (extract n C (encodePublic C root) W).leaf.toList _ _ = root.toList
  rw [hleaf, hsib, ← hfold, hpub, Blake3.digestBytes_keyWords (by simp)]

/-- **A root has one public input.** Every public input on which a chip system the statement
lowers to is satisfiable is the encoding of the root it states. -/
theorem encodePublic_rootOf (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C)
    (pub : PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (rootOf C pub) = pub := by
  rw [encodePublic, rootOf, toList_bytesOfWords, Blake3.keyWords_digestBytes]
  exact Statement.encodeWords_decodeWords _ hC
    (by show (built n).publicWidths.toList = _; simp [(program_spec n).2.1]) pub W hsat

/-- The statement's note commitment tree has depth 32. -/
theorem sound_depth32 (C : ChipSystem) (hC : (statement 32).lower = some C) :
    (reduction 32 C).Sound (Relation 32) :=
  sound 32 C hC

end Examples.MerklePath
