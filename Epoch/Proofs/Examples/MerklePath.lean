import Epoch.Examples.MerklePath
import Epoch.Proofs.Gadgets.Blake3
import Epoch.Proofs.Spec.Blake3
import Epoch.Proofs.Arithmetization.Lowering

/-!
# Soundness of the Merkle path

At every depth `n`, for every chip system `C` the circuit lowers to, and on every root, every
witness that satisfies `C` on the root's public input holds a leaf, position and path whose
Merkle root, as the transaction statement defines it, is that root (`sound`). A public input `C`
accepts is the encoding of the root it states (`encodePublic_rootOf`). At depth 0 the circuit
does not lower, since the leaf's private inputs live in no call, so the theorems say nothing
there.

The proof composes the program's specification from those of its operations and of
`merkleRoot`, then reads the program's handles as the statement's witness.
-/

namespace Examples.MerklePath

open R1CS (ChipSystem PublicInput)
open Arithmetization hiding Value Values CircuitM callTyped composite privateInput privateInputs
  wordOf wordsOf wordOf_constant eval_constant eval_whole wordsOf_of_inputs wordOf_of_input
  bit_of_input wordsOf_outputs InputsAre callTyped_spec composite_spec inputsAre_of_flatten
open Arithmetization.Log Gadgets.Blake3 Transaction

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

theorem wordsOf_nodeKey (env : Env) (l : Nat) :
    wordsOf env (nodeKey l) = Blake3.keyWords (domainKey (nodeDomain l)) := by
  apply Vector.ext; intro k hk
  simp [wordsOf, nodeKey, wordOf_constant]

/-! ## The program -/

/-- **What the program builds.** In every environment its log holds in, the root's bytes are the
Merkle root of the leaf's bytes with the path's, at any position whose bits are the path's. -/
theorem program_builds (n : Nat) :
    Spec (program n) fun h env => ∀ pos : Nat,
      (∀ l (hl : l < n), pos.testBit l = h.path[l].2.term.eval env 0) →
      Blake3.digest (wordsOf env h.root) =
        merkleRoot (Blake3.digest (wordsOf env h.leaf)) pos
          (h.path.toList.map fun layer => Blake3.digest (wordsOf env layer.1)) := by
  unfold program
  exact Spec.seq (Spec.true _) fun leaf => Spec.seq (Spec.true _) fun path =>
    Spec.seq (merkleRoot_spec _ leaf path) fun root => Spec.pure fun env hroot _ _ pos hpos =>
      hroot pos fun l hl => ⟨by simp [wordsOf_nodeKey], hpos l hl⟩

/-! ## Soundness -/

/-- The public values are the root's 8 words, of 32 bits. -/
theorem publics_widths {n : Nat} (h : Handles n) :
    (publics h).map (·.width) = List.replicate 8 32 :=
  List.ext_getElem (by simp [publics]) fun i _ _ => by
    rw [List.getElem_replicate]; simp [publics, Log.Value.width_eq]

theorem publicWords_eq (n : Nat) {C : ChipSystem} (hC : (circuit n).lower = some C) :
    C.publicWords = 8 :=
  (Circuit.lower_publicWords _ hC).trans (by
    show (assembled (program n) publics).1.publicWidths.size = 8
    simp [assembled_publicWidths hC, publics_widths])

/-- **Soundness of the Merkle path, at every depth.** For every chip system `C` the circuit
lowers to, every witness that satisfies `C` on the public input of `root` decodes to a leaf,
position and path whose Merkle root, as the transaction statement defines it, is `root`. -/
theorem sound (n : Nat) (C : ChipSystem) (hC : (circuit n).lower = some C) :
    (reduction n C).Sound (Relation n) := by
  intro root (W : R1CS.Witness C.wordLog) hsat
  refine ⟨extract n C (encodePublic C root) W, rfl, ?_⟩
  obtain ⟨hlog, hpubs⟩ := assemble_sound (program n) publics hC (encodePublic C root) W hsat
  have hpw := publicWords_eq n hC
  -- The environment the witness gives.
  let env := assembledVal (program n) publics
    ⟨vectorBits (circuit n) C W, publicBits C (encodePublic C root)⟩
  rw [← handles_eq] at hpubs
  have hfold := program_builds n {} env hlog
    (posOf (extract n C (encodePublic C root) W).bits.toList) fun l hl => by
      rw [testBit_posOf _ _ (by simpa using hl)]
      simp [extract, env, handles_eq]
  rw [← handles_eq] at hfold
  -- The extracted leaf and siblings are the bytes of the handles' words.
  have hsib : (extract n C (encodePublic C root) W).sib.toList =
      (handles n).path.toList.map fun layer => Blake3.digest (wordsOf env layer.1) :=
    List.ext_getElem (by simp) fun l _ _ => by simp [extract, wordsOf, env]
  -- The root's words are the root's public words.
  have hpub : wordsOf env (handles n).root = Blake3.keyWords root := by
    apply Vector.ext; intro k hk
    have := hpubs k (by simp [publics, hk])
    have he : (publics (handles n))[k]'(by simp [publics, hk]) = (handles n).root[k].term := by
      simp [publics]
    rw [he, (handles n).root[k].width_eq] at this
    simp only [wordsOf, wordOf, Vector.getElem_ofFn]
    refine this.symm.trans ?_
    apply BitVec.eq_of_getLsbD_eq; intro row hrow
    simp [publicBits, hpw, hk, encodePublic, encodeWords, hrow, show row < 64 by omega]
  show merkleRoot (extract n C (encodePublic C root) W).leaf _ _ = root
  rw [hsib, show (extract n C (encodePublic C root) W).leaf =
      Blake3.digest (wordsOf env (handles n).leaf) from rfl, ← hfold, hpub,
    Blake3.digest_keyWords]

/-- **A root has one public input.** Every public input on which a chip system the circuit
lowers to is satisfiable is the encoding of the root it states. -/
theorem encodePublic_rootOf (n : Nat) (C : ChipSystem) (hC : (circuit n).lower = some C)
    (pub : PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (rootOf C pub) = pub := by
  rw [encodePublic, rootOf, Blake3.keyWords_digest]
  exact Circuit.encodeWords_decodeWords _ hC
    (by show (assembled (program n) publics).1.publicWidths.toList = _
        simp [assembled_publicWidths hC, publics_widths]) pub W hsat

/-- The statement's note commitment tree has depth 32. -/
theorem sound_depth32 (C : ChipSystem) (hC : (circuit 32).lower = some C) :
    (reduction 32 C).Sound (Relation 32) :=
  sound 32 C hC

end Examples.MerklePath
