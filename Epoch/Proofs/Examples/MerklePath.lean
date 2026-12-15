import Epoch.Examples.MerklePath
import Epoch.Proofs.Gadgets.Blake3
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
    wordsOf F e (nodeKey l) = domainKey (nodeDomain l) := by
  apply Vector.ext; intro k hk
  simp [wordsOf, nodeKey, wordOf_constant]

/-! ## The program -/

/-- One layer's private inputs keep the frame. -/
theorem layerInputs_spec (regions : List (Nat × Chip)) (P : Array Nat) :
    StatementSpec (Frame regions P) layerInputs (fun _ _ t => Frame regions P t)
      (fun _ _ _ => True) := by
  refine Logic.Spec.intro fun s wf hF => ?_
  unfold layerInputs
  refine Logic.step (privateInputs_spec _ 32 8) wf hF fun _ t wf g ⟨_, _, hp⟩ => ?_
  have hF := hF.grow g hp
  refine Logic.step (privateInputs_spec (fun _ => True) 1 1) wf trivial
    fun _ t wf g ⟨_, _, hp⟩ => ?_
  exact Logic.done wf (hF.grow g hp) fun _ _ _ _ _ _ => trivial

/-- **What the program builds.** From a statement whose compression region is `blake3` and whose
public values have widths `P`, the program adds the root's 8 public values, of 32 bits, and in
every statement it grows into, each holds its word of the Merkle root of the leaf's words with
the path's, at any position whose bits are the path's. -/
theorem body_spec (n blake3 : Nat) (P : Array Nat) :
    StatementSpec (Frame [(blake3, compressionChip)] P) (body n blake3)
      (fun _ h t => h.root = (List.range 8).map (P.size + ·) ∧
        t.publicWidths.toList = P.toList ++ List.replicate 8 32)
      (fun h F e => ∀ pos : Nat,
        (∀ l (hl : l < n), pos.testBit l = F.eval e h.path[l].2.expr 0) →
        ∀ k : Fin 8, ∀ row < 32, e.pubBits (h.root.getD k 0) row =
          (merkleRoot (wordsOf F e h.leaf) pos
            (h.path.toList.map fun layer => wordsOf F e layer.1))[k].getLsbD row) := by
  refine Logic.Spec.intro fun s wf hF => ?_
  unfold body
  refine Logic.step (privateInputs_spec _ 32 8) wf hF fun leaf t wf g ⟨_, _, hp⟩ => ?_
  have hF := hF.grow g hp
  refine Logic.step (Logic.ofFnM (fun _ => Frame [(blake3, compressionChip)] P)
    fun _ => layerInputs_spec [(blake3, compressionChip)] P) wf hF
    fun path t wf _ hF => ?_
  refine Logic.step (merkleRoot_spec blake3 (List.mem_singleton_self _) P _ leaf path) wf hF
    fun root t wf _ hF => ?_
  refine Logic.step (publicOutput_spec (fun _ => True) root.toList) wf trivial
    fun ids t wf _ ⟨hids, hp, _, _⟩ => ?_
  refine Logic.done wf ⟨by rw [hids, hF.2]; simp, by rw [hp, hF.2]; simp⟩ ?_
  intro_facts F e _ _ _ _ hroot hpub pos hpos k row hrow
  have hk : k.val < ids.length := by rw [hids]; simp
  have hr := hroot pos fun l hl => ⟨by simp [wordsOf_nodeKey], hpos l hl⟩
  have hp := hpub k hk (by simp) row (by omega) hrow
  rw [← hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hp]
  simp [wordsOf, wordOf, hrow]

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
    (handles n).root = List.range 8 ∧ (built n).publicWidths.toList = List.replicate 8 32 ∧
      ∀ e, (built n).Holds e → ∀ pos : Nat,
        (∀ l (hl : l < n),
          pos.testBit l = (built n).eval e (handles n).path[l].2.expr 0) →
        ∀ k : Fin 8, ∀ row < 32, e.pubBits k row =
          (merkleRoot (wordsOf (built n) e (handles n).leaf) pos
            ((handles n).path.toList.map fun layer =>
              wordsOf (built n) e layer.1))[k].getLsbD row := by
  obtain ⟨-, -, ⟨hroot, hwidths⟩, sem⟩ := body_spec n 0 #[] afterNew afterNew_wf afterNew_frame
  rw [run_program] at hroot hwidths sem
  rw [← handles_eq] at hroot sem
  rw [← built_eq] at hwidths sem
  have hroot' : (handles n).root = List.range 8 := by rw [hroot]; simp
  refine ⟨hroot', by simpa using hwidths, fun e hH pos hpos k row hrow => ?_⟩
  have := sem (built n) e (StatementBuilder.Grows.refl _) hH pos hpos k row hrow
  rwa [hroot', List.getD_eq_getElem?_getD, List.getElem?_range k.isLt, Option.getD_some] at this

theorem publicWords_eq (n : Nat) {C : ChipSystem} (hC : (statement n).lower = some C) :
    C.publicWords = 8 :=
  (Statement.lower_publicWords _ hC).trans (by
    show (built n).publicWidths.size = 8
    simpa using congrArg List.length (program_spec n).2.1)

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
  -- The extracted leaf and siblings are the handles' words.
  have hsib : (extract n C (encodePublic C root) W).sib.toList =
      (handles n).path.toList.map fun layer => wordsOf (built n) e layer.1 :=
    List.ext_getElem (by simp) fun l _ _ => by simp [extract, wordsOf, e]
  show Transaction.merkleRoot (extract n C (encodePublic C root) W).leaf _ _ = root
  rw [hsib]
  apply Vector.ext; intro k hk
  apply BitVec.eq_of_getLsbD_eq; intro row hrow
  have hk' := hfold ⟨k, hk⟩ row hrow
  simp only [Fin.getElem_fin] at hk'
  rw [show (extract n C (encodePublic C root) W).leaf = wordsOf (built n) e (handles n).leaf
    from rfl, ← hk']
  simp [e, publicBits, hpw, hk, encodePublic, encodeWords, hrow, show row < 64 by omega]

/-- **A root has one public input.** Every public input on which a chip system the statement
lowers to is satisfiable is the encoding of the root it states. -/
theorem encodePublic_rootOf (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C)
    (pub : PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (rootOf C pub) = pub :=
  Statement.encodeWords_decodeWords _ hC (program_spec n).2.1 pub W hsat

/-- The statement's note commitment tree has depth 32. -/
theorem sound_depth32 (C : ChipSystem) (hC : (statement 32).lower = some C) :
    (reduction 32 C).Sound (Relation 32) :=
  sound 32 C hC

end Examples.MerklePath
