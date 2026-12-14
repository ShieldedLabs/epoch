import Epoch.Examples.MerklePath
import Epoch.Proofs.Gadgets.Blake3
import Epoch.Proofs.Arithmetization.Lowering

/-!
# Soundness of the Merkle path

At every depth `n`, for every chip system `C` the statement lowers to, and on every root, every
witness that satisfies `C` on the root's public input holds a leaf, position and path whose
Merkle root, as the transaction statement defines it, is that root (`sound`). A public input `C`
accepts is the encoding of the root it states (`encodePublic_rootOf`).

The proof composes the program's specification from those of its operations and of
`merkleRoot`, then reads the program's handles as the statement's witness.
-/

namespace Examples.MerklePath

open R1CS Arithmetization Gadgets.Blake3 Transaction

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

theorem wordsOf_nodeKey (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (l : Nat) :
    wordsOf F vec pubBits (nodeKey l) = domainKey (nodeDomain l) := by
  apply Vector.ext; intro k hk
  simp [wordsOf, nodeKey, wordOf_constant]

/-! ## The program -/

/-- One layer's private inputs keep the frame. -/
theorem layerInputs_spec (blake3 : Nat) (P : Array Nat) :
    StatementSpec (Frame blake3 P) layerInputs (fun _ _ t => Frame blake3 P t)
      (fun _ _ _ _ => True) := by
  unfold layerInputs
  refine Logic.mono (Logic.bind (privateInputs_spec _ 32 8) fun sibling =>
    Logic.bind (privateInputs_spec _ 1 1) fun bit =>
      Logic.pure (pre := _) (sibling, bit[0])) (fun _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ => trivial)
  rintro s r u ⟨hreg, hP⟩ hG ⟨_, t, ⟨-, -, htp⟩, _, u', ⟨-, -, hup⟩, rfl, rfl⟩
  exact ⟨hreg.grow hG, hup.trans (htp.trans hP)⟩

/-- **What the program builds.** From a statement whose compression region is `blake3` and whose
public values have widths `P`, the program adds the root's 8 public values, of 32 bits, and in
every statement it grows into, each holds its word of the Merkle root of the leaf's words with
the path's, at any position whose bits are the path's. -/
theorem body_spec (n blake3 : Nat) (P : Array Nat) :
    StatementSpec (Frame blake3 P) (body n blake3)
      (fun _ h t => h.root = (List.range 8).map (P.size + ·) ∧
        t.publicWidths.toList = P.toList ++ List.replicate 8 32)
      (fun h F vec pubBits => ∀ pos : Nat,
        (∀ l (hl : l < n), pos.testBit l = F.eval vec pubBits h.path[l].2.expr 0) →
        ∀ k : Fin 8, ∀ row < 32, pubBits (h.root.getD k 0) row =
          (merkleRoot (wordsOf F vec pubBits h.leaf) pos
            (h.path.toList.map fun layer => wordsOf F vec pubBits layer.1))[k].getLsbD row) := by
  unfold body
  refine Logic.mono (Logic.bind (Logic.mono (privateInputs_spec _ 32 8) (fun _ h => h)
      (fun _ _ _ ⟨hreg, hP⟩ hG ⟨_, _, hp⟩ => ⟨hreg.grow hG, hp.trans hP⟩)
      (fun _ _ _ _ _ _ _ h => h)) fun leaf =>
    Logic.bind (Logic.mono (Logic.ofFnM (Frame blake3 P) (P := fun _ _ => True)
        fun _ => Logic.mono (layerInputs_spec blake3 P) (fun _ h => h)
          (fun _ _ _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ _ _ _ h => h))
      (fun t ⟨_, _, _, hF⟩ => hF) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ _ h => h))
      fun path =>
    Logic.bind (Logic.mono (merkleRoot_spec blake3 P _ leaf path)
      (fun t ⟨_, _, _, hF⟩ => hF) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h))
      fun root =>
    Logic.bind (publicOutput_spec _ root.toList) fun rootIds =>
      Logic.pure (pre := _) (⟨leaf, path, rootIds⟩ : Handles n)) (fun _ h => h) ?_ ?_
  · rintro s r u - - ⟨leaf, t₁, -, path, t₂, -, root, t₃, ⟨-, hP₃⟩, ids, t₄, ⟨hids, hp₄, -, -⟩,
      rfl, rfl⟩
    exact ⟨by rw [hids, hP₃]; simp, by rw [hp₄, hP₃]; simp⟩
  · rintro s r F ⟨vec, pubBits⟩ - hR - ⟨leaf, -, path, -, root, hroot, ids, hpub, rfl⟩ pos hpos k
      row hrow
    obtain ⟨_, _, -, _, _, -, root', _, -, ids', _, ⟨hids, -⟩, hr, -⟩ := hR
    obtain ⟨-, -, hid⟩ := Handles.mk.inj hr
    have hk : k.val < ids.length := by rw [hid, hids]; simp
    simp only at hroot hpub ⊢
    rw [← hroot pos fun l hl => ⟨by simp [wordsOf_nodeKey], hpos l hl⟩,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      hpub k hk (by simp) row (by omega) hrow]
    simp [wordsOf, wordOf, hrow]

/-- The statement after the compression region. -/
def afterNew : StatementBuilder := (Gadgets.Blake3.new.run {}).2

theorem afterNew_frame : Frame 0 #[] afterNew :=
  ⟨⟨by decide, rfl⟩, rfl⟩

theorem afterNew_wf : afterNew.WF :=
  (addRegion_spec (fun _ => True) "blake3 compression" compressionChip {}
    (fun _ h => absurd h (by simp)) trivial).1

theorem run_program (n : Nat) : (body n 0).run afterNew = (program n).run {} := rfl

/-! ## Soundness -/

/-- The program's facts, in the statement it builds. -/
theorem program_spec (n : Nat) :
    (handles n).root = List.range 8 ∧ (built n).publicWidths.toList = List.replicate 8 32 ∧
      ∀ vec pubBits, (built n).Holds vec pubBits → ∀ pos : Nat,
        (∀ l (hl : l < n),
          pos.testBit l = (built n).eval vec pubBits (handles n).path[l].2.expr 0) →
        ∀ k : Fin 8, ∀ row < 32, pubBits k row =
          (merkleRoot (wordsOf (built n) vec pubBits (handles n).leaf) pos
            ((handles n).path.toList.map fun layer =>
              wordsOf (built n) vec pubBits layer.1))[k].getLsbD row := by
  obtain ⟨-, -, ⟨hroot, hwidths⟩, sem⟩ := body_spec n 0 #[] afterNew afterNew_wf afterNew_frame
  rw [run_program] at hroot hwidths sem
  have hroot' : (handles n).root = List.range 8 := by rw [handles, hroot]; simp
  refine ⟨hroot', by rw [built]; simpa using hwidths, fun vec pubBits hH pos hpos k row hrow => ?_⟩
  have := sem (built n) (vec, pubBits) (StatementBuilder.Grows.refl _) hH pos hpos k row hrow
  rwa [show ((program n).run {}).1 = handles n from rfl, hroot',
    List.getD_eq_getElem?_getD, List.getElem?_range k.isLt, Option.getD_some] at this

theorem publicWords_eq (n : Nat) {C : ChipSystem} (hC : (statement n).lower = some C) :
    C.publicWords = 8 :=
  (Statement.lower_publicWords _ hC).trans (by
    show (built n).publicWidths.size = 8
    simpa using congrArg List.length (program_spec n).2.1)

/-- **Soundness of the Merkle path, at every depth.** For every chip system `C` the statement
lowers to, every witness that satisfies `C` on the public input of `root` decodes to a leaf,
position and path whose Merkle root, as the transaction statement defines it, is `root`. -/
theorem sound (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C) :
    (reduction n C).Sound (Spec n) := by
  intro root (W : R1CS.Witness C.wordLog) hsat
  refine ⟨extract n C (encodePublic C root) W, rfl, ?_⟩
  obtain ⟨hchips, hcopies, -⟩ := Statement.lower_sound _ hC (encodePublic C root) W hsat
  have hpw := publicWords_eq n hC
  have hfold := (program_spec n).2.2 _ _ ⟨hchips, hcopies⟩
    (posOf (extract n C (encodePublic C root) W).bits.toList) fun l hl => by
      rw [testBit_posOf _ _ (by simpa using hl)]
      simp [extract]
  -- The extracted leaf and siblings are the handles' words.
  have hsib : (extract n C (encodePublic C root) W).sib.toList =
      (handles n).path.toList.map fun layer =>
        wordsOf (built n) (vectorBits (statement n) C W) (publicBits C (encodePublic C root))
          layer.1 :=
    List.ext_getElem (by simp) fun l _ _ => by simp [extract, wordsOf]
  show Transaction.merkleRoot (extract n C (encodePublic C root) W).leaf _ _ = root
  rw [hsib]
  apply Vector.ext; intro k hk
  apply BitVec.eq_of_getLsbD_eq; intro row hrow
  have hk' := hfold ⟨k, hk⟩ row hrow
  simp only [Fin.getElem_fin] at hk'
  rw [show (extract n C (encodePublic C root) W).leaf =
    wordsOf (built n) (vectorBits (statement n) C W) (publicBits C (encodePublic C root))
      (handles n).leaf from rfl, ← hk']
  simp [publicBits, hpw, hk, encodePublic, hrow, List.getD_eq_getElem?_getD]
  intro _; omega

/-- **A root has one public input.** Every public input on which a chip system the statement
lowers to is satisfiable is the encoding of the root it states. -/
theorem encodePublic_rootOf (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C)
    (pub : PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (rootOf C pub) = pub := by
  have hpw := publicWords_eq n hC
  funext j
  have hj : j.val < 8 := hpw ▸ j.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hlo : i < 32
  · simp [encodePublic, rootOf, publicWord, hj, hlo, List.getD_eq_getElem?_getD]
    intro _; omega
  · have hw : (statement n).publicWidths[j.val]! = 32 := by
      have := congrArg (·[j.val]?) (program_spec n).2.1
      change (built n).publicWidths.toList[j.val]? = _ at this
      simp only [Array.getElem?_toList, List.getElem?_replicate, hj, ↓reduceIte] at this
      rw [getElem!_pos _ _ (by show j.val < (built n).publicWidths.size; simpa using
        (Array.getElem?_eq_some_iff.mp this).1)]
      exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans this)
    rw [Statement.publicInput_canonical _ hC pub W hsat j i (by rw [hw]; omega)]
    simp [encodePublic, BitVec.getLsbD_of_ge _ i (by omega : 32 ≤ i)]

/-- The statement's note commitment tree has depth 32. -/
theorem sound_depth32 (C : ChipSystem) (hC : (statement 32).lower = some C) :
    (reduction 32 C).Sound (Spec 32) :=
  sound 32 C hC

end Examples.MerklePath
