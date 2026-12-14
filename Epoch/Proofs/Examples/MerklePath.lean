import Epoch.Examples.MerklePath
import Epoch.Proofs.Gadgets.Blake3
import Epoch.Proofs.Arithmetization.Lowering

/-!
# Soundness of the Merkle path

At every depth `n`, for every chip system `C` the statement lowers to, and on every root, every
witness that satisfies `C` on the root's public input holds a leaf, position and path whose
Merkle root, as the transaction statement defines it, is that root (`sound`). A public input `C`
accepts is the encoding of the root it states (`encodePublic_rootOf`).

The proof is the statement program's: lowering is sound for every statement, the program's
specification follows from `merkleRoot_spec`, and what is left is to read the tree's layers as
the transaction statement's Merkle root.
-/

namespace Examples.MerklePath

open R1CS Arithmetization Gadgets.Blake3 Transaction

/-! ## The tree -/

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

/-- One layer of the tree: the node above `node` and the sibling, in the order the bit says. -/
def layerStep (node : Digest) (layer : Digest × Digest × Bool) : Digest :=
  if layer.2.2 then keyedNode layer.1 layer.2.1 node else keyedNode layer.1 node layer.2.1

/-- The tree's layers from height `l`, each a key, sibling and bit, hash `x` to the Merkle root
from there, if each key is its layer's and each bit is its position's. -/
theorem foldl_layers (pos : Nat) :
    ∀ (layers : List (Digest × Digest × Bool)) (l : Nat) (x : Digest),
      (∀ i (h : i < layers.length), layers[i].1 = domainKey (nodeDomain (l + i)) ∧
        layers[i].2.2 = pos.testBit (l + i)) →
      layers.foldl layerStep x = merkleRootFrom l x pos (layers.map (·.2.1))
  | [], _, _, _ => rfl
  | (key, sibling, bit) :: rest, l, x, h => by
    obtain ⟨hk, hb⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hk hb
    subst hk hb
    rw [List.foldl_cons, List.map_cons, merkleRootFrom, foldl_layers pos rest (l + 1)]
    · cases pos.testBit l <;> rfl
    · intro i hi
      have := h (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-! ## The program -/

/-- A layer's sibling words are 32 bits wide and its bit 1 bit. -/
def LayerWidths (layer : Vector Value 8 × Value) : Prop :=
  (∀ k : Fin 8, layer.1[k].width = 32) ∧ layer.2.width = 1

/-- One layer's private inputs: a sibling and a bit. -/
theorem layerInputs_spec (pre : StatementBuilder → Prop) :
    StatementSpec pre layerInputs
      (fun s layer t => t.publicWidths = s.publicWidths ∧ LayerWidths layer)
      (fun _ _ _ _ => True) := by
  unfold layerInputs
  refine StatementSpec.mono (StatementSpec.bind (privateInputs_spec pre 32 8) fun sibling =>
    StatementSpec.bind (privateInputs_spec _ 1 1) fun bit =>
      StatementSpec.pure (pre := _) (sibling, bit[0])) (fun _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ _ => trivial)
  rintro s r u - - ⟨sibling, t, ⟨hs, -, htp⟩, bit, u', ⟨hb, -, hup⟩, rfl, rfl⟩
  refine ⟨hup.trans htp, fun k => by rw [hs k]; rfl, ?_⟩
  show bit[0].width = 1
  rw [show bit[0] = bit[(0 : Fin 1)] from rfl, hb 0]; rfl

/-- **What the program builds.** From a statement whose compression region is `blake3` and whose
public values have widths `P`, the program adds the root's 8 public values, of 32 bits, and in
every statement it grows into, each holds its word of the leaf hashed up the path. -/
theorem body_spec (n blake3 : Nat) (P : Array Nat) :
    StatementSpec (Frame blake3 P) (body n blake3)
      (fun _ h t => h.root = (List.range 8).map (P.size + ·) ∧
        t.publicWidths.toList = P.toList ++ List.replicate 8 32 ∧ h.path.length = n)
      (fun h F vec pubBits => ∀ k : Fin 8, ∀ row < 32,
        pubBits (h.root.getD k 0) row =
          (((List.range n).map nodeKey |>.zip h.path).foldl (rootStep F vec pubBits)
            (wordsOf F vec pubBits h.leaf))[k].getLsbD row) := by
  unfold body
  have hkeys : ∀ key ∈ (List.range n).map nodeKey, ∀ k : Fin 8, key[k].width = 32 := by
    intro key hk k
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hk
    simp [nodeKey, Value.constant]
  -- Each step keeps the frame: the region, and the public values until the last step.
  have frame : ∀ {s t : StatementBuilder}, Frame blake3 P s → s.Grows t →
      t.publicWidths = s.publicWidths → Frame blake3 P t :=
    fun hF hG hp => ⟨hF.1.grow hG, hp.trans hF.2⟩
  refine StatementSpec.mono (StatementSpec.bindP (fun leaf : Vector Value 8 =>
      ∀ k : Fin 8, leaf[k].width = 32) (privateInputs_spec _ 32 8)
    (fun _ _ _ _ ⟨h, _, _⟩ k => by rw [h k]; rfl) fun leaf hleaf =>
    StatementSpec.bindP (fun path : List (Vector Value 8 × Value) =>
        path.length = n ∧ ∀ p ∈ path, LayerWidths p)
      (StatementSpec.mono (StatementSpec.mapM (Frame blake3 P) (fun _ layer => LayerWidths layer)
          (fun _ => StatementSpec.mono (layerInputs_spec _) (fun _ h => h)
            (fun _ _ _ hF hG ⟨hp, hl⟩ => ⟨frame hF hG hp, hl⟩)
            (fun _ _ _ _ _ _ _ _ h => h)) (List.range n))
        (fun t ⟨_, hF, hG, _, _, hp⟩ => frame hF hG hp) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ _ h => h))
      (fun _ path _ _ ⟨_, hlen, hw⟩ => ⟨by simpa using hlen, fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
        exact hw i hi (by rw [hlen] at hi; exact hi)⟩) fun path ⟨hlen, hpath⟩ =>
    StatementSpec.bindP (fun root : Vector Value 8 => ∀ k : Fin 8, root[k].width = 32)
      (StatementSpec.mono (merkleRoot_spec blake3 P _ leaf path hkeys hleaf hpath)
        ?pre₃
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h))
      (fun _ _ _ _ ⟨_, h⟩ => h) fun root hroot =>
    StatementSpec.bind (publicOutput_spec _ root.toList) fun rootIds =>
      StatementSpec.pure (pre := _) (⟨leaf, path, rootIds⟩ : Handles))
    (fun _ h => h) ?rel ?sem
  case pre₃ => intro t h; obtain ⟨_, _, _, hI, _⟩ := h; exact hI
  case rel =>
    rintro s r u - - ⟨leaf, t₁, ⟨-, -, hp₁⟩, path, t₂, ⟨hF₂, hlen₂, -⟩, root, t₃, ⟨hF₃, hw₃⟩,
      ids, t₄, ⟨hids, hp₄, -, -⟩, rfl, rfl⟩
    have hrootw : root.toList.map (·.width) = List.replicate 8 32 :=
      List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        simpa using hw₃ ⟨i, by simpa using hi⟩⟩
    refine ⟨by rw [hids, hF₃.2]; simp, by rw [hp₄, hF₃.2, hrootw], by simpa using hlen₂⟩
  case sem =>
    intro s r F vec pubBits _ hR _ hφ k row hrow
    obtain ⟨leaf, -, -, path, -, -, root, hrootw, hfold, ids, hpub, rfl⟩ := hφ
    obtain ⟨_, _, _, _, _, _, root', _, _, ids', _, ⟨hids, -, -, -⟩, hr', -⟩ := hR
    obtain ⟨-, -, hid⟩ := Handles.mk.inj hr'
    have hlen : ids.length = 8 := by rw [hid, hids]; simp
    have hk : k.val < ids.length := by rw [hlen]; exact k.isLt
    have hw : row < root.toList[k.val].width := by
      have := hrootw k; simp only [Fin.getElem_fin] at this; simp [this]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [hpub k hk (by simp) row (by omega) hw, ← hfold]
    simp [wordsOf, hrow]

/-- The statement after the compression region. -/
def afterNew : StatementBuilder := (Gadgets.Blake3.new.run {}).2

theorem afterNew_frame : Frame 0 #[] afterNew :=
  ⟨⟨by decide, rfl⟩, rfl⟩

theorem afterNew_wf : afterNew.WF :=
  (addRegion_spec (fun _ => True) "blake3 compression" compressionChip {}
    (fun _ h => absurd h (by simp)) trivial).1

theorem run_program (n : Nat) : (body n 0).run afterNew = (program n).run {} := rfl

/-! ## Soundness -/

theorem wordsOf_nodeKey (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (l : Nat) :
    wordsOf F vec pubBits (nodeKey l) = domainKey (nodeDomain l) := by
  apply Vector.ext; intro k hk
  simp [wordsOf, nodeKey, wordOf_constant]

/-- The program's facts, in the statement it builds. -/
theorem program_spec (n : Nat) :
    (handles n).root = List.range 8 ∧ (built n).publicWidths.toList = List.replicate 8 32 ∧
      (handles n).path.length = n ∧
      ∀ vec pubBits, (built n).Holds vec pubBits → ∀ k : Fin 8, ∀ row < 32,
        pubBits k row =
          (((List.range n).map nodeKey |>.zip (handles n).path).foldl
            (rootStep (built n) vec pubBits)
            (wordsOf (built n) vec pubBits (handles n).leaf))[k].getLsbD row := by
  obtain ⟨-, -, ⟨hroot, hwidths, hlen⟩, sem⟩ :=
    body_spec n 0 #[] afterNew afterNew_wf afterNew_frame
  rw [run_program] at hroot hwidths hlen sem
  have hroot' : (handles n).root = List.range 8 := by rw [handles, hroot]; simp
  refine ⟨hroot', by rw [built]; simpa using hwidths, hlen, fun vec pubBits hH k row hrow => ?_⟩
  have := sem (built n) vec pubBits (.refl _) hH k row hrow
  rwa [show ((program n).run {}).1 = handles n from rfl, hroot',
    List.getD_eq_getElem?_getD, List.getElem?_range k.isLt, Option.getD_some] at this

/-- **Soundness of the Merkle path, at every depth.** For every chip system `C` the statement
lowers to, every witness that satisfies `C` on the public input of `root` decodes to a leaf,
position and path whose Merkle root, as the transaction statement defines it, is `root`. -/
theorem sound (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C) :
    (reduction n C).Sound (Spec n) := by
  intro root W hsat
  refine ⟨extract n C (encodePublic C root) W, rfl, ?_⟩
  obtain ⟨hchips, hcopies, -⟩ := Statement.lower_sound _ hC (encodePublic C root) W hsat
  obtain ⟨-, hwidths, hlen, sem⟩ := program_spec n
  have hpw : C.publicWords = 8 :=
    (Statement.lower_publicWords _ hC).trans (by
      show (built n).publicWidths.size = 8; simpa using congrArg List.length hwidths)
  have hfold := sem _ _ ⟨hchips, hcopies⟩
  -- The public values are `root`'s words.
  have hpubk : ∀ k : Fin 8, ∀ row < 32,
      publicBits C (encodePublic C root) k row = root[k].getLsbD row := by
    intro k row hrow
    have hk : k.val < C.publicWords := by rw [hpw]; exact k.isLt
    simp [publicBits, hk, encodePublic, hrow, List.getD_eq_getElem?_getD]
    intro _; omega
  show Transaction.merkleRoot _ _ _ = root
  simp only [extract]
  generalize built n = F at hfold ⊢
  generalize handles n = h at hfold hlen ⊢
  generalize vectorBits (statement n) C W = vec at hfold ⊢
  generalize publicBits C (encodePublic C root) = pubBits at hfold hpubk ⊢
  -- So the root hashed up the path is `root`.
  have hroot : ((List.range n).map nodeKey |>.zip h.path).foldl (rootStep F vec pubBits)
      (wordsOf F vec pubBits h.leaf) = root := by
    apply Vector.ext; intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro row hrow
    exact (hfold ⟨k, hk⟩ row hrow).symm.trans (hpubk ⟨k, hk⟩ row hrow)
  have hstep : ∀ (L : List (Vector Value 8 × Vector Value 8 × Value)) x,
      L.foldl (rootStep F vec pubBits) x =
        (L.map fun layer => (wordsOf F vec pubBits layer.1, wordsOf F vec pubBits layer.2.1,
          F.eval vec pubBits layer.2.2 0)).foldl layerStep x := by
    intro L x; rw [List.foldl_map]; rfl
  have hpath : ∀ l (hl : l < n), h.path.getD l default = h.path[l]'(by rw [hlen]; exact hl) :=
    fun l hl => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
  rw [← hroot, hstep, Transaction.merkleRoot]
  rw [foldl_layers _ _ 0]
  · congr 1
    · apply List.ext_getElem (by simp [hlen])
      intro l h₁ h₂
      simp only [Vector.length_toList] at h₁
      simp only [Vector.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_zip,
        List.getElem_range, hpath l h₁]
  · intro i hi
    simp only [List.length_map, List.length_zip, List.length_range, hlen, Nat.min_self] at hi
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, Nat.zero_add]
    refine ⟨wordsOf_nodeKey _ _ _ i, ?_⟩
    rw [testBit_posOf _ _ (by simpa using hi)]
    simp only [Vector.toList_ofFn, List.getElem_ofFn]
    rw [hpath i hi]

/-- **A root has one public input.** Every public input on which a chip system the statement
lowers to is satisfiable is the encoding of the root it states: lowering pins each public word's
bits above the root word's 32 to zero. -/
theorem encodePublic_rootOf (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C)
    (pub : PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (rootOf C pub) = pub := by
  obtain ⟨-, -, hpins⟩ := Statement.lower_sound _ hC pub W hsat
  obtain ⟨-, hwidths, -, -⟩ := program_spec n
  have hsize : (statement n).publicWidths.size = 8 := by
    show (built n).publicWidths.size = 8
    simpa using congrArg List.length hwidths
  have hpw : C.publicWords = 8 := (Statement.lower_publicWords _ hC).trans hsize
  funext j
  have hj : j.val < 8 := hpw ▸ j.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hlo : i < 32
  · simp [encodePublic, rootOf, publicWord, hj, hlo, List.getD_eq_getElem?_getD]
    intro _; omega
  · have hw : (statement n).publicWidths[j.val]! = 32 := by
      have := congrArg (·[j.val]?) hwidths
      change (built n).publicWidths.toList[j.val]? = _ at this
      simp only [Array.getElem?_toList, List.getElem?_replicate, hj, ↓reduceIte] at this
      rw [getElem!_pos _ _ (by rw [hsize]; exact hj)]
      exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans this)
    have := hpins j.val (by rw [hsize]; exact hj) i (by rw [hw]; omega) hi
    simp only [publicBits, j.isLt, ↓reduceDIte] at this
    simp only [encodePublic, BitVec.getLsbD_setWidth, this]
    simp [BitVec.getLsbD_of_ge _ i (by omega : 32 ≤ i)]

/-- The statement's note commitment tree has depth 32. -/
theorem sound_depth32 (C : ChipSystem) (hC : (statement 32).lower = some C) :
    (reduction 32 C).Sound (Spec 32) :=
  sound 32 C hC

end Examples.MerklePath
