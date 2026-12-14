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

/-- What one layer's private inputs are: a sibling and a bit, the 9 private inputs from the
count `k` they start at. -/
def LayerAt (k : Nat) (layer : Vector Value 8 × Value) : Prop :=
  (∀ i : Fin 8, layer.1[i] = .whole 32 (.privateInput (k + i))) ∧
    layer.2 = .whole 1 (.privateInput (k + 8))

theorem layerInputs_spec (pre : StatementBuilder → Prop) :
    StatementSpec pre layerInputs
      (fun s layer t => t.privateInputs.size = s.privateInputs.size + 9 ∧
        t.publicWidths = s.publicWidths ∧ LayerAt s.privateInputs.size layer)
      (fun _ _ _ _ => True) := by
  unfold layerInputs
  refine StatementSpec.mono (StatementSpec.bind (privateInputs_spec pre 32 8) fun sibling =>
    StatementSpec.bind (privateInputs_spec _ 1 1) fun bit =>
      StatementSpec.pure (pre := _) (sibling, bit[0])) (fun _ h => h) ?_
    (fun _ _ _ _ _ _ _ _ _ => trivial)
  rintro s r u - - ⟨sibling, t, ⟨hs, ht, htp⟩, bit, u', ⟨hb, hu, hup⟩, rfl, rfl⟩
  refine ⟨by rw [hu, ht], hup.trans htp, fun i => hs i, ?_⟩
  simpa [ht] using hb 0

/-- The statement after the compression region. -/
def afterNew : StatementBuilder := (Gadgets.Blake3.new.run {}).2

theorem afterNew_frame : Frame 0 0 0 afterNew :=
  ⟨⟨by decide, rfl⟩, rfl, rfl⟩

theorem afterNew_wf : afterNew.WF :=
  (addRegion_spec (fun _ => True) "blake3 compression" compressionChip {}
    (fun _ h => absurd h (by simp)) trivial).1

theorem built_eq (n : Nat) : built n = ((body n 0).run afterNew).2 := rfl

/-- What the program builds, in every statement it grows into: the root's words, which are the
public values, are the Merkle root of the leaf's words with the path's, each private input read
where it lives. -/
theorem body_spec (n : Nat) :
    let F := ((body n 0).run afterNew).2
    F.publicWidths.toList = List.replicate 8 32 ∧
      ∀ F' vec pubBits, F.Grows F' → F'.Holds vec pubBits →
        ∃ root : Vector Value 8,
          (∀ k : Fin 8, ∀ row < 32, pubBits k row = F'.eval vec pubBits root[k] row) ∧
          wordsOf F' vec pubBits root =
            ((List.range n).map nodeKey |>.zip ((List.range n).map fun l =>
              ((Vector.ofFn fun i : Fin 8 => (LinearExpression.whole 32
                (.privateInput (8 + 9 * l + i)) : Value)),
               (LinearExpression.whole 1 (.privateInput (8 + 9 * l + 8)) : Value)))).foldl
              (rootStep F' vec pubBits)
              (wordsOf F' vec pubBits (Vector.ofFn fun i : Fin 8 =>
                (LinearExpression.whole 32 (.privateInput i) : Value))) := by
  intro F
  -- The leaf: private inputs 0 to 7.
  obtain ⟨w₂, g₂, ⟨hleaf, hc₂, hp₂⟩, -⟩ :=
    privateInputs_spec (Frame 0 0 0) 32 8 afterNew afterNew_wf afterNew_frame
  generalize hp₂' : (privateInputs 8 32).run afterNew = p₂ at w₂ g₂ hleaf hc₂ hp₂
  -- The path: 9 private inputs per layer.
  have hI₂ : p₂.2.HasRegion 0 compressionChip ∧ p₂.2.publicWidths.size = 0 :=
    ⟨afterNew_frame.1.grow g₂, by rw [hp₂]; rfl⟩
  obtain ⟨w₃, g₃, ⟨hI₃, hc₃, hlen₃, hpath⟩, -⟩ :=
    StatementSpec.mapM (fun s => s.HasRegion 0 compressionChip ∧ s.publicWidths.size = 0)
      (·.privateInputs.size) 9 (fun _ k layer => LayerAt k layer)
      (fun _ => StatementSpec.mono (layerInputs_spec _) (fun _ h => h)
        (fun _ _ _ hI hG ⟨hc, hp, hl⟩ => ⟨⟨hI.1.grow hG, by rw [hp]; exact hI.2⟩, hc, hl⟩)
        (fun _ _ _ _ _ _ _ _ h => h))
      (List.range n) p₂.2 w₂ hI₂
  generalize hp₃' : ((List.range n).mapM fun _ => layerInputs).run p₂.2 = p₃
    at w₃ g₃ hI₃ hc₃ hlen₃ hpath
  -- The root.
  have hkeys : ∀ key ∈ (List.range n).map nodeKey, ∀ k : Fin 8, key[k].width = 32 := by
    intro key hk k
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hk
    simp [nodeKey, Value.constant]
  have hleafw : ∀ k : Fin 8, p₂.1[k].width = 32 := by
    intro k; rw [hleaf k]; rfl
  have hpathw : ∀ p ∈ p₃.1, (∀ k : Fin 8, p.1[k].width = 32) ∧ p.2.width = 1 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨hs, hb⟩ := hpath i hi (by rw [hlen₃] at hi; simpa using hi)
    exact ⟨fun k => by rw [hs k]; rfl, by rw [hb]; rfl⟩
  have hF₃ : Frame 0 0 (8 + 9 * n) p₃.2 :=
    ⟨hI₃.1, hI₃.2, by
      rw [hc₃, hc₂, show afterNew.privateInputs.size = 0 from rfl, List.length_range]⟩
  obtain ⟨w₄, g₄, ⟨hF₄, hroot⟩, sem₄⟩ :=
    merkleRoot_spec 0 0 (8 + 9 * n) _ p₂.1 p₃.1 hkeys hleafw hpathw p₃.2 w₃ hF₃
  generalize hp₄' : (merkleRoot 0 ((List.range n).map nodeKey) p₂.1 p₃.1).run p₃.2 = p₄
    at w₄ g₄ hF₄ hroot sem₄
  -- The root made public: public values 0 to 7.
  obtain ⟨-, g₅, ⟨hids, hc₅, -, -⟩, sem₅⟩ :=
    publicOutput_spec (fun _ => True) p₄.1.toList p₄.2 w₄ trivial
  have hF : F = ((publicOutput p₄.1.toList).run p₄.2).2 := by
    rw [← hp₄', ← hp₃', ← hp₂']
    rfl
  have hpub0 : p₄.2.publicWidths.size = 0 := hF₄.2.1
  have hp20 : p₂.2.privateInputs.size = 8 := by
    rw [hc₂, show afterNew.privateInputs.size = 0 from rfl]
  have hleafEq : p₂.1 = Vector.ofFn fun i : Fin 8 =>
      (LinearExpression.whole 32 (.privateInput i) : Value) := by
    apply Vector.ext; intro i hi
    have := hleaf ⟨i, hi⟩
    simp only [show afterNew.privateInputs.size = 0 from rfl, Nat.zero_add, Fin.getElem_fin] at this
    simp [this]
  have hpathEq : p₃.1 = (List.range n).map fun l =>
      ((Vector.ofFn fun i : Fin 8 => (LinearExpression.whole 32
        (.privateInput (8 + 9 * l + i)) : Value)),
       (LinearExpression.whole 1 (.privateInput (8 + 9 * l + 8)) : Value)) := by
    apply List.ext_getElem (by rw [hlen₃]; simp)
    intro k h₁ h₂
    obtain ⟨hs, hb⟩ := hpath k h₁ (by rw [hlen₃] at h₁; exact h₁)
    rw [hp20] at hs hb
    simp only [List.getElem_map, List.getElem_range]
    refine Prod.ext ?_ hb
    apply Vector.ext; intro i hi
    have := hs ⟨i, hi⟩
    simp only [Fin.getElem_fin] at this
    simp [this]
  refine ⟨?_, fun F' vec pubBits hG hH => ⟨p₄.1, ?_, ?_⟩⟩
  · have h0 : p₄.2.publicWidths.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hpub0)
    rw [hF, hc₅, h0, List.nil_append]
    apply List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    simpa using hroot ⟨i, by simpa using hi⟩
  · intro k row hrow
    have hids' : ((publicOutput p₄.1.toList).run p₄.2).1 = List.range 8 := by
      rw [hids, hpub0]; simp
    have := sem₅ F' vec pubBits (hF ▸ hG) hH k (by rw [hids']; simp) (by simp) row (by omega)
      (by have := hroot k; simp only [Fin.getElem_fin] at this; simp [this]; omega)
    simp only [hids', List.getElem_range, Vector.getElem_toList] at this
    exact this
  · rw [sem₄ F' vec pubBits (g₅.trans (hF ▸ hG)) hH, hleafEq, hpathEq]

/-! ## Soundness -/

/-- A private input reads the same whatever the public values. -/
theorem val_privateInput (F : StatementBuilder) (vec : InvocationVector → Bits)
    (p q : Nat → Bits) (id : Nat) :
    F.val vec p (.privateInput id) = F.val vec q (.privateInput id) :=
  rfl

theorem wordsOf_nodeKey (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (l : Nat) :
    wordsOf F vec pubBits (nodeKey l) = domainKey (nodeDomain l) := by
  apply Vector.ext; intro k hk
  simp [wordsOf, nodeKey, wordOf_constant]

/-- The words of private inputs `base` to `base + 7`, as whole 32-bit values. -/
theorem wordsOf_private (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (base : Nat) :
    wordsOf F vec pubBits (Vector.ofFn fun i : Fin 8 =>
        (LinearExpression.whole 32 (.privateInput (base + i)) : Value)) =
      Vector.ofFn fun i : Fin 8 => toWord 32 (F.val vec pubBits (.privateInput (base + i))) := by
  apply Vector.ext; intro k hk
  simp only [wordsOf, Vector.getElem_ofFn, Fin.getElem_fin]
  exact toWord_congr fun i hi => eval_whole _ _ _ _ _ hi

/-- **Soundness of the Merkle path, at every depth.** For every chip system `C` the statement
lowers to, every witness that satisfies `C` on the public input of `root` decodes to a leaf,
position and path whose Merkle root, as the transaction statement defines it, is `root`. -/
theorem sound (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C) :
    (reduction n C).Sound (Spec n) := by
  intro root W hsat
  refine ⟨extract n C W, rfl, ?_⟩
  obtain ⟨hchips, hcopies, -⟩ := Statement.lower_sound _ hC (encodePublic C root) W hsat
  have hH : (built n).Holds (vectorBits (statement n) C W) (publicBits C (encodePublic C root)) :=
    ⟨hchips, hcopies⟩
  obtain ⟨hwidths, sem⟩ := body_spec n
  rw [← built_eq] at hwidths sem
  have hsize : (built n).publicWidths.size = 8 := by
    simpa using congrArg List.length hwidths
  obtain ⟨rootV, hpub, hwords⟩ := sem (built n) _ _ (.refl _) hH
  have hpw : C.publicWords = 8 := (Statement.lower_publicWords _ hC).trans hsize
  -- The root's words are `root`.
  have hroot : wordsOf (built n) (vectorBits (statement n) C W) (publicBits C (encodePublic C root))
      rootV = root := by
    apply Vector.ext; intro k hk
    simp only [wordsOf, Vector.getElem_ofFn]
    apply BitVec.eq_of_getLsbD_eq; intro row hrow
    rw [getLsbD_toWord, decide_eq_true hrow, Bool.true_and]
    refine (hpub ⟨k, hk⟩ row hrow).symm.trans ?_
    simp [publicBits, hpw, hk, encodePublic, hrow, List.getD_eq_getElem?_getD]
    intro _; omega
  -- The layers, as words.
  generalize hF : built n = F at hroot hwords
  have hstep : ∀ (L : List (Vector Value 8 × Vector Value 8 × Value)) x,
      L.foldl (rootStep F (vectorBits (statement n) C W) (publicBits C (encodePublic C root))) x =
        (L.map fun layer => (wordsOf F (vectorBits (statement n) C W)
            (publicBits C (encodePublic C root)) layer.1,
          wordsOf F (vectorBits (statement n) C W) (publicBits C (encodePublic C root)) layer.2.1,
          F.eval (vectorBits (statement n) C W) (publicBits C (encodePublic C root))
            layer.2.2 0)).foldl
          layerStep x := by
    intro L x; rw [List.foldl_map]; rfl
  -- The leaf, siblings and bits are the private inputs, read where they live.
  have hval : ∀ id, privateBits n C W id = F.val (vectorBits (statement n) C W)
      (publicBits C (encodePublic C root)) (.privateInput id) := by
    intro id; rw [← hF]; unfold privateBits; exact val_privateInput _ _ _ _ id
  have hleafE : (extract n C W).leaf = wordsOf F (vectorBits (statement n) C W)
      (publicBits C (encodePublic C root))
      (Vector.ofFn fun i : Fin 8 => (LinearExpression.whole 32 (.privateInput i) : Value)) := by
    rw [show (fun i : Fin 8 => (LinearExpression.whole 32 (.privateInput i.val) : Value)) =
      fun i : Fin 8 => (LinearExpression.whole 32 (.privateInput (0 + i.val)) : Value) by
        funext i; rw [Nat.zero_add], wordsOf_private]
    apply Vector.ext; intro k hk
    simp only [extract, Vector.getElem_ofFn, hval, Nat.zero_add]
  show Transaction.merkleRoot _ _ _ = root
  rw [← hroot, hwords, hstep, Transaction.merkleRoot,
    foldl_layers (posOf (extract n C W).bits.toList) _ 0, hleafE]
  · congr 1
    apply List.ext_getElem (by simp)
    intro l h₁ h₂
    simp only [List.length_map, List.length_zip, List.length_range, Nat.min_self] at h₂
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    rw [wordsOf_private]
    apply Vector.ext; intro k hk
    simp only [extract, Vector.toList_ofFn, List.getElem_ofFn, Vector.getElem_ofFn, hval]
  · -- Each layer's key is its domain's, and its bit is the position's.
    intro i h
    simp only [List.length_map, List.length_zip, List.length_range, Nat.min_self] at h
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, Nat.zero_add]
    refine ⟨wordsOf_nodeKey _ _ _ i, ?_⟩
    rw [eval_whole _ _ _ _ _ (by decide), testBit_posOf _ _ (by simpa using h)]
    simp only [extract, Vector.toList_ofFn, List.getElem_ofFn, hval]

/-- **A root has one public input.** Every public input on which a chip system the statement
lowers to is satisfiable is the encoding of the root it states: lowering pins each public word's
bits above the root word's 32 to zero. -/
theorem encodePublic_rootOf (n : Nat) (C : ChipSystem) (hC : (statement n).lower = some C)
    (pub : PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (rootOf C pub) = pub := by
  obtain ⟨-, -, hpins⟩ := Statement.lower_sound _ hC pub W hsat
  obtain ⟨hwidths, -⟩ := body_spec n
  rw [← built_eq] at hwidths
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
