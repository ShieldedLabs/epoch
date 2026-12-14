import Epoch.Examples.MerklePath
import Epoch.Proofs.Gadgets.Blake3
import Epoch.Proofs.Arithmetization.Lowering

/-!
# Soundness of the Merkle path

At every depth `n` and on every public input `pub`, every witness that satisfies the Merkle path
chip system holds a leaf, position and Merkle path whose root, as the transaction statement
defines it, is the root `pub` states (`spec_of_satisfies`), and `pub` is that root's one encoding
(`encodePublic_rootOf`). Together, `sound_of_satisfies`; as a reduction, `sound`.
-/

namespace Examples.MerklePath

open R1CS Arithmetization Gadgets.Blake3 Transaction

/-! ## The statement -/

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

/-! ## The tree, unfolded -/

/-- A node is one compression of the two children under the layer's key. -/
theorem nodeHash_eq (l : Nat) (left right : Digest) :
    nodeHash l left right =
      _root_.Blake3.chainingValue (domainKey (nodeDomain l))
        (_root_.Blake3.block (left.toList ++ right.toList)) 0 64#32 0x1B#32 := by
  simp only [nodeHash, _root_.Blake3.hashWords, _root_.Blake3.chunkBlocks]
  rfl

/-! ## Swaps -/

theorem swapWords_false (pairs : List (Fin 16 × Fin 16)) (w : Vector (BitVec 32) 16) :
    swapWords false pairs w = w := by
  induction pairs generalizing w with
  | nil => rfl
  | cons p rest ih => simpa [swapWords] using ih w

/-- Exchanging `i` and `j`. -/
def transpose (i j k : Fin 16) : Fin 16 := if k = j then i else if k = i then j else k

/-- Where word `k` of the swapped words comes from. -/
def swapSource : List (Fin 16 × Fin 16) → Fin 16 → Fin 16
  | [] => id
  | (i, j) :: rest => fun k => transpose i j (swapSource rest k)

/-- Word `k` of the swapped words is word `swapSource pairs k` of the words. -/
theorem getElem_swapWords_true (pairs : List (Fin 16 × Fin 16)) :
    ∀ (w : Vector (BitVec 32) 16) (k : Fin 16),
      (swapWords true pairs w)[k] = w[swapSource pairs k] := by
  induction pairs with
  | nil => intro w k; rfl
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    intro w k
    have := ih ((w.set i w[j]).set j w[i]) k
    simp only [swapWords, List.foldl_cons, ↓reduceIte] at this ⊢
    rw [this]
    simp only [swapSource, transpose, Fin.getElem_fin, Vector.getElem_set]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | simp_all [Fin.ext_iff]

/-- The wide swap exchanges the two halves. -/
theorem swapWords_wide (w : Vector (BitVec 32) 16) :
    swapWords true widePairs w = Vector.ofFn fun j => w[(j.val + 8) % 16] := by
  have hsrc : ∀ j : Fin 16, (swapSource widePairs j).val = (j.val + 8) % 16 := by decide
  apply Vector.ext; intro j hj
  rw [show (swapWords true widePairs w)[j] = (swapWords true widePairs w)[(⟨j, hj⟩ : Fin 16)]
    from rfl, getElem_swapWords_true]
  simp [Fin.getElem_fin, hsrc]

theorem getD_halves (x y : Digest) {j : Nat} (hj : j < 16) :
    (x.toList ++ y.toList).getD j 0 = if h : j < 8 then x[j] else y[j - 8]'(by omega) := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left (by simpa using h)]; simp [h]
  · rename_i h
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show j - 8 < 8 from by omega]

/-- The block of two digests, with the narrow bit 0, swaps its halves exactly when `b`. -/
theorem swapBlock_halves (b : Bool) (x y : Digest) :
    swapBlock false b
        (Vector.ofFn fun j : Fin 16 => if h : j.val < 8 then x[j.val] else y[j.val - 8]) =
      _root_.Blake3.block ((if b then y else x).toList ++ (if b then x else y).toList) := by
  simp only [swapBlock, swapWords_false]
  apply Vector.ext; intro j hj
  simp only [_root_.Blake3.block, Vector.getElem_ofFn]
  cases b
  · simp only [swapWords_false, Vector.getElem_ofFn, Bool.false_eq_true, ↓reduceIte,
      getD_halves x y hj]
  · simp only [swapWords_wide, Vector.getElem_ofFn, ↓reduceIte, getD_halves y x hj]
    by_cases h : j < 8
    · have e : (j + 8) % 16 = j + 8 := by omega
      simp [h, e, show ¬ (j + 8 < 8) from by omega]
    · have e : (j + 8) % 16 = j - 8 := by omega
      simp [h, e, show j - 8 < 8 from by omega]

/-! ## The tree, layer by layer -/

/-- If each layer's output is the node above its child and sibling, in the order its bit says,
and each layer's child is the output below, the Merkle root is the last output. -/
theorem merkleRoot_chain {n : Nat} [NeZero n] (child sib out : Fin n → Digest)
    (bit : Fin n → Bool)
    (hL : ∀ l, out l =
      if bit l then nodeHash l (sib l) (child l) else nodeHash l (child l) (sib l))
    (hC : ∀ l (h : l + 1 < n), child ⟨l + 1, h⟩ = out ⟨l, by omega⟩) :
    merkleRoot (child 0) (posOf (List.ofFn bit)) (List.ofFn sib) = out (last n) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdrop : ∀ j (hj : j < n),
      (List.ofFn sib).drop j = sib ⟨j, hj⟩ :: (List.ofFn sib).drop (j + 1) := by
    intro j hj
    rw [List.drop_eq_getElem_cons (by simpa using hj)]
    simp
  have hbit : ∀ j (hj : j < n), (posOf (List.ofFn bit)).testBit j = bit ⟨j, hj⟩ := by
    intro j hj
    rw [testBit_posOf _ j (by simpa using hj)]
    simp
  -- After layer `j`, the root is the root above output `j` with the rest of the path.
  have step : ∀ j (hj : j < n),
      merkleRoot (child 0) (posOf (List.ofFn bit)) (List.ofFn sib) =
        merkleRootFrom (j + 1) (out ⟨j, hj⟩) (posOf (List.ofFn bit))
          ((List.ofFn sib).drop (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : (0 : Fin n) = ⟨0, hj⟩ := Fin.ext (by simp)
      rw [merkleRoot, ← List.drop_zero (l := List.ofFn sib), hdrop 0 hj, merkleRootFrom,
        hbit 0 hj, hL ⟨0, hj⟩, h0]
      rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega), hdrop (j + 1) hj, merkleRootFrom, hbit (j + 1) hj, hL ⟨j + 1, hj⟩,
        hC j hj]
  rw [step (n - 1) (by omega), show n - 1 + 1 = n from by omega,
    List.drop_of_length_le (by simp), merkleRootFrom]
  rfl

/-! ## Ports and checks -/

/-- The compression chip's rows fit its `2 ^ 8` gates: one linear pass over its constraints. -/
theorem compression_rowsFit : compressionChip.RowsFit 8 = true := by decide +kernel

theorem ports_length : ports.length = 27 := by simp [ports]

/-- Port `p`. -/
def portAt (p : Fin 27) : PortSpec := ports[p.val]'(by rw [ports_length]; exact p.isLt)

theorem portAt_eq (p : Fin 27) : portAt p = portOf p := by
  simp only [portAt, ports, List.getElem_ofFn]

theorem ports_lane_low (p : Fin 27) : (portAt p).lane = 0 ∧ (portAt p).low = 0 := by
  rw [portAt_eq]; unfold portOf
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem port_cv (k : Fin 8) : portAt ⟨cvPort k, cvPort_lt k⟩ = vectorPort (cvId k) := by
  rw [portAt_eq]; simp [portOf, cvPort]
theorem port_output (k : Fin 8) :
    portAt ⟨outputPort k, outputPort_lt k⟩ = vectorPort (outputId k) := by
  rw [portAt_eq]; unfold portOf
  have := k.isLt
  have h₁ : ¬ (11 + 2 * k.val < 8) := by omega
  have h₂ : 11 + 2 * k.val ≠ 8 := by omega
  have h₃ : 11 + 2 * k.val ≠ 9 := by omega
  have h₄ : 11 + 2 * k.val ≠ 10 := by omega
  have h₅ : (11 + 2 * k.val - 11) % 2 = 0 := by omega
  simp only [outputPort, h₁, h₂, h₃, h₄, h₅, ↓reduceDIte, ↓reduceIte]
  congr 2
  exact Fin.ext (show (11 + 2 * k.val - 11) / 2 = k.val by omega)
theorem port_block (k : Fin 8) :
    portAt ⟨blockPort k, blockPort_lt k⟩ = vectorPort (childId k) := by
  rw [portAt_eq]; unfold portOf
  have := k.isLt
  have h₁ : ¬ (12 + 2 * k.val < 8) := by omega
  have h₂ : 12 + 2 * k.val ≠ 8 := by omega
  have h₃ : 12 + 2 * k.val ≠ 9 := by omega
  have h₄ : 12 + 2 * k.val ≠ 10 := by omega
  have h₅ : ¬ (12 + 2 * k.val - 11) % 2 = 0 := by omega
  simp only [blockPort, childId, h₁, h₂, h₃, h₄, h₅, ↓reduceDIte, ↓reduceIte]
  congr 2
  exact Fin.ext (show (12 + 2 * k.val - 12) / 2 = k.val by omega)
theorem port_blockLength : portAt ⟨blockLengthPort, by decide⟩ = vectorPort blockLengthId := by
  rw [portAt_eq]; rfl
theorem port_flags : portAt ⟨flagsPort, by decide⟩ = vectorPort flagsId := by
  rw [portAt_eq]; rfl
theorem port_narrow : portAt ⟨narrowPort, by decide⟩ = vectorPort swapNarrowId 1 := by
  rw [portAt_eq]; rfl

theorem chip_io (p : Fin 27) :
    chip.io ⟨p.val, by show p.val < ports.length; rw [ports_length]; exact p.isLt⟩ =
      operandOfForms (2 ^ 8) (fun k : Lane =>
        if (portAt p).lane ≤ k.val ∧ k.val < (portAt p).lane + (portAt p).length then
          (⟨[compressionChip.column (portAt p).id + (portAt p).low +
            (k.val - (portAt p).lane)], false⟩ : Form)
        else Form.zero) := rfl

theorem pack64_false : pack64 (fun _ => false) = 0#64 :=
  BitVec.eq_of_getLsbD_eq fun i hi => by rw [getLsbD_pack64 _ ⟨i, hi⟩]; simp

theorem evalLocalOperand_const {m : Nat} (pub : PublicInput m) (c : Nat) :
    evalLocalOperand pub ({ lanes := fun _ => #[], const := BitVec.ofNat 64 c } : LocalOperand m) =
      BitVec.ofNat 64 c := by
  show pack64 (fun _ => Array.foldl _ false #[]) ^^^ _ = _
  simp only [Array.foldl_empty, pack64_false, BitVec.zero_xor]

theorem evalLocalOperand_publicWord {m : Nat} (pub : PublicInput m) (j : Fin m) {i : Nat}
    (hi : i < 32) :
    (evalLocalOperand pub
      ({ lanes := fun k => if k.val < 32 then #[⟨j, k⟩] else #[], const := 0 } :
        LocalOperand m)).getLsbD i = (pub j).getLsbD i := by
  simp only [evalLocalOperand, BitVec.getLsbD_xor]
  rw [getLsbD_pack64 _ ⟨i, by omega⟩]
  simp only [hi, ↓reduceIte]
  rw [← Array.foldl_toList]
  simp [BitVec.getLsbD_eq_getElem (show i < 64 by omega)]

/-- Bit `i` of the high-bits operand, from bit 32 up, is bit `i` of the public word. -/
theorem evalLocalOperand_highBits (pub : PublicInput 8) (j : Fin 8) {i : Nat} (hlo : 32 ≤ i)
    (hi : i < 64) :
    (evalLocalOperand pub (highBitsOperand j)).getLsbD i = (pub j).getLsbD i := by
  simp only [highBitsOperand, evalLocalOperand, BitVec.getLsbD_xor]
  rw [getLsbD_pack64 _ ⟨i, hi⟩]
  simp only [hlo, ↓reduceIte]
  rw [← Array.foldl_toList]
  simp [BitVec.getLsbD_eq_getElem hi]

section Depth

variable {n : Nat} [NeZero n]

theorem evalPort_unfold (W : R1CS.Witness (system n).wordLog) (l : Fin n) (p : Fin 27) :
    (system n).evalPort W (portRef n l p) =
      evalLocalOperand
        ((system n).sliceWitness W ⟨0, by simp [system, regions]⟩ ⟨l.val, l.isLt⟩)
        (chip.io ⟨p.val, by show p.val < ports.length; rw [ports_length]; exact p.isLt⟩) := rfl

/-- Bit `k` of a port is bit `k` of its committed vector, below the port's length. -/
theorem evalPort_bit (W : R1CS.Witness (system n).wordLog) (l : Fin n) (p : Fin 27) {k : Nat}
    (hk : k < 64) :
    ((system n).evalPort W (portRef n l p)).getLsbD k =
      (decide (k < (portAt p).length) && committed W l (portAt p).id k) := by
  obtain ⟨hlane, hlow⟩ := ports_lane_low p
  rw [(evalPort_unfold W l p).trans (congrArg _ (chip_io p))]
  refine (lane_operandOfForms _ _ ⟨k, hk⟩).trans ?_
  simp only [hlane, hlow, Nat.zero_le, true_and, Nat.zero_add, Nat.add_zero, Nat.sub_zero]
  split
  · rename_i hlt
    simp [Form.eval, hlt, committed, Chip.decode]
    rfl
  · rename_i hlt
    simp [Form.eval, Form.zero, hlt]

/-- A port whose check pins it to the constant `c` reads `c`. -/
theorem constCheck_spec {pub : PublicInput 8} {W : R1CS.Witness (system n).wordLog} {l : Fin n}
    {p : Fin 27} {c : Nat} (h : (system n).evalIOCheck pub W (constCheck n l p c) = 0#64) :
    (system n).evalPort W (portRef n l p) = BitVec.ofNat 64 c :=
  (ChipSystem.evalPort_eq_public (system n) h).trans (evalLocalOperand_const _ _)

/-- Two ports joined by a check read the same word. -/
theorem linkCheck_spec {pub : PublicInput 8} {W : R1CS.Witness (system n).wordLog} {l : Nat}
    {hl : l + 1 < n} {k : Fin 8} (h : (system n).evalIOCheck pub W (linkCheck n l hl k) = 0#64) :
    (system n).evalPort W (portRef n ⟨l, by omega⟩ ⟨outputPort k, outputPort_lt k⟩) =
      (system n).evalPort W (portRef n ⟨l + 1, hl⟩ ⟨blockPort k, blockPort_lt k⟩) :=
  ChipSystem.evalPort_eq_of_pair (system n) h

/-- A port whose check reads public word `j` holds it in its low 32 bits. -/
theorem rootCheck_spec {pub : PublicInput 8} {W : R1CS.Witness (system n).wordLog} {k : Fin 8}
    (h : (system n).evalIOCheck pub W (rootCheck n k) = 0#64) {i : Nat} (hi : i < 32) :
    ((system n).evalPort W (portRef n (last n) ⟨outputPort k, outputPort_lt k⟩)).getLsbD i =
      (pub k).getLsbD i := by
  rw [ChipSystem.evalPort_eq_public (system n) h]
  exact evalLocalOperand_publicWord pub k hi

/-- A 32-bit port's word, from its port value. -/
theorem word_of_port {W : R1CS.Witness (system n).wordLog} {l : Fin n} {p : Fin 27} {id : Nat}
    (hp : portAt p = vectorPort id) :
    toWord 32 (committed W l id) = ((system n).evalPort W (portRef n l p)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, evalPort_bit W l p (by omega), hp]
  simp [hi, vectorPort]

theorem word_of_const {W : R1CS.Witness (system n).wordLog} {l : Fin n} {p : Fin 27} {id c : Nat}
    (hp : portAt p = vectorPort id)
    (hc : (system n).evalPort W (portRef n l p) = BitVec.ofNat 64 c) :
    toWord 32 (committed W l id) = BitVec.ofNat 32 c := by
  rw [word_of_port hp, hc]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-! ## Membership of the checks -/

theorem mem_ioChecks_of_inv (l : Fin n) {c : IOCheck 8 (regions n)}
    (h : c ∈ invocationChecks n l) : c ∈ (system n).ioChecks.toList := by
  show c ∈ ioChecks n
  exact List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, h⟩))

omit [NeZero n] in
theorem mem_cv (l : Fin n) (k : Fin 8) :
    constCheck n l ⟨cvPort k, cvPort_lt k⟩ (keyWord l k) ∈ invocationChecks n l := by
  simp only [invocationChecks]
  exact List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))

omit [NeZero n] in
theorem mem_tail (l : Fin n) :
    constCheck n l ⟨blockLengthPort, by decide⟩ 64 ∈ invocationChecks n l ∧
      constCheck n l ⟨flagsPort, by decide⟩ keyedFlags ∈ invocationChecks n l ∧
      constCheck n l ⟨narrowPort, by decide⟩ 0 ∈ invocationChecks n l := by
  simp only [invocationChecks]
  exact ⟨List.mem_append_right _ (by simp), List.mem_append_right _ (by simp),
    List.mem_append_right _ (by simp)⟩

omit [NeZero n] in
theorem mem_link (l : Nat) (h : l + 1 < n) (k : Fin 8) :
    linkCheck n l h k ∈ invocationChecks n ⟨l + 1, h⟩ := by
  simp only [invocationChecks]
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))

theorem mem_root (k : Fin 8) : rootCheck n k ∈ (system n).ioChecks.toList := by
  show rootCheck n k ∈ ioChecks n
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))

theorem mem_highBits (k : Fin 8) : highBitsCheck n k ∈ (system n).ioChecks.toList := by
  show highBitsCheck n k ∈ ioChecks n
  exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-! ## One layer -/

/-- What one invocation computes, given the checks that pin its inputs: the node above its
child and sibling, in the order its position bit says. -/
theorem layer {W : R1CS.Witness (system n).wordLog} {l : Fin n}
    (hHolds : compressionChip.Holds (committed W l))
    (hcv : ∀ k : Fin 8, toWord 32 (committed W l (cvId k)) = (domainKey (nodeDomain l))[k])
    (hlen : toWord 32 (committed W l blockLengthId) = 64#32)
    (hflags : toWord 32 (committed W l flagsId) = 0x1B#32)
    (hnarrow : committed W l swapNarrowId 0 = false) :
    (Vector.ofFn fun k => toWord 32 (committed W l (outputId k))) =
      (if committed W l swapWideId 0 then
        nodeHash l (Vector.ofFn fun k => toWord 32 (committed W l (siblingId k)))
          (Vector.ofFn fun k => toWord 32 (committed W l (childId k)))
      else
        nodeHash l (Vector.ofFn fun k => toWord 32 (committed W l (childId k)))
          (Vector.ofFn fun k => toWord 32 (committed W l (siblingId k)))) := by
  have hblock : (Vector.ofFn fun j : Fin 16 => toWord 32 (committed W l (blockId j))) =
      Vector.ofFn fun j : Fin 16 =>
        if h : j.val < 8 then
          (Vector.ofFn fun k => toWord 32 (committed W l (childId k)))[j.val]
        else
          (Vector.ofFn fun k =>
            toWord 32 (committed W l (siblingId k)))[j.val - 8]'(by omega) := by
    apply Vector.ext; intro j hj
    simp only [Vector.getElem_ofFn, childId, siblingId]
    split
    · rfl
    · congr 3; ext; simp; omega
  have hkey : (Vector.ofFn fun k => toWord 32 (committed W l (cvId k))) =
      domainKey (nodeDomain l) := by
    apply Vector.ext; intro i hi
    simpa using hcv ⟨i, hi⟩
  rw [compression_sound _ hHolds, hblock, hnarrow, swapBlock_halves, hkey, hlen, hflags]
  cases committed W l swapWideId 0 <;> simp [nodeHash_eq]

end Depth

/-! ## Soundness -/

variable (n : Nat) [NeZero n]

/-- Every witness that satisfies the chip system on public input `pub` holds a leaf, position
and path whose Merkle root, as the transaction statement defines it, is the root `pub` states. -/
theorem spec_of_satisfies (pub : PublicInput (system n).publicWords)
    (W : R1CS.Witness (system n).wordLog) (hsat : (system n).Satisfies pub W) :
    Spec n (rootOf n pub) (extract n W) := by
  obtain ⟨hchips, hchecks⟩ := ((system n).satisfies_iff pub W).mp hsat
  -- Each invocation's constraints hold.
  have hHolds : ∀ l : Fin n, compressionChip.Holds (committed W l) := fun l =>
    lower_sound compressionChip "blake3 compression" ports 8 8 compression_rowsFit _
      (hchips ⟨0, by simp [system, regions]⟩ ⟨l.val, l.isLt⟩)
  have check := fun c (hc : c ∈ (system n).ioChecks.toList) => hchecks c hc
  -- What the checks pin.
  have hcv : ∀ (l : Fin n) (k : Fin 8),
      toWord 32 (committed W l (cvId k)) = (domainKey (nodeDomain l))[k] := by
    intro l k
    rw [word_of_const (port_cv k) (constCheck_spec (check _ (mem_ioChecks_of_inv l (mem_cv l k))))]
    simp [keyWord]
  have htail : ∀ l : Fin n, toWord 32 (committed W l blockLengthId) = 64#32 ∧
      toWord 32 (committed W l flagsId) = 0x1B#32 ∧ committed W l swapNarrowId 0 = false := by
    intro l
    obtain ⟨m₁, m₂, m₃⟩ := mem_tail l
    refine ⟨word_of_const port_blockLength
        (constCheck_spec (check _ (mem_ioChecks_of_inv l m₁))),
      (word_of_const port_flags (constCheck_spec (check _ (mem_ioChecks_of_inv l m₂)))).trans
        (by decide), ?_⟩
    have := congrArg (·.getLsbD 0) (constCheck_spec (check _ (mem_ioChecks_of_inv l m₃)))
    rw [evalPort_bit W l _ (by decide), port_narrow] at this
    simpa [vectorPort] using this
  -- The layers.
  simp only [Spec, extract, Vector.toList_ofFn]
  refine (merkleRoot_chain
    (fun l => Vector.ofFn fun k => toWord 32 (committed W l (childId k)))
    (fun l => Vector.ofFn fun k => toWord 32 (committed W l (siblingId k)))
    (fun l => Vector.ofFn fun k => toWord 32 (committed W l (outputId k)))
    (fun l => committed W l swapWideId 0)
    (fun l => layer (hHolds l) (hcv l) (htail l).1 (htail l).2.1 (htail l).2.2)
    (fun l hl => by
      apply Vector.ext; intro k hk
      simp only [Vector.getElem_ofFn]
      have h :=
        linkCheck_spec (check _ (mem_ioChecks_of_inv ⟨l + 1, hl⟩ (mem_link l hl ⟨k, hk⟩)))
      rw [word_of_port (port_block ⟨k, hk⟩), word_of_port (port_output ⟨k, hk⟩)]
      exact congrArg (·.setWidth 32) h.symm)).trans ?_
  -- The last output is the root.
  apply Vector.ext; intro k hk
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := rootCheck_spec (check _ (mem_root ⟨k, hk⟩)) hi
  rw [evalPort_bit W (last n) _ (by omega), port_output ⟨k, hk⟩] at h
  simp only [vectorPort, show i < 32 from hi, decide_true, Bool.true_and] at h
  simp [h, rootOf, hi]
  rfl

theorem rootOf_encodePublic (root : Digest) : rootOf n (encodePublic n root) = root := by
  apply Vector.ext; intro k hk
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [rootOf, encodePublic, hi]

/-- A satisfiable public input is the encoding of the root it states: the checks pin each public
word's high 32 bits to zero. -/
theorem encodePublic_rootOf (pub : PublicInput (system n).publicWords)
    (W : R1CS.Witness (system n).wordLog) (hsat : (system n).Satisfies pub W) :
    encodePublic n (rootOf n pub) = pub := by
  obtain ⟨-, hchecks⟩ := ((system n).satisfies_iff pub W).mp hsat
  funext j
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : j.val < 8 := j.isLt
  by_cases hlo : i < 32
  · simp [encodePublic, rootOf, hlo, hi]
  · have h : evalLocalOperand (numWords := 8) pub (highBitsOperand ⟨j.val, hj⟩) = 0#64 :=
      hchecks _ (mem_highBits ⟨j.val, hj⟩)
    have h' := (evalLocalOperand_highBits pub ⟨j.val, hj⟩ (by omega) hi).symm.trans
      (congrArg (·.getLsbD i) h)
    simp only [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_zero] at h'
    simp [encodePublic, rootOf, hlo, hi]
    exact h'

/-- **Soundness of the Merkle path, at every depth and on every public input.** Every witness
that satisfies the chip system on public input `pub` holds a leaf, position and path whose
Merkle root, as the transaction statement defines it, is a root `pub` encodes. -/
theorem sound_of_satisfies (pub : PublicInput (system n).publicWords)
    (W : R1CS.Witness (system n).wordLog) (hsat : (system n).Satisfies pub W) :
    ∃ root, pub = encodePublic n root ∧ Spec n root (extract n W) :=
  ⟨rootOf n pub, (encodePublic_rootOf n pub W hsat).symm, spec_of_satisfies n pub W hsat⟩

/-- **Soundness of the Merkle path, as a reduction.** Every witness that satisfies the chip
system on the public input encoding `root` decodes to a leaf, position and path whose Merkle
root is `root`. -/
theorem sound : (reduction n).Sound (Spec n) := fun root W hsat =>
  ⟨extract n W, rfl, rootOf_encodePublic n root ▸ spec_of_satisfies n _ W hsat⟩

/-- The statement's note commitment tree has depth 32. -/
theorem sound_depth32 : (reduction 32).Sound (Spec 32) := sound 32

end Examples.MerklePath
