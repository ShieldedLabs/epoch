import Epoch.Gadgets.Membership
import Epoch.Proofs.Gadgets.MembershipKeys
import Epoch.Proofs.Gadgets.Blake3
import Epoch.Proofs.Gadgets.FieldValue
import Epoch.Proofs.Gadgets.ValueChecks

/-!
# Soundness of membership in the recovery tree

Where the constraints of `membership` hold, the note's value is zero or the specification's
root above its leaf is the anchor (`membership_spec`): `RecoveryJoinSplit.membershipRoot` of the
numbers `cmx` and `rho` hold, the position's bits and the siblings' bytes is the anchor's bytes.

Each tree hash is one compression (`treeHash_spec`), which is BLAKE3 `derive_key` of the two
children's 64 bytes under the context of the key (`digest_treeHashWords`); the keys are their
contexts' (`leafKey_eq`, `parentKeys_eq`); a field value's words are its 32 little-endian bytes
(`digest_fieldWords`); and the anchor check chip lets the root differ from the anchor only where
the value is zero (`anchorCheck_sound`).
-/

namespace Gadgets.Membership

open Arithmetization Arithmetization.Builder Gadgets.Blake3 Gadgets.FieldProduct

/-! ## The anchor check chip -/

/-- The chip's program: its named inputs, and the root XOR the anchor zero where the value is
not. -/
theorem anchorCheckProgram_spec :
    ChipSpec anchorCheckProgram (fun _ F v =>
      ∃ (value : Vec 64) (rootXorAnchor : Vector (Vec 32) 8),
        F.Input v "value" value ∧
        (∀ k : Fin 8,
          F.Input v ("root_xor_anchor" ++ "_" ++ toString k.val) rootXorAnchor[k]) ∧
        (F.word v value ≠ 0 → ∀ k : Fin 8, F.word v rootXorAnchor[k] = 0)) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold anchorCheckProgram
  refine ChipSpec.step (input_spec "value" 64) wf fun value s wf => ?_
  refine ChipSpec.step (inputs_spec "root_xor_anchor" 8 32) wf fun rootXorAnchor s wf => ?_
  refine ChipSpec.step (ValueChecks.isNonZero_spec 6 value) wf fun nonZero s wf => ?_
  refine ChipSpec.step (broadcast_spec nonZero 32) wf fun mask s wf => ?_
  refine ChipSpec.step (ChipSpec.ofFnM fun k : Fin 8 => assertAndZero_spec mask rootXorAnchor[k])
    wf fun _ s wf => ?_
  refine ChipSpec.done wf fun F v hvalue hinputs hnonZero hmask hrows => ?_
  refine ⟨value, rootXorAnchor, hvalue, hinputs, fun hne k => ?_⟩
  obtain ⟨i, hi, hbit⟩ := ValueChecks.exists_bit_of_word_ne_zero hne
  have hset : F.val v nonZero.expr 0 = true := hnonZero.mpr ⟨i, hi, hbit⟩
  refine ValueChecks.word_eq_zero_of_and fun j hj => ?_
  have := hrows k j hj
  rw [hmask, hset, Bool.true_and] at this
  exact this

theorem anchorCheckChip_sound : anchorCheckChip.Sound = true := anchorCheck.sound.2.1

/-- **Soundness of the anchor check chip.** If its constraints hold on committed vectors `v`
and the value is not zero, every word of the root XOR the anchor is zero. -/
theorem anchorCheck_sound (v : Nat → Bits) (h : anchorCheckChip.Holds v) :
    toWord 64 (v valueId) ≠ 0 → ∀ k : Fin 8, toWord 32 (v (rootXorAnchorId k)) = 0 := by
  obtain ⟨-, F, hF, value, rootXorAnchor, hvalue, hinputs, hroot⟩ :=
    anchorCheckProgram_spec.holds anchorCheckChip_eq.symm anchorCheckChip_sound v h
  have hsound := anchorCheckChip_sound
  rw [hvalue.word hF hsound] at hroot
  intro hne k
  show toWord 32 (v (anchorCheckChip.input ("root_xor_anchor" ++ "_" ++ toString k.val))) = 0
  rw [← (hinputs k).word hF hsound]
  exact hroot hne k

/-- **The anchor check, in a circuit program.** The value is zero or the root's words are the
anchor's. -/
theorem assertAnchor_spec (value : Value 64) (root anchor : Vector (Value 32) 8) :
    Spec (assertAnchor value root anchor) (fun _ env =>
      wordOf env value = 0 ∨ wordsOf env root = wordsOf env anchor) := by
  unfold assertAnchor
  refine Spec.seq (callTyped_spec anchorCheck _) fun _ => Spec.pure
    fun env ⟨k, _, hholds, hvalue, hdifference, _⟩ => ?_
  have hsound := anchorCheck_sound (fun id => env (.call k id)) hholds
  have hword : wordOf env value = toWord 64 (env (.call k valueId)) :=
    toWord_congr fun i hi => (hvalue 0 i hi).symm
  by_cases hzero : wordOf env value = 0
  · exact Or.inl hzero
  · refine Or.inr (Vector.ext fun j hj => ?_)
    have hj0 := hsound (hword ▸ hzero) ⟨j, hj⟩
    have hd := congrArg (·[j]) (wordsOf_of_inputs hdifference)
    simp only [wordsOf, Vector.getElem_ofFn, Fin.getElem_fin, wordOf_xor] at hd
    rw [hj0] at hd
    simpa [wordsOf] using BitVec.xor_eq_zero_iff.mp hd

/-! ## A tree hash, on words -/

/-- The hash of `left` then `right` under `key`, on words: one compression of their block, as
key material, with the block's flags. -/
def treeHashWords (key left right : Vector _root_.Blake3.Word 8) :
    Vector _root_.Blake3.Word 8 :=
  _root_.Blake3.chainingValue key (_root_.Blake3.block (left.toList ++ right.toList)) 0 64#32
    materialFlags

/-- **A tree hash is `derive_key`.** Under a context's key, the bytes of the hash of two 32-byte
values' words are BLAKE3 `derive_key` of their 64 bytes under the context. -/
theorem digest_treeHashWords (context : List _root_.Blake3.Byte)
    (left right : Vector _root_.Blake3.Word 8) :
    _root_.Blake3.digest (treeHashWords
        (_root_.Blake3.keyWords (_root_.Blake3.contextKey context)) left right) =
      _root_.Blake3.deriveKey context
        ((_root_.Blake3.digest left).toList ++ (_root_.Blake3.digest right).toList) := by
  have hlength : 4 * (left.toList ++ right.toList).length = 64 := by simp
  have hblocks : _root_.Blake3.blockCount 64 = 1 := by decide
  rw [_root_.Blake3.deriveKey, _root_.Blake3.toList_digest, _root_.Blake3.toList_digest,
    ← List.flatMap_append, _root_.Blake3.wordsOfBytes_flatMap,
    _root_.Blake3.length_flatMap_bytesOfWord, hlength,
    _root_.Blake3.hashWords_eq_foldl _ _ _ _ (by decide), hblocks]
  simp [treeHashWords, _root_.Blake3.chunkStep, hblocks, materialFlags, BitVec.or_assoc]

/-! ## Field values as bytes -/

/-- The bits of the number of `n` bits. -/
theorem testBit_number (f : Bits) : ∀ n i : Nat,
    (number f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [number]
  | n + 1, i => by
    have hlt := number_lt f n
    rcases Nat.lt_trichotomy i n with h | h | h
    · rw [number, Nat.add_comm]
      cases hf : f n
      · simp [testBit_number f n i, h, show i < n + 1 by omega]
      · simp only [Bool.toNat_true, Nat.one_mul]
        rw [Nat.testBit_two_pow_add_gt h, testBit_number f n i]
        simp [h, show i < n + 1 by omega]
    · subst h
      rw [number, Nat.add_comm]
      cases hf : f i
      · simp [Nat.testBit_lt_two_pow hlt]
      · simp only [Bool.toNat_true, Nat.one_mul]
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (number_lt f (n + 1))
        (Nat.pow_le_pow_right (by decide) h))]
      simp [show ¬ i < n + 1 by omega]

/-- Bit `p` of a field value's words, word `p / 32` and row `p % 32`, is bit `p` of its
number. -/
theorem eval_fieldWords (env : Env) (x : FieldValue) {p : Nat} (hp : p < 256) :
    ((fieldWords x)[p / 32]'(by omega)).term.eval env (p % 32) =
      (x.value env).testBit p := by
  have hrow : p % 32 < 32 := Nat.mod_lt _ (by decide)
  have hcases : p / 32 = 0 ∨ p / 32 = 1 ∨ p / 32 = 2 ∨ p / 32 = 3 ∨ p / 32 = 4 ∨ p / 32 = 5 ∨
      p / 32 = 6 ∨ p / 32 = 7 := by omega
  rw [FieldValue.value, FieldProduct.limbsValue, testBit_number]
  simp only [limbsBits]
  rcases hcases with h | h | h | h | h | h | h | h <;> simp only [h]
  · show (x.low[0].slice 0 32).term.eval env (p % 32) = _
    rw [eval_slice, show p / 64 = 0 by omega, show p % 64 = p % 32 by omega]
    simp [hrow, show p < 255 by omega]
  · show (x.low[0].slice 32 32).term.eval env (p % 32) = _
    rw [eval_slice, show p / 64 = 0 by omega, show p % 64 = 32 + p % 32 by omega]
    simp [hrow, show p < 255 by omega]
  · show (x.low[1].slice 0 32).term.eval env (p % 32) = _
    rw [eval_slice, show p / 64 = 1 by omega, show p % 64 = p % 32 by omega]
    simp [hrow, show p < 255 by omega]
  · show (x.low[1].slice 32 32).term.eval env (p % 32) = _
    rw [eval_slice, show p / 64 = 1 by omega, show p % 64 = 32 + p % 32 by omega]
    simp [hrow, show p < 255 by omega]
  · show (x.low[2].slice 0 32).term.eval env (p % 32) = _
    rw [eval_slice, show p / 64 = 2 by omega, show p % 64 = p % 32 by omega]
    simp [hrow, show p < 255 by omega]
  · show (x.low[2].slice 32 32).term.eval env (p % 32) = _
    rw [eval_slice, show p / 64 = 2 by omega, show p % 64 = 32 + p % 32 by omega]
    simp [hrow, show p < 255 by omega]
  · show (x.top[0].slice 0 32).term.eval env (p % 32) = _
    rw [eval_slice, show p / 64 = 3 by omega, show p % 64 = p % 32 by omega]
    simp [hrow, show p < 255 by omega]
  · show ((x.top[0].slice 32 31).slice 0 32).term.eval env (p % 32) = _
    rw [eval_slice, eval_slice, show p / 64 = 3 by omega, show p % 64 = 32 + p % 32 by omega]
    by_cases htop : p < 255
    · simp [hrow, htop, show p % 32 < 31 by omega]
    · simp [htop, show ¬ p % 32 < 31 by omega]

/-- **A field value's bytes.** The bytes of a field value's words are the 32 little-endian
bytes of its number. -/
theorem digest_fieldWords (env : Env) (x : FieldValue) :
    _root_.Blake3.digest (wordsOf env (fieldWords x)) =
      RecoveryJoinSplit.littleEndian 32 (x.value env) := by
  apply Vector.ext; intro i hi
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hbit := eval_fieldWords env x (p := 8 * i + k) (by omega)
  simp only [show (8 * i + k) / 32 = i / 4 by omega,
    show (8 * i + k) % 32 = 8 * (i % 4) + k by omega] at hbit
  simp only [_root_.Blake3.digest, RecoveryJoinSplit.littleEndian, Vector.getElem_ofFn,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, wordsOf,
    wordOf, getLsbD_toWord, show 8 * (i % 4) + k < 32 by omega,
    show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul], Nat.testBit_div_two_pow]
  rw [Nat.add_comm k]
  exact hbit

/-! ## A tree hash, in a circuit -/

/-- A key's constant words hold the key. -/
theorem wordsOf_keyConstants (env : Env) (key : Vector _root_.Blake3.Word 8) :
    wordsOf env (key.map fun word => Value.constant 32 word.toNat) = key := by
  apply Vector.ext; intro i hi
  simp [wordsOf, wordOf_constant]

/-- The block of two values' words is the block of the words they hold. -/
theorem wordsOf_children (env : Env) (left right : Vector (Value 32) 8) :
    wordsOf env (Vector.ofFn fun j : Fin 16 =>
        if h : j.val < 8 then left[j.val] else right[j.val - 8]) =
      _root_.Blake3.block ((wordsOf env left).toList ++ (wordsOf env right).toList) := by
  rw [block_halves]
  refine Vector.ext fun j hj => ?_
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  by_cases hlow : j < 8 <;>
    simp only [hlow, ↓reduceDIte, Fin.getElem_fin, Vector.getElem_ofFn]

/-- **One tree hash.** Its words are the hash of the two values' words under the key, in the
order the swap bit says. -/
theorem treeHash_spec (key : Vector _root_.Blake3.Word 8) (left right : Vector (Value 32) 8)
    (swap : Value 1) :
    Spec (treeHash key left right swap) (fun r env => wordsOf env r =
      if swap.term.eval env 0 then treeHashWords key (wordsOf env right) (wordsOf env left)
      else treeHashWords key (wordsOf env left) (wordsOf env right)) := by
  unfold treeHash
  refine (Gadgets.Blake3.compress_spec _ _ _ _ _).mono fun r env h => ?_
  have hflags : BitVec.ofNat 32 materialFlags.toNat = materialFlags := by simp
  rw [h, wordsOf_keyConstants, wordsOf_children, wordOf_constant, wordOf_constant, hflags]
  simp only [Swap.values, eval_constant, Nat.zero_testBit, Bool.and_false]
  rw [block_halves, swapBlock_halves]
  cases swap.term.eval env 0 <;> simp only [treeHashWords, Bool.false_eq_true, ↓reduceIte]

/-! ## Membership -/

/-- A node's bytes are the specification's node above its children's bytes. -/
theorem digest_parent (level : Fin 32) (left right : Vector _root_.Blake3.Word 8) :
    _root_.Blake3.digest (treeHashWords parentKeys[level] left right) =
      RecoveryJoinSplit.parentHash level.val (_root_.Blake3.digest left)
        (_root_.Blake3.digest right) := by
  rw [← parentKeys_eq level, digest_treeHashWords]
  rfl

/-- **Membership.** Where the constraints of `membership` hold, the value is zero or the
specification's root is the anchor: the root above the leaf of the numbers `cmx` and `rho` hold,
both below the base field's modulus, at the position whose bits the position's values hold, with
the siblings' bytes on the way up, is the anchor's bytes. -/
theorem membership_spec (cmx rho : FieldValue) (value : Value 64)
    (position : Vector (Value 1) 32) (siblings : Vector (Vector (Value 32) 8) 32)
    (anchor : Vector (Value 32) 8) :
    Spec (membership cmx rho value position siblings anchor) (fun _ env =>
      ∀ (commitmentX noteRho : Pallas.Base) (notePosition : BitVec 32),
        cmx.value env = commitmentX.val → rho.value env = noteRho.val →
        (∀ level : Fin 32,
          notePosition.getLsbD level.val = position[level].term.eval env 0) →
        wordOf env value = 0 ∨
          RecoveryJoinSplit.membershipRoot commitmentX noteRho notePosition
            (fun i => _root_.Blake3.digest (wordsOf env siblings[i])) =
          _root_.Blake3.digest (wordsOf env anchor)) := by
  unfold membership
  refine composite_spec ?_
  refine Spec.seq (treeHash_spec leafKey (fieldWords cmx) (fieldWords rho) _) fun leaf => ?_
  refine Spec.seq (Spec.foldlM (fun r env => wordsOf env r)
    (fun env node (level : Fin 32) =>
      if position[level].term.eval env 0 then
        treeHashWords parentKeys[level] (wordsOf env siblings[level]) node
      else treeHashWords parentKeys[level] node (wordsOf env siblings[level]))
    (fun node level => treeHash_spec parentKeys[level] node siblings[level] position[level])
    _ leaf) fun root => ?_
  refine (assertAnchor_spec value root anchor).mono
    fun _ env hanchor hroot hleaf commitmentX noteRho notePosition hcmx hrho hposition => ?_
  rcases hanchor with hzero | hequal
  · exact Or.inl hzero
  · refine Or.inr ?_
    have hleafHash : _root_.Blake3.digest (wordsOf env leaf) =
        RecoveryJoinSplit.leafHash commitmentX noteRho := by
      rw [hleaf, eval_constant, Nat.zero_testBit, Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← leafKey_eq, digest_treeHashWords, digest_fieldWords, digest_fieldWords, hcmx, hrho]
      rfl
    rw [← hequal, hroot, RecoveryJoinSplit.membershipRoot, ← hleafHash]
    refine List.foldl_hom _root_.Blake3.digest (H := fun node level => ?_)
    rw [hposition level]
    cases position[level].term.eval env 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact (digest_parent level _ _).symm

end Gadgets.Membership
