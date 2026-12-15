import Epoch.Spec.Blake3

/-!
# BLAKE3 as circuits compute it

The specification hashes bytes, and a chunk by recursion on its blocks. A circuit hashes words,
and a chunk as a fold over the block indices, each block one compression from the chaining value
before it. This file proves the two agree: a message of at most one chunk is that fold
(`hashWords_eq_foldl`), and the keyed hash of bytes that are whole words is `hashWords` of the
words (`keyedHash_flatMap`). Bytes and words convert both ways (`wordsOfBytes_flatMap`,
`flatMap_wordsOfBytes`).
-/

namespace Blake3

/-- The number of blocks of a message of `len` bytes, at least one. -/
abbrev blockCount (len : Nat) : Nat := (len + 63) / 64

/-- Compressing block `i` of a chunk of `len` bytes, from chaining value `cv`: its 16 words from
`words`, its length, and its flags, the chunk's first block's with `CHUNK_START` if `first`, and
the last block's with `CHUNK_END` and `root`. -/
def chunkStep (mode root : Word) (counter : BitVec 64) (words : List Word) (len : Nat)
    (first : Bool) (cv : Vector Word 8) (i : Nat) : Vector Word 8 :=
  chainingValue cv (block (words.drop (16 * i))) counter
    (BitVec.ofNat 32 (if i + 1 = blockCount len then len - 64 * i else 64))
    (mode ||| (if first && i == 0 then CHUNK_START else 0) |||
      (if i + 1 = blockCount len then CHUNK_END ||| root else 0))

theorem chunkBlocks_eq_foldl (mode root : Word) (counter : BitVec 64) :
    ∀ (fuel : Nat) (cv : Vector Word 8) (words : List Word) (len : Nat) (first : Bool),
      0 < len → blockCount len ≤ fuel →
      chunkBlocks mode root counter fuel cv words len first =
        (List.range (blockCount len)).foldl (chunkStep mode root counter words len first) cv
  | 0, _, _, len, _, hlen, hfuel => by simp only [blockCount] at hfuel; omega
  | fuel + 1, cv, words, len, first, hlen, hfuel => by
    by_cases h64 : len ≤ 64
    · have hB : blockCount len = 1 := by simp only [blockCount]; omega
      rw [chunkBlocks, ite_eq_left h64, hB]
      simp [chunkStep, hB, BitVec.or_assoc]
    · have hB : blockCount len = blockCount (len - 64) + 1 := by simp only [blockCount]; omega
      -- Block `i + 1` of the chunk is block `i` of the rest.
      have hstep : ∀ cv i, chunkStep mode root counter words len first cv (i + 1) =
          chunkStep mode root counter (words.drop 16) (len - 64) false cv i := by
        intro cv i
        have e1 : words.drop (16 * (i + 1)) = (words.drop 16).drop (16 * i) := by
          rw [List.drop_drop]; congr 1; omega
        have e2 : (i + 1 + 1 = blockCount len) = (i + 1 = blockCount (len - 64)) := by
          rw [hB]; simp
        have e3 : len - 64 * (i + 1) = len - 64 - 64 * i := by omega
        have e4 : (first && (i + 1 == 0)) = (false && (i == 0)) := by simp
        simp only [chunkStep, e1, e2, e3, e4]
      -- Block 0 is the chunk's first, and not its last.
      have h0 : chunkStep mode root counter words len first cv 0 =
          chainingValue cv (block words) counter 64#32
            (mode ||| if first then CHUNK_START else 0) := by
        have hlast : ¬ (0 + 1 = blockCount len) := by rw [hB]; simp only [blockCount]; omega
        unfold chunkStep
        have hz : ∀ x : Word, (x ||| 0) = x := fun x => by simp
        rw [ite_eq_right hlast, ite_eq_right hlast, Nat.mul_zero, List.drop_zero, hz]
        simp only [beq_self_eq_true, Bool.and_true]
      rw [chunkBlocks, ite_eq_right h64, chunkBlocks_eq_foldl mode root counter fuel _ _ _ _
        (by omega) (by simp only [blockCount] at hfuel ⊢; omega), hB, List.range_succ_eq_map,
        List.foldl_cons, List.foldl_map, h0]
      have hfun : (fun x y => chunkStep mode root counter words len first x y.succ) =
          chunkStep mode root counter (words.drop 16) (len - 64) false :=
        funext fun x => funext fun y => hstep x y
      rw [hfun]

/-- **A message of at most one chunk is a fold of compressions**, one per block. -/
theorem hashWords_eq_foldl (key : Vector Word 8) (mode : Word) (words : List Word) (len : Nat)
    (h₀ : 0 < len) (h₁ : len ≤ 1024) :
    hashWords key mode words len =
      (List.range (blockCount len)).foldl (chunkStep mode ROOT 0 words len true) key := by
  rw [hashWords, subtree, dite_eq_left h₁]
  exact chunkBlocks_eq_foldl mode ROOT _ 16 key words len true h₀
    (by simp only [blockCount]; omega)

/-! ## Bytes and words -/

theorem wordOfBytes_bytesOfWord (w : Word) :
    wordOfBytes (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)
      = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOfBytes, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h₁ : i < 8
  · simp [h₁]
  by_cases h₂ : i - 8 < 8
  · simp [h₁, h₂, show 8 + (i - 8) = i by omega]
  by_cases h₃ : i - 8 - 8 < 8
  · simp [h₁, h₂, h₃, show 16 + (i - 8 - 8) = i by omega]
  simp [h₁, h₂, h₃, show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

theorem bytesOfWord_wordOfBytes (b₀ b₁ b₂ b₃ : Byte) :
    bytesOfWord (wordOfBytes b₀ b₁ b₂ b₃) = [b₀, b₁, b₂, b₃] := by
  simp only [bytesOfWord, wordOfBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and] <;>
    repeat' split
  all_goals first | (exfalso; omega) | (congr 1; omega)

/-- The words of the bytes of words are the words. -/
theorem wordsOfBytes_flatMap (ws : List Word) :
    wordsOfBytes (ws.flatMap bytesOfWord) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, bytesOfWord, List.cons_append, List.nil_append]
    rw [wordsOfBytes, ih, wordOfBytes_bytesOfWord]

/-- The bytes of the words of bytes that are whole words are the bytes. -/
theorem flatMap_wordsOfBytes : ∀ (bs : List Byte), bs.length % 4 = 0 →
    (wordsOfBytes bs).flatMap bytesOfWord = bs
  | [], _ => rfl
  | [_], h | [_, _], h | [_, _, _], h => by simp at h
  | b₀ :: b₁ :: b₂ :: b₃ :: rest, h => by
    rw [wordsOfBytes, List.flatMap_cons, bytesOfWord_wordOfBytes,
      flatMap_wordsOfBytes rest (by simp at h; omega)]
    rfl

theorem length_flatMap_bytesOfWord (ws : List Word) :
    (ws.flatMap bytesOfWord).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bytesOfWord, ih]; omega

theorem length_digestBytes (d : Vector Word 8) : (digestBytes d).length = 32 := by
  rw [digestBytes, length_flatMap_bytesOfWord]; simp

theorem keyWords_digestBytes (d : Vector Word 8) : keyWords (digestBytes d) = d := by
  apply Vector.ext; intro i hi
  simp [keyWords, digestBytes, wordsOfBytes_flatMap]

/-- 32 bytes are the bytes of their words. -/
theorem digestBytes_keyWords {bs : List Byte} (h : bs.length = 32) :
    digestBytes (keyWords bs) = bs := by
  have hw : (wordsOfBytes bs).length = 8 := by
    have := congrArg List.length (flatMap_wordsOfBytes bs (by omega))
    rw [length_flatMap_bytesOfWord, h] at this; omega
  have hk : (keyWords bs).toList = wordsOfBytes bs := by
    apply List.ext_getElem (by simp [hw]); intro i h₁ h₂
    simp [keyWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  rw [digestBytes, hk, flatMap_wordsOfBytes bs (by omega)]

/-- **The keyed hash of whole words.** The keyed hash of bytes that are words' bytes is
`hashWords` of the words. -/
theorem keyedHash_flatMap (key : List Byte) (ws : List Word) :
    keyedHash key (ws.flatMap bytesOfWord) =
      digestBytes (hashWords (keyWords key) KEYED_HASH ws (4 * ws.length)) := by
  rw [keyedHash, wordsOfBytes_flatMap, length_flatMap_bytesOfWord]

end Blake3
