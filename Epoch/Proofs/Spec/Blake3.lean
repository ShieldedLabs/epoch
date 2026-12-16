import Epoch.Spec.Blake3

/-!
# BLAKE3 as circuits compute it

The specification hashes bytes, and a chunk by recursion on its blocks. A circuit hashes words,
and a chunk as a fold over the block indices, each block one compression from the chaining value
before it. This file proves the two agree: a message of at most one chunk is that fold
(`hashWords_eq_foldl`), and the keyed hash of bytes that are whole words is `hashWords` of the
words (`keyedHash_flatMap`). Bytes and words convert both ways (`wordsOfBytes_flatMap`,
`flatMap_wordsOfBytes`, and for 32 bytes `digest_keyWords` and `keyWords_digest`).
-/

namespace Blake3

/-- The number of blocks of a chunk of `len` bytes: one for the empty message. -/
abbrev blockCount (len : Nat) : Nat := max 1 ((len + 63) / 64)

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
      blockCount len ≤ fuel →
      chunkBlocks mode root counter fuel cv words len first =
        (List.range (blockCount len)).foldl (chunkStep mode root counter words len first) cv
  | 0, _, _, len, _, hfuel => by simp only [blockCount] at hfuel; omega
  | fuel + 1, cv, words, len, first, hfuel => by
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
        (by simp only [blockCount] at hfuel ⊢; omega), hB, List.range_succ_eq_map,
        List.foldl_cons, List.foldl_map, h0]
      have hfun : (fun x y => chunkStep mode root counter words len first x y.succ) =
          chunkStep mode root counter (words.drop 16) (len - 64) false :=
        funext fun x => funext fun y => hstep x y
      rw [hfun]

/-- **A message of at most one chunk is a fold of compressions**, one per block. -/
theorem hashWords_eq_foldl (key : Vector Word 8) (mode : Word) (words : List Word) (len : Nat)
    (h₁ : len ≤ 1024) :
    hashWords key mode words len =
      (List.range (blockCount len)).foldl (chunkStep mode ROOT 0 words len true) key := by
  rw [hashWords, subtree, dite_eq_left h₁]
  exact chunkBlocks_eq_foldl mode ROOT _ 16 key words len true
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

/-- Byte `j` of the bytes of words is byte `j mod 4` of word `j / 4`. -/
theorem getElem_flatMap_bytesOfWord : ∀ (ws : List Word) (j : Nat)
    (h : j < (ws.flatMap bytesOfWord).length),
    (ws.flatMap bytesOfWord)[j] =
      (ws[j / 4]'(by rw [length_flatMap_bytesOfWord] at h; omega)).extractLsb' (8 * (j % 4)) 8
  | [], j, h => by simp at h
  | w :: ws, j, h => by
    by_cases hj : j < 4
    · simp only [List.flatMap_cons]
      rw [List.getElem_append_left (by simp [bytesOfWord]; omega)]
      have : j / 4 = 0 := by omega
      simp only [this, List.getElem_cons_zero, Nat.mod_eq_of_lt hj]
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    · simp only [List.flatMap_cons]
      rw [List.getElem_append_right (by simp [bytesOfWord]; omega)]
      have hl : (bytesOfWord w).length = 4 := rfl
      simp only [hl]
      rw [getElem_flatMap_bytesOfWord ws (j - 4)]
      obtain ⟨m, hm⟩ : ∃ m, j / 4 = m + 1 := ⟨j / 4 - 1, by omega⟩
      have e1 : (j - 4) / 4 = m := by omega
      have e2 : (j - 4) % 4 = j % 4 := by omega
      simp only [e1, e2, hm, List.getElem_cons_succ]

/-- An output's bytes are its words' little-endian bytes, in order. -/
theorem toList_digest (d : Vector Word 8) : (digest d).toList = d.toList.flatMap bytesOfWord := by
  apply List.ext_getElem (by simp only [Vector.length_toList, length_flatMap_bytesOfWord])
  intro j h₁ h₂
  rw [getElem_flatMap_bytesOfWord]
  simp [digest]

/-- The words of an output's bytes are the output. -/
theorem keyWords_digest (d : Vector Word 8) : keyWords (digest d) = d := by
  apply Vector.ext; intro i hi
  simp only [keyWords, digest, Vector.getElem_ofFn]
  have e0 : (4 * i) / 4 = i := by omega
  have e1 : (4 * i + 1) / 4 = i := by omega
  have e2 : (4 * i + 2) / 4 = i := by omega
  have e3 : (4 * i + 3) / 4 = i := by omega
  simp only [e0, e1, e2, e3, show (4 * i) % 4 = 0 by omega, show (4 * i + 1) % 4 = 1 by omega,
    show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 3) % 4 = 3 by omega]
  exact wordOfBytes_bytesOfWord _

/-- 32 bytes are the bytes of their words. -/
theorem digest_keyWords (k : Vector Byte 32) : digest (keyWords k) = k := by
  apply Vector.ext; intro j hj
  simp only [keyWords, digest, Vector.getElem_ofFn]
  have hb := bytesOfWord_wordOfBytes (k[4 * (j / 4)]'(by omega)) (k[4 * (j / 4) + 1]'(by omega))
    (k[4 * (j / 4) + 2]'(by omega)) (k[4 * (j / 4) + 3]'(by omega))
  simp only [bytesOfWord, List.cons.injEq, and_true] at hb
  obtain ⟨h0, h1, h2, h3⟩ := hb
  have : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp only [h] <;>
    first
    | (rw [h0]; congr 1; omega)
    | (rw [h1]; congr 1; omega)
    | (rw [h2]; congr 1; omega)
    | (rw [h3]; congr 1; omega)

/-- **The keyed hash of whole words.** The keyed hash of bytes that are words' bytes is
`hashWords` of the words. -/
theorem keyedHash_flatMap (key : Vector Byte 32) (ws : List Word) :
    keyedHash key (ws.flatMap bytesOfWord) =
      digest (hashWords (keyWords key) KEYED_HASH ws (4 * ws.length)) := by
  rw [keyedHash, wordsOfBytes_flatMap, length_flatMap_bytesOfWord]

/-! ## Messages of any length -/

/-- The first `k` bytes of a word, 1 to 3 of them, whose bits from `8 k` are zero, are the
word's. -/
theorem wordsOfBytes_take_bytesOfWord (w : Word) {k : Nat} (h₀ : 0 < k) (h₄ : k < 4)
    (hz : ∀ i, 8 * k ≤ i → i < 32 → w.getLsbD i = false) :
    wordsOfBytes ((bytesOfWord w).take k) = [w] := by
  have zero : ∀ j, (0 : Byte).getLsbD j = false := fun j => by simp
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals
    simp only [bytesOfWord, List.take, wordsOfBytes, List.cons.injEq, and_true]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [wordOfBytes, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', zero]
    repeat' split
    all_goals first
      | (simp only [decide_true, Bool.true_and]; congr 1; omega)
      | (symm; exact hz i (by omega) hi)
      | (simp; omega)
      | (simp only [show i - 8 < 8 from by omega, decide_true, Bool.true_and]; congr 1; omega)
      | (simp only [show i - 8 - 8 < 8 from by omega, decide_true, Bool.true_and]; congr 1; omega)

/-- The bytes of a list of words, all but the first `len` of them zero, have the words as their
little-endian words: `ws` holds `len` bytes, one word per 4 bytes, and the unused bytes of a
partial last word are zero. -/
theorem wordsOfBytes_take_flatMap : ∀ (ws : List Word) (len : Nat),
    ws.length = (len + 3) / 4 →
    (len % 4 ≠ 0 → ∀ i, 8 * (len % 4) ≤ i → i < 32 → (ws.getD (len / 4) 0).getLsbD i = false) →
    wordsOfBytes ((ws.flatMap bytesOfWord).take len) = ws
  | [], len, _, _ => by simp [wordsOfBytes]
  | w :: rest, len, hlen, hz => by
    by_cases h4 : len < 4
    · have hrest : rest = [] := by
        apply List.eq_nil_of_length_eq_zero; simp at hlen; omega
      subst hrest
      have hpos : 0 < len := by simp at hlen; omega
      have hw := hz (by omega)
      simp only [List.getD_eq_getElem?_getD, show len / 4 = 0 by omega] at hw
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact wordsOfBytes_take_bytesOfWord w hpos h4 fun i h₁ h₂ => by
        simpa [show len % 4 = len by omega] using hw i (by omega) h₂
    · have hb : bytesOfWord w = [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8,
          w.extractLsb' 24 8] := rfl
      rw [List.flatMap_cons, hb, show len = (len - 4) + 4 by omega]
      simp only [List.cons_append, List.take_succ_cons, List.nil_append]
      rw [wordsOfBytes, wordOfBytes_bytesOfWord]
      congr 1
      refine wordsOfBytes_take_flatMap rest (len - 4) (by simp at hlen; omega) fun hm i h₁ h₂ => ?_
      have := hz (by omega) i (by omega) h₂
      rwa [show len / 4 = (len - 4) / 4 + 1 by omega, List.getD_cons_succ] at this

theorem length_take_flatMap_bytesOfWord (ws : List Word) {len : Nat}
    (hlen : ws.length = (len + 3) / 4) : ((ws.flatMap bytesOfWord).take len).length = len := by
  rw [List.length_take, length_flatMap_bytesOfWord]; omega

end Blake3
