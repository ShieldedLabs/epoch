import Epoch.Spec.Blake3

/-!
# A chunk is a fold of compressions

The specification hashes a chunk by recursion on its blocks (`chunkBlocks`). A circuit hashes it
as a fold over the block indices, each block one compression from the chaining value before it.
This file proves the two agree, for every message of at most one chunk: `hashWords_eq_foldl`.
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

end Blake3
