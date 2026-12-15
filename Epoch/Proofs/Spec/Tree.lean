import Epoch.Spec.Transaction.Tree

/-!
# The tree's hash is BLAKE3 on bytes

The tree's specification hashes words: a node is `hashWords` of its children's 16 words. This
file proves that is the byte-level BLAKE3 the protocol names: each node is BLAKE3 `keyed_hash`
of its children's 64 bytes, under the key `BLAKE3("pqzcash.v0." ‖ "node." ‖ l)`.
-/

namespace Transaction

open Blake3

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

theorem wordsOfBytes_flatMap (ws : List Word) :
    wordsOfBytes (ws.flatMap bytesOfWord) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, bytesOfWord, List.cons_append, List.nil_append]
    rw [wordsOfBytes, ih, wordOfBytes_bytesOfWord]

theorem length_flatMap_bytesOfWord (ws : List Word) :
    (ws.flatMap bytesOfWord).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bytesOfWord, ih]; omega

theorem keyWords_digestBytes (d : Digest) : keyWords (digestBytes d) = d := by
  apply Vector.ext; intro i hi
  simp [keyWords, digestBytes, wordsOfBytes_flatMap]

/-- A domain's key is BLAKE3 `hash` of its name's bytes. -/
theorem digestBytes_domainKey (name : String) :
    digestBytes (domainKey name) = Blake3.hash (utf8 ("pqzcash.v0." ++ name)) := rfl

/-- A node is BLAKE3 `keyed_hash` of its children's 64 bytes, under the key of `node.l`. -/
theorem digestBytes_nodeHash (l : Nat) (left right : Digest) :
    digestBytes (nodeHash l left right) =
      keyedHash (Blake3.hash (utf8 ("pqzcash.v0." ++ nodeDomain l)))
        (digestBytes left ++ digestBytes right) := by
  have hbytes : digestBytes left ++ digestBytes right =
      (left.toList ++ right.toList).flatMap bytesOfWord := by
    simp [digestBytes, List.flatMap_append]
  have hlen : (digestBytes left ++ digestBytes right).length = 64 := by
    rw [hbytes, length_flatMap_bytesOfWord]; simp
  rw [← digestBytes_domainKey, keyedHash, keyWords_digestBytes, hlen, hbytes,
    wordsOfBytes_flatMap]
  rfl

end Transaction
