import Epoch.Gadgets.Transaction
import Epoch.Proofs.Gadgets.Blake3
import Epoch.Proofs.Spec.Transaction

/-!
# Soundness of the transaction statement's hashes

Each gadget of `Epoch/Gadgets/Transaction.lean` outputs, as words, its derived value as the
specification defines it, on the values its inputs hold: a 32-byte value is `Blake3.digest` of
its 8 words, and the diversifier the first 11 bytes of its 3 words.
-/

namespace Gadgets.Transaction

open Arithmetization Gadgets.Blake3

/-- The bytes of a vector of word values. -/
theorem flatMap_bytesOfWord_wordsOf (env : Env) {n : Nat}
    (v : Vector (Value 32) n) :
    (wordsOf env v).toList.flatMap _root_.Blake3.bytesOfWord =
      (v.toList.map (wordOf env)).flatMap _root_.Blake3.bytesOfWord := by
  congr 1
  apply List.ext_getElem (by simp); intro i h₁ h₂
  simp [wordsOf]

/-- A domain key's words are its key words. -/
theorem wordsOf_domainKeyValues (env : Env) (name : String) :
    wordsOf env (domainKeyValues name) =
      _root_.Blake3.keyWords (_root_.Transaction.domainKey name) := by
  apply Vector.ext; intro i hi
  simp [wordsOf, domainKeyValues, wordOf_constant]

/-- A domain key's words hold the key. -/
theorem digest_domainKeyValues (env : Env) (name : String) :
    _root_.Blake3.digest (wordsOf env (domainKeyValues name)) =
      _root_.Transaction.domainKey name := by
  rw [wordsOf_domainKeyValues, _root_.Blake3.digest_keyWords]

/-- The bytes of 8 word values: their digest's. -/
theorem toList_digest_wordsOf (env : Env) (v : Vector (Value 32) 8) :
    (_root_.Blake3.digest (wordsOf env v)).toList =
      (v.toList.map (wordOf env)).flatMap _root_.Blake3.bytesOfWord := by
  rw [_root_.Blake3.toList_digest, flatMap_bytesOfWord_wordsOf]

/-- **The incoming viewing key.** Its words hold `ivk = H_ivk(ak ‖ nk)`, of the values `ak` and
`nk` hold. -/
theorem incomingViewingKey_spec (ak nk : Vector (Value 32) 8) :
    Spec (incomingViewingKey ak nk) (fun r env => _root_.Blake3.digest (wordsOf env r) =
        _root_.Transaction.incomingViewingKey (_root_.Blake3.digest (wordsOf env ak))
          (_root_.Blake3.digest (wordsOf env nk))) := by
  unfold incomingViewingKey
  refine (keyedHash_spec _ _ 64 (by decide) (by simp)).mono fun r env hr => ?_
  rw [hr, digest_domainKeyValues, _root_.Transaction.incomingViewingKey,
    _root_.Transaction.domainHash, toList_digest_wordsOf, toList_digest_wordsOf]
  congr 1
  rw [List.map_append, List.flatMap_append, List.take_of_length_le (by
    rw [List.length_append, _root_.Blake3.length_flatMap_bytesOfWord,
      _root_.Blake3.length_flatMap_bytesOfWord]; simp)]

/-- **A paying key.** Its words hold `apk = H_apk(ivk ‖ d)`, of the value `ivk` holds and the
first 11 bytes the diversifier's words hold. -/
theorem payingKey_spec (ivk : Vector (Value 32) 8)
    (diversifier : Vector (Value 32) 3) :
    Spec (payingKey ivk diversifier) (fun r env => ∀ d : Vector _root_.Blake3.Byte 11,
        d.toList = ((wordsOf env diversifier).toList.flatMap _root_.Blake3.bytesOfWord).take 11 →
        _root_.Blake3.digest (wordsOf env r) =
          _root_.Transaction.payingKey (_root_.Blake3.digest (wordsOf env ivk)) d) := by
  unfold payingKey
  refine (keyedHash_spec _ _ 43 (by decide) (by simp)).mono fun r env hr d hd => ?_
  rw [hr, digest_domainKeyValues, _root_.Transaction.payingKey,
    _root_.Transaction.domainHash, hd, toList_digest_wordsOf]
  congr 1
  rw [List.map_append, List.flatMap_append, List.take_append,
    List.take_of_length_le (by rw [_root_.Blake3.length_flatMap_bytesOfWord]; simp),
    _root_.Blake3.length_flatMap_bytesOfWord, flatMap_bytesOfWord_wordsOf]
  simp

/-- **A note commitment.** Its words hold `cm = H_cm(apk ‖ LE_8(v) ‖ ρ ‖ rcm)`, of the values its
inputs hold. -/
theorem noteCommitment_spec (apk : Vector (Value 32) 8)
    (value : Value 64) (rho rcm : Vector (Value 32) 8) :
    Spec (noteCommitment apk value rho rcm) (fun r env => _root_.Blake3.digest (wordsOf env r) =
        _root_.Transaction.noteCommitment (_root_.Blake3.digest (wordsOf env apk))
          (wordOf env value) (_root_.Blake3.digest (wordsOf env rho))
          (_root_.Blake3.digest (wordsOf env rcm))) := by
  unfold noteCommitment
  refine (keyedHash_spec _ _ 104 (by decide) (by simp)).mono fun r env hr => ?_
  rw [hr, digest_domainKeyValues, _root_.Transaction.noteCommitment,
    _root_.Transaction.domainHash, _root_.Transaction.littleEndian_eight,
    toList_digest_wordsOf, toList_digest_wordsOf, toList_digest_wordsOf]
  congr 1
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, wordOf_slice env value (by decide :
      0 + 32 ≤ 64), wordOf_slice env value (by decide : 32 + 32 ≤ 64)]
  rw [List.take_of_length_le (by
    simp only [List.length_append, _root_.Blake3.length_flatMap_bytesOfWord]
    simp [_root_.Blake3.bytesOfWord])]

/-- **A nullifier.** Its words hold `nf = BLAKE3-keyed(nk, cm)`, of the values its inputs
hold. -/
theorem nullifier_spec (nk commitment : Vector (Value 32) 8) :
    Spec (nullifier nk commitment) (fun r env => _root_.Blake3.digest (wordsOf env r) =
        _root_.Transaction.nullifier (_root_.Blake3.digest (wordsOf env nk))
          (_root_.Blake3.digest (wordsOf env commitment))) := by
  unfold nullifier
  refine (keyedHash_spec _ _ 32 (by decide) (by simp)).mono fun r env hr => ?_
  rw [hr, _root_.Transaction.nullifier, toList_digest_wordsOf, List.take_of_length_le (by
    rw [_root_.Blake3.length_flatMap_bytesOfWord]; simp)]

end Gadgets.Transaction
