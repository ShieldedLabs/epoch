import Epoch.Gadgets.Compression
import Epoch.Spec.Transaction.Tree

/-!
# The transaction statement's hashes in circuits

BLAKE3 `keyed_hash` of a message of at most one chunk, 1,024 bytes: one call of the compression
chip per block, each from the chaining value before it. And the hashes of the transaction
statement with it: the incoming viewing key, a paying key, a note commitment and a nullifier. A
32-byte value is its 8 little-endian words.
-/

namespace Gadgets.Blake3

open Arithmetization

/-- A 32-byte value: its 8 little-endian words. -/
abbrev DigestValue := Vector (Value 32) 8

/-- The key of domain `name`, as constant words. -/
def domainKeyValues (name : String) : Vector (Value 32) 8 :=
  (_root_.Blake3.keyWords (_root_.Transaction.domainKey name)).map fun word =>
    Value.constant 32 word.toNat

/-- The number of blocks of a message of `length` bytes. -/
def blocksOf (length : Nat) : Nat := max 1 ((length + 63) / 64)

/-- The flags of block `i` of the keyed hash of a message of `length` bytes. -/
def blockFlags (length i : Nat) : _root_.Blake3.Word :=
  _root_.Blake3.KEYED_HASH ||| (if i = 0 then _root_.Blake3.CHUNK_START else 0) |||
    (if i + 1 = blocksOf length then _root_.Blake3.CHUNK_END ||| _root_.Blake3.ROOT else 0)

/-- Block `i` of the keyed hash of a message of `length` bytes, given as its little-endian
words, the last zero above the message: a compression from the chaining value `cv`. -/
def hashBlock (message : List (Value 32)) (length : Nat) (cv : DigestValue) (i : Nat) :
    CircuitM DigestValue :=
  call compression (cv,
    Vector.ofFn fun j : Fin 16 => message.getD (16 * i + j.val) (Value.constant 32 0),
    Value.constant 64 0,
    Value.constant 32 (if i + 1 = blocksOf length then length - 64 * i else 64),
    Value.constant 32 (blockFlags length i).toNat)

/-- BLAKE3 `keyed_hash` under `key` of a message of `length` bytes, at most 1,024, given as its
little-endian words, the last zero above the message. -/
def keyedHash (key : DigestValue) (message : List (Value 32)) (length : Nat) :
    CircuitM DigestValue :=
  (List.range (blocksOf length)).foldlM (hashBlock message length) key

/-- `ivk = H_ivk(ak ‖ nk)`. -/
def incomingViewingKey (ak nk : DigestValue) : CircuitM DigestValue :=
  keyedHash (domainKeyValues "ivk") (ak.toList ++ nk.toList) 64

/-- The three words of an 11-byte diversifier: its bytes, and a byte of zeros. -/
def diversifierWords (d : Value 88) : List (Value 32) :=
  [d.slice 0 32, d.slice 32 32, d.place 64 24 0 32]

/-- The 11 bytes of a diversifier held as 88 bits, the first lowest. -/
def diversifierBytes (d : BitVec 88) : Vector _root_.Blake3.Byte 11 :=
  Vector.ofFn fun k => d.extractLsb' (8 * k.val) 8

/-- A diversifier's 11 bytes as 88 bits, the first lowest. -/
def diversifierWord (d : Vector _root_.Blake3.Byte 11) : BitVec 88 :=
  toWord 88 fun i => (d.toList.getD (i / 8) 0).getLsbD (i % 8)

/-- `apk = H_apk(ivk ‖ d)`. The diversifier is one value of 88 bits, its first byte lowest. -/
def payingKey (ivk : DigestValue) (diversifier : Value 88) : CircuitM DigestValue :=
  keyedHash (domainKeyValues "apk") (ivk.toList ++ diversifierWords diversifier) 43

/-- `cm = H_cm(apk ‖ LE_8(v) ‖ ρ ‖ rcm)`. -/
def noteCommitment (apk : DigestValue) (value : Value 64) (rho rcm : DigestValue) :
    CircuitM DigestValue :=
  keyedHash (domainKeyValues "cm")
    (apk.toList ++ [value.slice 0 32, value.slice 32 32] ++ rho.toList ++ rcm.toList) 104

/-- `nf = BLAKE3-keyed(nk, cm)`. -/
def nullifier (nk commitment : DigestValue) : CircuitM DigestValue :=
  keyedHash nk commitment.toList 32

end Gadgets.Blake3
