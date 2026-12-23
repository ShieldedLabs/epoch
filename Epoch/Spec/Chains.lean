import Epoch.Spec.Blake3
import Epoch.Spec.R1CS

/-!
# What the chains circuit proves

The verification of one one-time signature of the signature scheme (`specs/signature`,
section 7, step 3), with 4 chains in place of 64 and a key of 32 bytes: the digest of a public
message and a private counter gives four digits of two bits, which must sum to 6; chain `i` is
walked from the signature's value, at the position its digit gives, to position 3; and the
hash of the four chain ends is the public key. The leaf the signature is under is private, and
is part of the key of every hash.

Values are in 32-bit words, as the hash takes them. The public input is the seed's, the
message's and the key's words, two per 64-bit public word.
-/

namespace Examples.Chains

/-- The number of chains. -/
abbrev chains : Nat := 4

/-- What the digits must sum to. -/
abbrev digitSum : Nat := 6

/-- What is public: the seed and the message, 16 bytes each, and the key, 32 bytes. -/
structure Statement where
  /-- The public seed. -/
  seed : Vector Blake3.Word 4
  /-- The message signed. -/
  message : Vector Blake3.Word 4
  /-- The one-time public key. -/
  key : Vector Blake3.Word 8

/-- A private witness: a one-time signature and the leaf it is under. -/
structure Signature where
  /-- The leaf the signature is under. -/
  leaf : BitVec 16
  /-- The counter hashed with the message. -/
  counter : Blake3.Word
  /-- Each chain's value. -/
  values : Vector (Vector Blake3.Word 4) chains

/-- The words of the hash address of type `type` under leaf `leaf`, with fields `a` and `b`,
at layer 0 of tree 0. -/
def addressWords (type : Nat) (leaf a : BitVec 16) (b : Blake3.Word) : Vector Blake3.Word 4 :=
  #v[BitVec.ofNat 32 type, leaf.zeroExtend 32 <<< 16, a.zeroExtend 32 ||| b <<< 16, b >>> 16]

/-- The tweakable hash of a message of `length` bytes, at most 64, whose words begin `words`,
under `seed` and the address whose words are `adrs`. -/
def tweak (seed adrs : Vector Blake3.Word 4) (words : List Blake3.Word) (length : Nat) :
    Vector Blake3.Word 8 :=
  Blake3.chainingValue (seed ++ adrs) (Blake3.block words) 0 (BitVec.ofNat 32 length)
    (Blake3.KEYED_HASH ||| Blake3.CHUNK_START ||| (Blake3.CHUNK_END ||| Blake3.ROOT))

/-- The digits of a signature on a statement's message: the low bits of the digest of the
message and the counter, two to a digit. -/
def digits (x : Statement) (w : Signature) : Vector (BitVec 2) chains :=
  Vector.ofFn fun i =>
    ((tweak x.seed (addressWords 3 w.leaf 0 0) (x.message.toList ++ [w.counter]) 20)[0]).extractLsb'
      (2 * i.val) 2

/-- The value of chain `chain` after the step at `position`, from `value` before it: the first
16 bytes of the step's hash. -/
def stepValue (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain position : Nat)
    (value : Vector Blake3.Word 4) : Vector Blake3.Word 4 :=
  let hash := tweak seed (addressWords 4 leaf (BitVec.ofNat 16 chain) (BitVec.ofNat 32 position))
    value.toList 16
  #v[hash[0], hash[1], hash[2], hash[3]]

/-- The end of chain `chain`, at position 3, from `value` at position `position`. -/
def chainEnd (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain position : Nat)
    (value : Vector Blake3.Word 4) : Vector Blake3.Word 4 :=
  (List.range' position (3 - position)).foldl (fun v j => stepValue seed leaf chain j v) value

/-- The relation the statement proves: the digits sum to `digitSum`, and the hash of the
chains' ends, each from the signature's value at its digit, is the key. -/
def Relation (x : Statement) (w : Signature) : Prop :=
  ((digits x w).toList.map (·.toNat)).sum = digitSum ∧
    tweak x.seed (addressWords 5 w.leaf 0 0)
      ((List.ofFn fun i : Fin chains =>
        (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i]).toList).flatten) 64 = x.key

/-- The number of bits a signature is written as. -/
def signatureBitCount : Nat := 48 + 128 * chains

/-- A signature, as bits: the leaf's 16, the counter's 32, then each chain's value, 128. -/
def signatureBits (w : Signature) (i : Nat) : Bool :=
  if i < 16 then w.leaf.getLsbD i
  else if i < 48 then w.counter.getLsbD (i - 16)
  else if h : (i - 48) / 128 < chains then
    (w.values[(i - 48) / 128][(i - 48) % 128 / 32]'(by omega)).getLsbD ((i - 48) % 32)
  else false

/-- The public input of a statement: its 32-bit words, a pair to a public word, low half
first: the seed, the message, then the key. -/
def encodePublic (x : Statement) : R1CS.PublicInput 8 :=
  fun j =>
    let words := x.seed.toList ++ x.message.toList ++ x.key.toList
    words.getD (2 * j.val + 1) 0 ++ words.getD (2 * j.val) 0

end Examples.Chains
