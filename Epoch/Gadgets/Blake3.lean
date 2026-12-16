import Epoch.Gadgets.Compression
import Epoch.Arithmetization.Log
import Epoch.Spec.Transaction.Tree

/-!
# BLAKE3 in circuits

The circuit gadgets that hash with the compression chip (`Epoch/Gadgets/Compression.lean`).
-/

namespace Gadgets.Blake3

open Arithmetization Arithmetization.Builder

/-! ## In a circuit

Every hash of a circuit is calls of the compression chip. -/

/-- The conditional swap a compression applies to its block. -/
inductive Swap where
  /-- Both swap bits pinned to 0. -/
  | none
  /-- Words 0–7 with words 8–15 when the bit is 1. -/
  | wide (bit : Value 1)
  /-- Words 0–3 with words 4–7 when the bit is 1. -/
  | narrow (bit : Value 1)

/-- The wide and narrow swap bits of a call: the bit `swap` uses, and the other pinned to 0. -/
def Swap.values (swap : Swap) : Value 1 × Value 1 :=
  let zero := Value.constant 1 0
  match swap with
  | .none => (zero, zero)
  | .wide bit => (bit, zero)
  | .narrow bit => (zero, bit)

/-- One compression: the chaining value from `cv` and `block`, with `swap` on the block. -/
def compress (cv : Vector (Value 32) 8) (block : Vector (Value 32) 16)
    (blockLength flags : Value 32) (swap : Swap) : CircuitM (Vector (Value 32) 8) := do
  let outputs ← callTyped compression
    (cv, block, #v[blockLength], #v[flags], #v[swap.values.1], #v[swap.values.2], ())
  return outputs.1

/-- The flags of block `index` of `blocks`, in keyed hashing. -/
def blockFlags (index blocks : Nat) : Nat :=
  (_root_.Blake3.KEYED_HASH ||| (if index = 0 then _root_.Blake3.CHUNK_START else 0) |||
    (if index + 1 = blocks then _root_.Blake3.CHUNK_END ||| _root_.Blake3.ROOT else 0)).toNat

/-- Block `index` of a message held as words: its 16 words from `16 * index`, zero-padded. -/
def blockValues (message : List (Value 32)) (index : Nat) : Vector (Value 32) 16 :=
  let words := (message.drop (index * 16)).take 16
  Vector.ofFn fun i : Fin 16 => words.getD i.val (Value.constant 32 0)

/-- The length in bytes of block `index` of `blocks`, of a message of `length` bytes. -/
def blockLength (length blocks index : Nat) : Nat :=
  if index + 1 = blocks then length - index * 64 else 64

/-- Compresses block `index` of `blocks` from chaining value `cv`, with `swap` on the first
block. -/
def hashBlock (message : List (Value 32)) (length blocks : Nat) (swap : Swap)
    (cv : Vector (Value 32) 8) (index : Nat) : CircuitM (Vector (Value 32) 8) :=
  compress cv (blockValues message index)
    (Value.constant 32 (blockLength length blocks index))
    (Value.constant 32 (blockFlags index blocks)) (if index = 0 then swap else .none)

/-- The keyed hash of a message of `length` bytes, at most one chunk, held as little-endian
words, with `swap` applied to the first block: one call per block, each from the chaining value
the one before outputs, and one block for the empty message. Its
words are BLAKE3's `hashWords` of `message`'s words (`hash_spec`), which, like the
specification, reads each block's 16 words whatever `length` says: a message of bytes is hashed
as BLAKE3 hashes it when it has exactly the bytes' little-endian words, the last zero-padded
(`Blake3.wordsOfBytes`). It is irreducible, so that matching a gadget that calls it never
unfolds it; `hash_spec` does. -/
@[irreducible]
def hash (key : Vector (Value 32) 8) (message : List (Value 32)) (length : Nat)
    (swap : Swap) (_ : length ≤ 1024 := by decide) : CircuitM (Vector (Value 32) 8) :=
  let blocks := max 1 ((length + 63) / 64)
  (List.range blocks).foldlM (hashBlock message length blocks swap) key

/-- BLAKE3 `keyed_hash` of a message of `length` bytes, at most 1024, held as its
little-endian words, one per 4 bytes, the last one partial if `length` is not a multiple of 4:
the hash, and an assertion that the unused bytes of a partial last word are zero, so that the
words are the bytes' (`keyedHash_spec`). -/
def keyedHash (key : Vector (Value 32) 8) (message : List (Value 32)) (length : Nat)
    (h : length ≤ 1024 := by decide) : CircuitM (Vector (Value 32) 8) := do
  let digest ← hash key message length .none h
  if length % 4 ≠ 0 then
    assertValueZero ((message.getD (length / 4) default).slice (8 * (length % 4))
      (32 - 8 * (length % 4)))
  return digest

/-- A 32-byte Merkle node, a composite chip: the keyed hash of `child` and `sibling`, with `child`
first if `bit` is 0 and second if it is 1. -/
def merkleNode (key child sibling : Vector (Value 32) 8) (bit : Value 1) :
    CircuitM (Vector (Value 32) 8) :=
  composite "merkle node" <| hash key (child.toList ++ sibling.toList) 64 (.wide bit)

/-- The key of domain `name`, as constant words. -/
def domainKeyValues (name : String) : Vector (Value 32) 8 :=
  (_root_.Blake3.keyWords (_root_.Transaction.domainKey name)).map fun word =>
    Value.constant 32 word.toNat

/-- The keys of the tree's heights `0` to `n - 1`, as constants. -/
def nodeKeys (n : Nat) : Vector (Vector (Value 32) 8) n :=
  Vector.ofFn fun l => domainKeyValues (_root_.Transaction.nodeDomain l)

/-- The root of a 32-byte Merkle tree of depth `n` above `leaf`, a composite chip of `n` nodes:
`path` lists, from the leaf up, each layer's sibling and position bit, and layer `l` hashes under
`keys[l]`. -/
def merkleRoot {n : Nat} (keys : Vector (Vector (Value 32) 8) n)
    (leaf : Vector (Value 32) 8) (path : Vector (Vector (Value 32) 8 × Value 1) n) :
    CircuitM (Vector (Value 32) 8) :=
  composite "merkle root" <| (keys.toList.zip path.toList).foldlM
    (fun node layer => merkleNode layer.1 node layer.2.1 layer.2.2) leaf

/-- The private inputs of one layer of a Merkle path: its sibling, then its position bit. -/
def layerInputs : CircuitM (Vector (Value 32) 8 × Value 1) := do
  let sibling ← privateInputs 8 32
  let bit ← privateInput 1
  return (sibling, bit)

end Gadgets.Blake3
