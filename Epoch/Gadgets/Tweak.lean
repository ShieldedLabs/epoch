import Epoch.Gadgets.Merkle

/-!
# A tweakable hash

The hash of the signature scheme (`specs/signature`, section 4): BLAKE3's keyed hash under a
public seed and a hash address, 16 bytes each. A message of at most 64 bytes is one block, and
so one call of the compression chip.

The fields of a hash address are values: a field that depends on a secret, such as the leaf a
signature is under or the chain and position of a step, is placed in the key's words as it is,
with no row.
-/

namespace Gadgets.Blake3

open Arithmetization

/-- A hash address: its type and layer, which are constants, and its tree, key pair and fields
`a` and `b`. -/
structure Address where
  /-- The type of call: 3 a one-time digest, 4 a chain step, 5 the chain ends. -/
  type : Nat
  /-- The layer. -/
  layer : Nat
  /-- The tree. -/
  tree : Value 32
  /-- The key pair: the leaf of the tree the call is under. -/
  keypair : Value 16
  /-- Field `a`. -/
  a : Value 16
  /-- Field `b`. -/
  b : Value 32

/-- The four words of a hash address's 16 bytes: the type, the layer, the tree in four bytes,
the key pair and `a` in two each, `b` in four, and two zero bytes. -/
def Address.words (adrs : Address) : Vector (Value 32) 4 :=
  #v[(Value.constant 32 (adrs.type + 2 ^ 8 * adrs.layer)).xor (adrs.tree.place 0 16 16 32),
    (adrs.tree.place 16 16 0 32).xor (adrs.keypair.place 0 16 16 32),
    (adrs.a.place 0 16 0 32).xor (adrs.b.place 0 16 16 32),
    adrs.b.place 16 16 0 32]

/-- The first four words of eight: a hash value of 16 bytes. -/
def firstHalf {α : Type} (words : Vector α 8) : Vector α 4 :=
  #v[words[0], words[1], words[2], words[3]]

/-- A block that begins with `words`, and is zero after them. -/
def blockOf (words : List (Value 32)) : Vector (Value 32) 16 :=
  Vector.ofFn fun j : Fin 16 => words.getD j.val (Value.constant 32 0)

/-- The flags of the one block of a keyed hash of at most 64 bytes. -/
def tweakFlags : Nat :=
  (_root_.Blake3.KEYED_HASH ||| _root_.Blake3.CHUNK_START |||
    (_root_.Blake3.CHUNK_END ||| _root_.Blake3.ROOT)).toNat

/-- The inputs of the compression that hashes `block`, a message of `length` bytes, at most
64, under `seed` and the address whose words are `adrs`. -/
def tweakInputs (seed adrs : Vector (Value 32) 4) (block : Vector (Value 32) 16)
    (length : Nat) : Inputs :=
  (seed ++ adrs, block, Value.constant 64 0, Value.constant 32 length,
    Value.constant 32 tweakFlags)

/-- The tweakable hash of `block`, a message of `length` bytes, at most 64, under `seed` and
the address whose words are `adrs`: the eight words of its 32 bytes. -/
def tweakHash (seed adrs : Vector (Value 32) 4) (block : Vector (Value 32) 16) (length : Nat) :
    CircuitM (Vector (Value 32) 8) :=
  call compression (tweakInputs seed adrs block length)

/-- A step of a hash chain from a private value of 16 bytes, which lives in the compression
chip's own columns: the value, and its tweakable hash under `seed` and the address whose words
are `adrs`, 16 bytes. -/
def chainStep (seed adrs : Vector (Value 32) 4) :
    CircuitM (Vector (Value 32) 4 × Vector (Value 32) 4) := do
  let ((_, block, _), out) ← callWhere compression fun (_, block, _) =>
    tweakInputs seed adrs (blockOf [block[0], block[1], block[2], block[3]]) 16
  return (#v[block[0], block[1], block[2], block[3]], firstHalf out)

end Gadgets.Blake3
