import Epoch.Spec.Blake3

/-!
# Note commitment tree

The domain-separated hash and the Merkle root of the transaction statement's note commitment
tree. A 32-byte value is held as its 8 little-endian words.
-/

namespace Transaction

open Blake3

/-- A 32-byte hash output or tree node, as 8 little-endian words. -/
abbrev Digest := Vector Word 8

/-- The UTF-8 bytes of `s`. -/
def utf8 (s : String) : List Byte :=
  s.toList.flatMap fun c => (String.utf8EncodeChar c).map UInt8.toBitVec

/-- The key of domain `name`: `K_D = BLAKE3("pqzcash.v0." ‖ D)`. -/
def domainKey (name : String) : Digest :=
  let bytes := utf8 ("pqzcash.v0." ++ name)
  hashWords IV 0 (wordsOfBytes bytes) bytes.length

/-- The domain name of tree height `l`: `node.` followed by `l` in decimal. -/
def nodeDomain (l : Nat) : String := "node." ++ toString l

/-- A node at height `l + 1`: `H_{node.l}(left ‖ right)`, the keyed hash of the 64 bytes. -/
def nodeHash (l : Nat) (left right : Digest) : Digest :=
  hashWords (domainKey (nodeDomain l)) KEYED_HASH (left.toList ++ right.toList) 64

/-- The node above `x` at height `l` and the path `sib` from there up: at height `l`, `x` is
the right child if bit `l` of `pos` is 1 and the left child if it is 0. -/
def merkleRootFrom (l : Nat) (x : Digest) (pos : Nat) : List Digest → Digest
  | [] => x
  | s :: rest =>
    merkleRootFrom (l + 1) (if pos.testBit l then nodeHash l s x else nodeHash l x s) pos rest

/-- `MerkleRoot(c, pos, sib)`: the root above leaf `c` at position `pos` with Merkle path
`sib`, listed from the leaf up. The statement's tree has depth 32, so `sib` has 32 nodes. -/
def merkleRoot (c : Digest) (pos : Nat) (sib : List Digest) : Digest :=
  merkleRootFrom 0 c pos sib

end Transaction
