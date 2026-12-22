import Epoch.Spec.Transaction.Tree
import Epoch.Spec.R1CS

/-!
# What the Merkle path circuit proves

The note commitment tree's Merkle path of the transaction statement, at any depth `n`: a leaf,
a position and the siblings on the path have the public root above them. The statement's tree
has depth 32.

The public input is the root's 8 little-endian 32-bit words, two per 64-bit public word.
-/

namespace Examples.MerklePath

open Transaction

/-- A private witness of the statement at depth `n`: the leaf, the position bits from the leaf
up, and the siblings from the leaf up. -/
structure PathWitness (n : Nat) where
  /-- The leaf. -/
  leaf : Digest
  /-- The position's bits, from the leaf up: bit `l` is set when the node at layer `l` is a right
  child. -/
  bits : Vector Bool n
  /-- The siblings, from the leaf up. -/
  sib  : Vector Digest n

/-- The number whose bits, least significant first, are `bits`. -/
def posOf : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * posOf bs

/-- The relation the statement proves: the root above the leaf, at the position its bits give,
with its path, is `root`. -/
def Relation (n : Nat) (root : Digest) (w : PathWitness n) : Prop :=
  merkleRoot w.leaf (posOf w.bits.toList) w.sib.toList = root

/-- Bit `j` of a digest: bit `j % 32` of its little-endian 32-bit word `j / 32`. -/
def digestBit (d : Digest) (j : Nat) : Bool :=
  ((Blake3.keyWords d)[j / 32]?.getD 0).getLsbD (j % 32)

/-- The number of bits a witness is written as. -/
def PathWitness.bitCount (n : Nat) : Nat := 256 + 257 * n

/-- A witness, as bits: the leaf's 256, then for each layer from the leaf up its sibling's 256
and its position's one. -/
def PathWitness.toBits {n : Nat} (w : PathWitness n) (i : Nat) : Bool :=
  if i < 256 then digestBit w.leaf i
  else if h : (i - 256) / 257 < n then
    if (i - 256) % 257 < 256 then digestBit w.sib[(i - 256) / 257] ((i - 256) % 257)
    else w.bits[(i - 256) / 257]
  else false

/-- The public input of root `root`: its little-endian 32-bit words `2 * j` and `2 * j + 1` are
the low and high halves of public word `j`. -/
def encodePublic (root : Digest) : R1CS.PublicInput 4 :=
  fun j => (Blake3.keyWords root)[2 * j.val + 1] ++ (Blake3.keyWords root)[2 * j.val]

end Examples.MerklePath
