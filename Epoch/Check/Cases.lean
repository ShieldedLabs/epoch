import Epoch.Examples.MerklePath
import Epoch.Examples.Chains

/-!
# Test cases for the check programs
-/

namespace Check

open Arithmetization

/-- Eight 32-bit words as four 64-bit public words, a pair to a word, low half first. -/
def publicWords (words : List Nat) : Array Nat :=
  ((List.range 4).map fun j => words.getD (2 * j) 0 + 2 ^ 32 * words.getD (2 * j + 1) 0).toArray

/-- A leaf, position and path of depth `n` to test with. -/
def merkleWitness (n : Nat) : Examples.MerklePath.PathWitness n :=
  let digest (seed : Nat) : Transaction.Digest :=
    Vector.ofFn fun i => BitVec.ofNat 8 (seed * 131 + i.val * 7 + 3)
  { leaf := digest 1
    bits := Vector.ofFn fun l => l.val % 3 == 1
    sib := Vector.ofFn fun l => digest (l.val + 2) }

/-- A Merkle path of depth `n` to test with: the root of `merkleWitness n`, and the circuit's
public and private inputs as numbers, the root's words and the leaf's, each sibling's and each
position bit. -/
def merkleCase (n : Nat) : Transaction.Digest × Array Nat × List Nat :=
  let w := merkleWitness n
  let root := Transaction.merkleRoot w.leaf (Examples.MerklePath.posOf w.bits.toList) w.sib.toList
  let words (d : Transaction.Digest) := (Blake3.keyWords d).toList.map (·.toNat)
  (root, publicWords (words root),
    words w.leaf ++ (w.sib.toList.zip w.bits.toList).flatMap fun (s, b) => words s ++ [b.toNat])

open Examples.Chains in
/-- A seed, message and signature to test with, whose counter is the first from `first` with
which the digits sum as they must, if one of the next thousand does; and the key they make. -/
def chainsCase (first : Nat) :
    Option (Examples.Chains.Statement × Examples.Chains.Signature) := do
  let word (seed i : Nat) : Blake3.Word := BitVec.ofNat 32 (0x9E3779B9 * (seed + 1) + 0x85EBCA6B * i)
  let x : Examples.Chains.Statement :=
    { seed := Vector.ofFn fun i => word 1 i.val, message := Vector.ofFn fun i => word 2 i.val,
      key := Vector.replicate 8 0 }
  let signature (counter : Nat) : Examples.Chains.Signature :=
    { leaf := 0xBEEF#16, counter := BitVec.ofNat 32 counter,
      values := Vector.ofFn fun i => Vector.ofFn fun k => word (3 + i.val) k.val }
  let counter ← (List.range' first 1000).find? fun counter =>
    ((digits x (signature counter)).toList.map (·.toNat)).sum = digitSum
  let w := signature counter
  let ends := (List.ofFn fun i : Fin chains =>
    (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i]).toList).flatten
  return ({ x with key := tweak x.seed (addressWords 5 w.leaf 0 0) ends 64 }, w)

end Check
