import Epoch.Gadgets.Blake3
import Epoch.Arithmetization.Lowering
import Epoch.Arithmetization.Encoding
import Epoch.Spec.Transaction.Tree

/-!
# A Merkle path as a circuit

The note commitment tree's Merkle path of the transaction statement, at any depth `n`: the root
above a leaf, hashing up the path with `Blake3.merkleRoot`, one compression per layer under the
key of domain `node.l`. The leaf, the siblings and the position bits are private, and the root
is public. The statement's tree has depth 32.

The chip system is whatever the circuit lowers to, and the proofs hold for every system it
lowers to. CI checks, at depths 32, 5 and 1, that the system exists and that a generated witness
satisfies it (`Epoch/Check/MerklePath.lean`).

The statement is stated on bytes, as the tree's specification is: the relation is about a 32-byte
leaf, siblings and root. The circuit holds each 32-byte value as its 8 little-endian 32-bit words.
The public input is the root's words, one per 64-bit public word; lowering pins each public word's
high 32 bits to zero, so a root has one public input. The private witness is read from the values
the program returns, each private input where it lives.
-/

namespace Examples.MerklePath

open R1CS (ChipSystem PublicInput Reduction Witness)
open Arithmetization Gadgets.Blake3

/-! ## The circuit program

The layer keys as constants, the leaf, then each layer's sibling and
position bit as private inputs, and the root by `merkleRoot`, which the circuit makes public. -/

open Transaction in
/-- The key of layer `l`, as constants: the words of the domain key of `node.l`. -/
def nodeKey (l : Nat) : Vector (Value 32) 8 :=
  (Blake3.keyWords (domainKey (nodeDomain l))).map fun word => Value.constant 32 word.toNat

/-- The private inputs of one layer: its sibling, then its position bit. -/
def layerInputs : CircuitM (Vector (Value 32) 8 × Value 1) := do
  let sibling ← privateInputs 8 32
  let bit ← privateInputs 1 1
  return (sibling, bit[0])

/-- What the program returns: the leaf, each layer's sibling and position bit, and the root. -/
structure Handles (n : Nat) where
  leaf : Vector (Value 32) 8
  path : Vector (Vector (Value 32) 8 × Value 1) n
  root : Vector (Value 32) 8

/-- The circuit program at depth `n`. -/
def program (n : Nat) : CircuitM (Handles n) := do
  let keys := Vector.ofFn fun l : Fin n => nodeKey l
  let leaf ← privateInputs 8 32
  let path ← Vector.ofFnM fun _ : Fin n => layerInputs
  let root ← merkleRoot keys leaf path
  return ⟨leaf, path, root⟩

/-- The circuit's public values: the root's words. -/
def publics {n : Nat} (h : Handles n) : List Term := h.root.toList.map (·.term)

/-- The program's handles. It is irreducible, as `built` is, so that no proof evaluates the
program, whose cost grows with the depth; `handles_eq` unfolds it. -/
@[irreducible] def handles (n : Nat) : Handles n := (program n {}).1

theorem handles_eq (n : Nat) : handles n = (program n {}).1 := by unfold handles; rfl

/-- The circuit builder's circuit the program assembles: where each call and private input
lives. -/
def built (n : Nat) : CircuitBuilder := (assembled (program n) publics).1

/-- The circuit at depth `n`. -/
def circuit (n : Nat) : Circuit := assemble (program n) publics

/-! ## What it proves -/

open Transaction in
/-- A private witness of the statement at depth `n`: the leaf, the position bits from the leaf
up, and the siblings from the leaf up. -/
structure PathWitness (n : Nat) where
  leaf : Digest
  bits : Vector Bool n
  sib  : Vector Digest n

/-- The number whose bits, least significant first, are `bits`. -/
def posOf : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * posOf bs

open Transaction in
/-- The relation the statement proves: the root above the leaf, at the position its bits give,
with its path, is `root`. -/
def Relation (n : Nat) (root : Digest) (w : PathWitness n) : Prop :=
  merkleRoot w.leaf (posOf w.bits.toList) w.sib.toList = root

/-! ## The reduction

Its public input is the root's words, word `j` in public word `j`, as the statement's public
input encoding lays it out. Its private witness is what the program's handles hold. -/

open Transaction in
/-- The public input of root `root` to system `C`: its little-endian word `j` in public word
`j`. -/
def encodePublic (C : ChipSystem) (root : Digest) : PublicInput C.publicWords :=
  encodeWords C (Blake3.keyWords root)

open Transaction in
/-- The root public input `pub` states: the bytes of the low 32 bits of the first 8 public
words. -/
def rootOf (C : ChipSystem) (pub : PublicInput C.publicWords) : Digest :=
  Blake3.digest (decodeWords 32 8 C pub)

/-- The private witness that witness `W` of `C`, on public input `pub`, holds: the values of the
program's handles. -/
def extract (n : Nat) (C : ChipSystem) (pub : PublicInput C.publicWords)
    (W : R1CS.Witness C.wordLog) : PathWitness n :=
  let env := assembledVal (program n) publics ⟨vectorBits (circuit n) C W, publicBits C pub⟩
  { leaf := Blake3.digest (Vector.ofFn fun k => toWord 32 ((handles n).leaf[k].term.eval env))
    bits := Vector.ofFn fun l => (handles n).path[l].2.term.eval env 0
    sib  := Vector.ofFn fun l => Blake3.digest (Vector.ofFn fun k =>
      toWord 32 ((handles n).path[l].1[k].term.eval env)) }

open Transaction in
/-- The bits of each private input, from a witness: the leaf's words, then each layer's
sibling's words and position bit, in the order the program takes them. -/
def privatesOf {n : Nat} (w : PathWitness n) : Nat → Bits := fun id =>
  if id < 8 then fun i => ((Blake3.keyWords w.leaf)[id]!).getLsbD i
  else if (id - 8) % 9 < 8 then
    fun i => ((Blake3.keyWords (w.sib.toList.getD ((id - 8) / 9) default))[(id - 8) % 9]!).getLsbD i
  else fun i => decide (i = 0) && w.bits.toList.getD ((id - 8) / 9) false

open Transaction in
/-- The reduction from the statement to the chip system `C`. A witness is encoded as witness
generation computes it from the private inputs the statement's witness gives. -/
def reduction (n : Nat) (C : ChipSystem) : Reduction C.toSystem Digest (PathWitness n) where
  encodePublic  := encodePublic C
  encodeWitness := fun _ w => assembledWitness (program n) publics C (privatesOf w)
  decodeWitness := fun root W => some (extract n C (encodePublic C root) W)

end Examples.MerklePath
