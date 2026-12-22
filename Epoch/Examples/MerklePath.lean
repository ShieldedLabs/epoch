import Epoch.Gadgets.Merkle
import Epoch.Gadgets.Public
import Epoch.Arithmetization.Exported
import Epoch.Spec.MerklePath

/-!
# A Merkle path as a circuit

The note commitment tree's Merkle path of the transaction statement, at any depth `n`: the root
above a leaf, hashing up the path, one swap and one call of the compression chip per layer,
under the key of domain `node.l`. The leaf, the siblings and the position bits are private, and the root is
public. The statement's tree has depth 32.

What it proves is stated in `Epoch/Spec/MerklePath.lean`, on bytes, as the tree's
specification is. The circuit holds each 32-byte value as its 8 little-endian 32-bit words.
-/

namespace Examples.MerklePath

open Arithmetization Gadgets Gadgets.Blake3

/-- What the program returns: the leaf, each layer's sibling and position bit, and the root. -/
structure Handles (n : Nat) where
  /-- The leaf's words. -/
  leaf : Vector (Value 32) 8
  /-- Each layer's sibling and position bit, from the leaf up. -/
  path : Vector (Vector (Value 32) 8 × Value 1) n
  /-- The root's words, which the circuit makes public. -/
  root : Vector (Value 32) 8

/-- The circuit program at depth `n`, given its four public words: the leaf is a private
input, each layer's sibling and position bit are private inputs of its Merkle node, and the
root above them equals the public words. -/
def program (n : Nat) (publics : Vector (Value 64) 4) : CircuitM (Handles n) := do
  let leaf ← privateInputs 8 32
  let (path, root) ← notePath n leaf
  assertPublicWords root publics
  return ⟨leaf, path, root⟩

/-- The program's handles. It is irreducible, so that no proof evaluates the program, whose cost
grows with the depth; `handles_eq` unfolds it. -/
@[irreducible] def handles (n : Nat) : Handles n :=
  ((program n (publicValues 4)).run (Circuit.start 4)).1

theorem handles_eq (n : Nat) :
    handles n = ((program n (publicValues 4)).run (Circuit.start 4)).1 := by unfold handles; rfl

/-- The circuit at depth `n`: 4 public words of 64 bits, the root. -/
def circuit (n : Nat) : Circuit := Circuit.of 4 (program n)

/-! ## Its witness -/

/-- The private witness an environment holds: the values of the program's handles. -/
def extract (n : Nat) (env : Env) : PathWitness n :=
  { leaf := Blake3.digest (wordsOf env (handles n).leaf)
    bits := Vector.ofFn fun l => (handles n).path[l].2.term.eval env 0
    sib  := Vector.ofFn fun l => Blake3.digest (wordsOf env (handles n).path[l].1) }

open Transaction

/-- The private inputs of a leaf, position and path: the leaf's words, then each layer's sibling
words and position bit, from the leaf up. -/
def privateInputs {n : Nat} (w : PathWitness n) : List Bits :=
  bitsOf (Blake3.keyWords w.leaf) ++
    pathInputs (w.sib.map Blake3.keyWords) (w.bits.map BitVec.ofBool)

end Examples.MerklePath
