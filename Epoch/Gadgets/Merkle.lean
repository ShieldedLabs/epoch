import Epoch.Gadgets.Compression
import Epoch.Gadgets.Swap
import Epoch.Arithmetization.Encoding
import Epoch.Spec.Transaction.Tree

/-!
# Merkle nodes and paths in circuits

A node of the note commitment tree is one call of the Merkle node chip: a swap of the child and
the sibling by the position bit, then one compression, since BLAKE3 `keyed_hash` of two
children, 64 bytes, is one block. A path is one call a layer, each layer's sibling and bit
private inputs in the chip's own columns.
-/

namespace Gadgets.Blake3

open Arithmetization

/-- The flags of the one block of a keyed hash of at most 64 bytes. -/
def nodeFlags : Nat :=
  (_root_.Blake3.KEYED_HASH ||| _root_.Blake3.CHUNK_START |||
    (_root_.Blake3.CHUNK_END ||| _root_.Blake3.ROOT)).toNat

/-- The block of two digests: the words of `x`, then those of `y`. -/
def halves {α : Type} (x y : Vector α 8) : Vector α 16 :=
  Vector.ofFn fun j : Fin 16 => if h : j.val < 8 then x[j.val] else y[j.val - 8]

/-- The inputs of a Merkle node: the key, the child, the sibling and the position bit. -/
abbrev NodeInputs := Vector (Value 32) 8 × Vector (Value 32) 8 × Vector (Value 32) 8 × Value 1

/-- One Merkle node: the keyed hash of the child and the sibling, with the child first if the
bit is 0 and second if it is 1. -/
def node (inputs : NodeInputs) : CircuitM (Vector (Value 32) 8) := do
  let (key, child, sibling, bit) := inputs
  let (left, right) ← swap bit child sibling
  compress (key, halves left right, Value.constant 64 0, Value.constant 32 64,
    Value.constant 32 nodeFlags)

/-- The Merkle node chip: a swap and a compression in one chip, so that a path is calls of it
and nothing else, each node's result going to the next call. The reference prover has this
layout as an experiment (`blake3Merkle`); it keeps the swap in the caller, in a circuit where
the paths are too small a part to tell the two apart. In a circuit that is mostly Merkle paths
this one measured much the faster. In a circuit shaped like the transaction (421 compressions,
16 paths of depth 32, 16 actions) no difference in the reference prover's time was measured
between the swap here, in a chip of its own, or in one chip with every compression: its time
there is that of its fixed domain, and the differences were smaller than the noise. What does
differ: this layout has a third fewer copy checks than a chip for the swap (10,210 against
15,330), and a verifying key about 60% larger (1.65 MB against 1.06 MB), because it has a
second chip with a compression's rows. So which layout the transaction should use is open, and
`Bench/Circuits.lean` has the three, to measure (`lake exe export-bench mix`). -/
def nodeChip : Template NodeInputs (Vector (Value 32) 8) := Template.of "merkle node" node

/-- The key of domain `name`, as constant words. -/
def domainKeyValues (name : String) : Vector (Value 32) 8 :=
  (_root_.Blake3.keyWords (_root_.Transaction.domainKey name)).map fun word =>
    Value.constant 32 word.toNat

/-- The keys of the tree's heights `0` to `n - 1`, as constants. -/
def nodeKeys (n : Nat) : Vector (Vector (Value 32) 8) n :=
  Vector.ofFn fun l => domainKeyValues (_root_.Transaction.nodeDomain l)

/-- One layer of a Merkle path above `child`: a Merkle node whose sibling and position bit are
private inputs that live in the node chip's own columns. It returns the sibling and the bit,
then the node. -/
def merkleStep (key child : Vector (Value 32) 8) :
    CircuitM ((Vector (Value 32) 8 × Value 1) × Vector (Value 32) 8) := do
  let ((_, _, layer), out) ← callWhere nodeChip fun (_, _, layer) => (key, child, layer)
  return (layer, out)

/-- A Merkle path of depth `n` above `leaf`, whose layer `l` hashes under `keys[l]`: each
layer's sibling and position bit are private inputs. It returns them, from the leaf up, then
the root. -/
def merklePath {n : Nat} (keys : Vector (Vector (Value 32) 8) n) (leaf : Vector (Value 32) 8) :
    CircuitM (Vector (Vector (Value 32) 8 × Value 1) n × Vector (Value 32) 8) :=
  chainM (fun l node => merkleStep keys[l] node) leaf

/-- A path of the note commitment tree, of depth `n`, above `leaf`: layer `l` hashes under the
key of domain `node.l`. -/
def notePath (n : Nat) (leaf : Vector (Value 32) 8) :
    CircuitM (Vector (Vector (Value 32) 8 × Value 1) n × Vector (Value 32) 8) :=
  merklePath (nodeKeys n) leaf

/-- The private inputs of a Merkle path: each layer's sibling words, then its position bit. -/
def pathInputs {n : Nat} (sib : Vector (Vector (BitVec 32) 8) n) (bit : Vector (BitVec 1) n) :
    List Bits :=
  (List.ofFn fun l : Fin n => bitsOf sib[l] ++ [fun i => bit[l].getLsbD i]).flatten

end Gadgets.Blake3
