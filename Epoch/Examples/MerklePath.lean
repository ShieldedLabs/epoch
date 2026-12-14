import Epoch.Gadgets.Blake3
import Epoch.Arithmetization.Lowering
import Epoch.Arithmetization.Layout
import Epoch.Transaction.Tree

/-!
# A Merkle path as a chip system

The note commitment tree's Merkle path of the transaction statement, at any depth `n`: `n`
invocations of the BLAKE3 compression chip, one per layer, each hashing the node so far with
its sibling under the key of domain `node.l`, with the node first or second as the position bit
says. The leaf, the siblings and the position bits are private, and the root is public. The
statement's tree has depth 32.

This is the system `crates/arithmetization-gadgets/examples/export_merkle_path.rs` builds with
`Blake3::merkle_root`, for depths of at least 2 (at depth 1 Rust numbers the ports differently).
CI checks that the two are equal at depths 32 and 5.

The public input is the root, one 32-bit word per 64-bit public word. The system pins each public
word's high 32 bits to zero, so a root has one public input.
-/

namespace Examples.MerklePath

open R1CS Arithmetization Gadgets.Blake3

/-! ## The statement program

The statement as `export_merkle_path.rs` builds it: the layer keys as constants, the leaf, then
each layer's sibling and position bit as private inputs, the root by `merkleRoot`, and the root
public. -/

open Transaction in
/-- The key of layer `l`, as constants. -/
def nodeKey (l : Nat) : Vector Value 8 :=
  (domainKey (nodeDomain l)).map fun word => Value.constant 32 word.toNat

/-- The statement program at depth `n`. -/
def program (n : Nat) : StatementM Unit := do
  let blake3 ← Gadgets.Blake3.new
  let keys := (List.range n).map nodeKey
  let leaf ← privateInputs 8 32
  let path ← (List.range n).mapM fun _ => do
    let sibling ← privateInputs 8 32
    let bit ← privateInputs 1 1
    return (sibling, bit[0])
  let root ← merkleRoot blake3 keys leaf path
  let _ ← publicOutput root.toList

/-- The statement at depth `n`. -/
def statement (n : Nat) : Statement := buildStatement (program n)

/-! ## Ports

Every port reads a whole committed vector of an invocation, at lanes from 0. -/

/-- The port reading the `width` bits of committed vector `id`. -/
def vectorPort (id : Nat) (width : Nat := 32) : PortSpec := ⟨id, 0, 0, width⟩

/-- Port of chaining value word `k`: port `k`. -/
def cvPort (k : Nat) : Nat := k
/-- Port of the block length. -/
def blockLengthPort : Nat := 8
/-- Port of the flags. -/
def flagsPort : Nat := 9
/-- Port of the narrow swap bit. -/
def narrowPort : Nat := 10
/-- Port of output word `k`. -/
def outputPort (k : Nat) : Nat := 11 + 2 * k
/-- Port of block word `k`, for `k < 8`. -/
def blockPort (k : Nat) : Nat := 12 + 2 * k

/-- Port `p`, in the order Rust numbers them: first use in a copy constraint. -/
def portOf (p : Fin 27) : PortSpec :=
  if h : p.val < 8 then vectorPort (cvId ⟨p.val, h⟩)
  else if p.val = 8 then vectorPort blockLengthId
  else if p.val = 9 then vectorPort flagsId
  else if p.val = 10 then vectorPort swapNarrowId 1
  else if (p.val - 11) % 2 = 0 then vectorPort (outputId ⟨(p.val - 11) / 2, by omega⟩)
  else vectorPort (blockId ⟨(p.val - 12) / 2, by omega⟩)

/-- The ports. -/
def ports : List PortSpec := List.ofFn portOf

/-- The compression chip, with the ports below. -/
def chip : R1CS.Chip := compressionChip.lower "blake3 compression" ports

variable (n : Nat) [NeZero n]

/-- One region: `n` invocations of the compression chip, one per layer. -/
def regions : Array R1CS.Region :=
  #[{ chip := chip, invocations := n, wordBase := 0, gateBase := 0 }]

/-! ## I/O checks -/

/-- Port `port` of invocation `inv`. -/
def portRef (inv : Fin n) (port : Fin 27) : ChipIORef (regions n) :=
  ⟨⟨0, by simp [regions]⟩, ⟨inv.val, inv.isLt⟩, ⟨port.val, port.isLt⟩⟩

/-- The public operand that is constant `c`. -/
def constOperand (c : Nat) : LocalOperand 8 := { lanes := fun _ => #[], const := BitVec.ofNat 64 c }

/-- The public operand reading bits 0 to 31 of public word `j` at lanes 0 to 31. -/
def publicOperand (j : Fin 8) : LocalOperand 8 :=
  { lanes := fun k => if k.val < 32 then #[⟨j, k⟩] else #[], const := 0 }

/-- The public operand reading bits 32 to 63 of public word `j` at lanes 32 to 63. -/
def highBitsOperand (j : Fin 8) : LocalOperand 8 :=
  { lanes := fun k => if 32 ≤ k.val then #[⟨j, k⟩] else #[], const := 0 }

/-- Port `port` of invocation `inv` is the constant `c`. -/
def constCheck (inv : Fin n) (port : Fin 27) (c : Nat) : IOCheck 8 (regions n) :=
  { chipPorts := #[portRef n inv port], pub := constOperand c }

theorem outputPort_lt (k : Fin 8) : outputPort k < 27 := by have := k.isLt; simp [outputPort]; omega
theorem blockPort_lt (k : Fin 8) : blockPort k < 27 := by have := k.isLt; simp [blockPort]; omega
theorem cvPort_lt (k : Fin 8) : cvPort k < 27 := by have := k.isLt; simp [cvPort]; omega

/-- Block word `k` of invocation `l + 1` is output word `k` of invocation `l`. -/
def linkCheck (l : Nat) (h : l + 1 < n) (k : Fin 8) : IOCheck 8 (regions n) :=
  { chipPorts := #[portRef n ⟨l, by omega⟩ ⟨outputPort k, outputPort_lt k⟩,
                   portRef n ⟨l + 1, h⟩ ⟨blockPort k, blockPort_lt k⟩] }

/-- The last invocation, whose output is the root. -/
def last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩

/-- Output word `k` of the last invocation is public word `k`. -/
def rootCheck (k : Fin 8) : IOCheck 8 (regions n) :=
  { chipPorts := #[portRef n (last n) ⟨outputPort k, outputPort_lt k⟩], pub := publicOperand k }

/-- The high 32 bits of public word `k` are zero: a check of no ports. -/
def highBitsCheck (k : Fin 8) : IOCheck 8 (regions n) :=
  { chipPorts := #[], pub := highBitsOperand k }

/-- Word `k` of the key of layer `l`. -/
def keyWord (l : Nat) (k : Fin 8) : Nat :=
  (Transaction.domainKey (Transaction.nodeDomain l))[k].toNat

/-- The flags of a one-block keyed hash. -/
def keyedFlags : Nat :=
  (_root_.Blake3.KEYED_HASH ||| _root_.Blake3.CHUNK_START ||| _root_.Blake3.CHUNK_END |||
    _root_.Blake3.ROOT).toNat

/-- The checks of invocation `inv`: the key, then the link from the layer below, then the block
length, the flags and the narrow swap bit. -/
def invocationChecks (inv : Fin n) : List (IOCheck 8 (regions n)) :=
  (List.finRange 8).map
    (fun (k : Fin 8) => constCheck n inv ⟨cvPort k, cvPort_lt k⟩ (keyWord inv k)) ++
  (match inv with
   | ⟨0, _⟩ => []
   | ⟨l + 1, h⟩ => (List.finRange 8).map (linkCheck n l h)) ++
  [constCheck n inv ⟨blockLengthPort, by decide⟩ 64,
   constCheck n inv ⟨flagsPort, by decide⟩ keyedFlags,
   constCheck n inv ⟨narrowPort, by decide⟩ 0]

/-- All the checks, in Rust's order: each invocation's, then the root's, then the public words'
high bits. -/
def ioChecks : List (IOCheck 8 (regions n)) :=
  (List.finRange n).flatMap (invocationChecks n) ++ (List.finRange 8).map (rootCheck n) ++
    (List.finRange 8).map (highBitsCheck n)

omit [NeZero n] in
/-- `n` invocations of `2 ^ k` words or gates fit in `2 ^ (k + ceilLog2 n)`. -/
theorem invocations_fit (k : Nat) : 0 + n * 2 ^ k ≤ 2 ^ (k + ceilLog2 n) := by
  rw [Nat.pow_add, Nat.zero_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (le_two_pow_ceilLog2 n)

/-- The chip system. Its sizes are those Rust gives it: room for the invocations' words and
gates, and for the checks. -/
def system : ChipSystem where
  publicWords    := 8
  wordLog        := chip.wordLog + ceilLog2 n
  gateLog        := chip.gateLog + ceilLog2 n
  copyLog        := ceilLog2 (ioChecks n).length
  regions        := regions n
  ioChecks       := (ioChecks n).toArray
  regionsAligned := by
    intro reg h; simp only [regions, List.mem_singleton] at h; subst h
    exact ⟨Nat.dvd_zero _, Nat.dvd_zero _⟩
  regionsFit     := by
    intro reg h; simp only [regions, List.mem_singleton] at h; subst h
    exact invocations_fit n _
  gatesFit       := by
    intro reg h; simp only [regions, List.mem_singleton] at h; subst h
    exact invocations_fit n _
  wordsDisjoint  := List.pairwise_singleton _ _
  gatesDisjoint  := List.pairwise_singleton _ _
  ioChecksFit    := by
    simp only [List.size_toArray]
    exact le_two_pow_ceilLog2 _

/-! ## The statement -/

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
/-- The statement: the root above the leaf, at the position its bits give, with its path, is
`root`. -/
def Spec (n : Nat) (root : Digest) (w : PathWitness n) : Prop :=
  merkleRoot w.leaf (posOf w.bits.toList) w.sib.toList = root

/-! ## The reduction -/

variable {n} in
/-- The committed vectors of invocation `l` of witness `W`. -/
def committed (W : R1CS.Witness (system n).wordLog) (l : Fin n) : Nat → Bits :=
  compressionChip.decode
    (((system n).regions[0]'(by simp [system, regions])).sliceWitness W ⟨l.val, l.isLt⟩
      ((system n).regionsFit _ (Array.getElem_mem_toList _)))

open Transaction in
/-- The root public input `pub` states: the low 32 bits of each public word. On a satisfiable
public input the high 32 bits are zero, so it is `encodePublic` of this root. -/
def rootOf (pub : PublicInput (system n).publicWords) : Digest :=
  Vector.ofFn fun j : Fin 8 => (pub ⟨j.val, by have := j.isLt; simp [system]⟩).setWidth 32

open Transaction in
/-- The public input of the statement: the root, one word per public word, high bits zero. -/
def encodePublic (root : Digest) : PublicInput (system n).publicWords :=
  fun j => (root[j.val]'(by have := j.isLt; simp [system] at this ⊢; omega)).setWidth 64

/-- The child node, in the first half of the block. -/
def childId (k : Fin 8) : Nat := blockId ⟨k.val, by omega⟩
/-- The sibling, in the second half of the block. -/
def siblingId (k : Fin 8) : Nat := blockId ⟨k.val + 8, by omega⟩

/-- The private witness a satisfying R1CS witness holds: the leaf as the child of the first
invocation, the position bits in the wide swap bits, and the siblings. -/
def extract (W : R1CS.Witness (system n).wordLog) : PathWitness n where
  leaf := Vector.ofFn fun k =>
    toWord 32 (committed W ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (childId k))
  bits := Vector.ofFn fun l => committed W l swapWideId 0
  sib  := Vector.ofFn fun l => Vector.ofFn fun k => toWord 32 (committed W l (siblingId k))

open Transaction in
/-- The reduction from the statement to the chip system. Completeness is not covered here, so
the witness encoding is a placeholder. -/
def reduction : Reduction (system n).toSystem Digest (PathWitness n) where
  encodePublic  := encodePublic n
  encodeWitness := fun _ _ _ => 0
  decodeWitness := fun _ W => some (extract n W)

end Examples.MerklePath
