import Epoch.Spec.Blake3
import Epoch.Arithmetization.Builder
import Epoch.Arithmetization.Log

/-!
# BLAKE3 in circuits

The compression chip, and the circuit gadgets that hash with it.

The compression chip is one compression of a block of the first chunk, with the next chaining
value as its output.

The inputs are the chaining value (8 words, `chaining_value_0` onward), the block (16 words,
`block_0` onward), `block_length`, `flags`, and the swap bits `swap_wide` and `swap_narrow`.
The outputs are `output_0` to `output_7`. The counter is zero. Before the rounds, words 0–3 of
the block are swapped with words 4–7 if the narrow bit is 1, then words 0–7 with 8–15 if the
wide bit is 1.
-/

namespace Gadgets.Blake3

open Arithmetization hiding Value Values CircuitM callTyped composite privateInput privateInputs
open Arithmetization.Builder Arithmetization.Log

/-- Swap words `i` and `j` of `words` if `mask`, a bit broadcast to 32 bits, is all ones:
commit `t = mask ∧ (x ⊕ y)` and use `(x ⊕ t, y ⊕ t)`. -/
def swapPair (mask : Vec 32) (words : Vector (Vec 32) 16) (i j : Fin 16) :
    BuilderM (Vector (Vec 32) 16) := do
  let difference ← xor words[i] words[j]
  let t ← and mask difference
  let x ← xor words[i] t
  let y ← xor words[j] t
  return (words.set i x).set j y

/-- Swap each pair in `pairs`, in order. -/
def swapPairs (mask : Vec 32) (pairs : List (Fin 16 × Fin 16)) (words : Vector (Vec 32) 16) :
    BuilderM (Vector (Vec 32) 16) :=
  pairs.foldlM (fun words (i, j) => swapPair mask words i j) words

/-- Swap each pair in `pairs` if `bit` is 1. -/
def swapIf (bit : Vec 1) (pairs : List (Fin 16 × Fin 16)) (words : Vector (Vec 32) 16) :
    BuilderM (Vector (Vec 32) 16) := do
  let mask ← broadcast bit 32
  swapPairs mask pairs words

/-- The narrow swap's pairs: words 0–3 with words 4–7. -/
def narrowPairs : List (Fin 16 × Fin 16) := [(0, 4), (1, 5), (2, 6), (3, 7)]

/-- The wide swap's pairs: words 0–7 with words 8–15. -/
def widePairs : List (Fin 16 × Fin 16) :=
  [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)]

/-- Half of `G`: `a ← a + b + m`, `d ← (d ⊕ a) ⋙ r₁`, `c ← c + d`,
`b ← (b ⊕ c) ⋙ r₂`. The additions whose results are XORed into `d` or `b` commit that XOR
instead of the sum. -/
def halfStep (a b c d m : Vec 32) (r₁ r₂ : Nat) :
    BuilderM (Vec 32 × Vec 32 × Vec 32 × Vec 32) := do
  let sum ← wrappingAdd a b
  let (a', mixed) ← wrappingAddXor sum m d
  let d' ← rotateRight mixed r₁
  let (c', mixed') ← wrappingAddXor c d' b
  let b' ← rotateRight mixed' r₂
  return (a', b', c', d')

/-- The function `G`: two halves, with rotations 16 and 12, then 8 and 7. -/
def quarterRound (state : Vector (Vec 32) 16) (a b c d : Fin 16) (mx my : Vec 32) :
    BuilderM (Vector (Vec 32) 16) := do
  let (a₁, b₁, c₁, d₁) ← halfStep state[a] state[b] state[c] state[d] mx 16 12
  let (a₂, b₂, c₂, d₂) ← halfStep a₁ b₁ c₁ d₁ my 8 7
  return ((state.set a a₂).set b b₂ |>.set c c₂).set d d₂

/-- The steps of a round, as in `Blake3.round`: the state words `G` mixes and the two message
words it takes, on the four columns, then on the four diagonals. -/
def roundSteps : List (Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(0, 4, 8, 12, 0, 1), (1, 5, 9, 13, 2, 3), (2, 6, 10, 14, 4, 5), (3, 7, 11, 15, 6, 7),
   (0, 5, 10, 15, 8, 9), (1, 6, 11, 12, 10, 11), (2, 7, 8, 13, 12, 13), (3, 4, 9, 14, 14, 15)]

/-- One round: `G` at each of `roundSteps`. -/
def applyRound (state m : Vector (Vec 32) 16) : BuilderM (Vector (Vec 32) 16) :=
  roundSteps.foldlM (fun s (a, b, c, d, x, y) => quarterRound s a b c d m[x] m[y]) state

/-- `n` rounds, permuting the message after each. -/
def applyRounds : Nat → Vector (Vec 32) 16 → Vector (Vec 32) 16 → BuilderM (Vector (Vec 32) 16)
  | 0, s, _ => pure s
  | n + 1, s, m => do
    let s ← applyRound s m
    applyRounds n s (Vector.ofFn fun i => m[_root_.Blake3.MSG_PERMUTATION[i]])

/-- The name of output `k`. -/
def outputName (k : Fin 8) : String := "output_" ++ toString k.val

/-- The output words of the chaining value, `state[k] ⊕ state[k + 8]`. -/
def outputWords (state : Vector (Vec 32) 16) : BuilderM Unit := do
  let _ ← Vector.ofFnM fun k : Fin 8 => do
    let word ← xor state[k] state[k.val + 8]
    output (outputName k) word
  return ()

/-- The inputs of one compression. -/
structure Inputs where
  cv          : Vector (Vec 32) 8
  block       : Vector (Vec 32) 16
  blockLength : Vec 32
  flags       : Vec 32
  swapWide    : Vec 1
  swapNarrow  : Vec 1

/-- Declare the inputs, in order. -/
def readInputs : BuilderM Inputs := do
  let cv ← inputs "chaining_value" 8 32
  let block ← inputs "block" 16 32
  let blockLength ← input "block_length" 32
  let flags ← input "flags" 32
  let swapWide ← input "swap_wide" 1
  let swapNarrow ← input "swap_narrow" 1
  return { cv, block, blockLength, flags, swapWide, swapNarrow }

/-- The initialization vector as constants. -/
def ivConstants : BuilderM (Vector (Vec 32) 8) :=
  Vector.ofFnM fun i : Fin 8 => constant 32 _root_.Blake3.IV[i].toNat

/-- The state after the rounds. -/
def compressionState : BuilderM (Vector (Vec 32) 16) := do
  let inp ← readInputs
  let block ← swapIf inp.swapNarrow narrowPairs inp.block
  let block ← swapIf inp.swapWide widePairs block
  let iv ← ivConstants
  let counter ← constant 32 0
  let state : Vector (Vec 32) 16 :=
    #v[inp.cv[0], inp.cv[1], inp.cv[2], inp.cv[3], inp.cv[4], inp.cv[5], inp.cv[6], inp.cv[7],
       iv[0], iv[1], iv[2], iv[3], counter, counter, inp.blockLength, inp.flags]
  applyRounds 7 state block

/-- The compression chip's builder program. -/
def compressionProgram : BuilderM Unit := do
  let state ← compressionState
  outputWords state

/-- The compression chip. It is irreducible, so that elaboration never evaluates it, which would
run the whole builder program; kernel checks still can. `compressionChip_eq` unfolds it. -/
@[irreducible] def compressionChip : Chip := build compressionProgram

theorem compressionChip_eq : compressionChip = build compressionProgram := by
  unfold compressionChip; rfl

/-! ## Interface

The committed vectors of the chip's inputs and outputs, by name. -/

/-- Chaining value word `k`. -/
def cvId (k : Fin 8) : Nat := compressionChip.input ("chaining_value_" ++ toString k.val)
/-- Block word `k`. -/
def blockId (k : Fin 16) : Nat := compressionChip.input ("block_" ++ toString k.val)
/-- The block length. -/
def blockLengthId : Nat := compressionChip.input "block_length"
/-- The flags. -/
def flagsId : Nat := compressionChip.input "flags"
/-- The wide swap bit. -/
def swapWideId : Nat := compressionChip.input "swap_wide"
/-- The narrow swap bit. -/
def swapNarrowId : Nat := compressionChip.input "swap_narrow"
/-- Output word `k`. -/
def outputId (k : Fin 8) : Nat := compressionChip.output (outputName k)

/-! ## What the swaps mean -/

/-- The words with each pair in `pairs` swapped, in order, if `b`. -/
def swapWords (b : Bool) (pairs : List (Fin 16 × Fin 16)) (w : Vector (BitVec 32) 16) :
    Vector (BitVec 32) 16 :=
  pairs.foldl (fun w (i, j) => if b then (w.set i w[j]).set j w[i] else w) w

/-- The block with words 0–3 and 4–7 swapped if `narrow`, then words 0–7 and 8–15 swapped if
`wide`. -/
def swapBlock (narrow wide : Bool) (block : Vector (BitVec 32) 16) : Vector (BitVec 32) 16 :=
  swapWords wide widePairs (swapWords narrow narrowPairs block)

/-- `words` with their first block swapped as `swapBlock narrow wide` says, and the rest as
they are: the message a hash with that swap on its first block hashes. -/
def swapFirst (narrow wide : Bool) (words : List (BitVec 32)) : List (BitVec 32) :=
  (swapBlock narrow wide (_root_.Blake3.block words)).toList ++ words.drop 16

/-! ## In a circuit

Every hash of a circuit is calls of the compression chip, which share its one region. -/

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
  let zero := Log.Value.constant 1 0
  match swap with
  | .none => (zero, zero)
  | .wide bit => (bit, zero)
  | .narrow bit => (zero, bit)

/-- The compression chip's interface: the chaining value, the block, the block length, the
flags and the two swap bits, then the output words. -/
def compressionInterface : Interface where
  inputs := [⟨32, 8, Vector.ofFn cvId⟩, ⟨32, 16, Vector.ofFn blockId⟩, ⟨32, 1, #v[blockLengthId]⟩,
    ⟨32, 1, #v[flagsId]⟩, ⟨1, 1, #v[swapWideId]⟩, ⟨1, 1, #v[swapNarrowId]⟩]
  outputs := [⟨32, 8, Vector.ofFn outputId⟩]

/-- The compression chip, with its interface: one kernel check, which builds the chip once. -/
def compression : TypedChip where
  name := "blake3 compression"
  chip := compressionChip
  interface := compressionInterface
  checks := by decide +kernel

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
  Vector.ofFn fun i : Fin 16 => words.getD i.val (Log.Value.constant 32 0)

/-- The length in bytes of block `index` of `blocks`, of a message of `length` bytes. -/
def blockLength (length blocks index : Nat) : Nat :=
  if index + 1 = blocks then length - index * 64 else 64

/-- Compresses block `index` of `blocks` from chaining value `cv`, with `swap` on the first
block. -/
def hashBlock (message : List (Value 32)) (length blocks : Nat) (swap : Swap)
    (cv : Vector (Value 32) 8) (index : Nat) : CircuitM (Vector (Value 32) 8) :=
  compress cv (blockValues message index)
    (Log.Value.constant 32 (blockLength length blocks index))
    (Log.Value.constant 32 (blockFlags index blocks)) (if index = 0 then swap else .none)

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

/-- A 32-byte Merkle node, a composite chip: the keyed hash of `child` and `sibling`, with `child`
first if `bit` is 0 and second if it is 1. -/
def merkleNode (key child sibling : Vector (Value 32) 8) (bit : Value 1) :
    CircuitM (Vector (Value 32) 8) :=
  composite "merkle node" <| hash key (child.toList ++ sibling.toList) 64 (.wide bit)

/-- The root of a 32-byte Merkle tree of depth `n` above `leaf`, a composite chip of `n` nodes:
`path` lists, from the leaf up, each layer's sibling and position bit, and layer `l` hashes under
`keys[l]`. -/
def merkleRoot {n : Nat} (keys : Vector (Vector (Value 32) 8) n)
    (leaf : Vector (Value 32) 8) (path : Vector (Vector (Value 32) 8 × Value 1) n) :
    CircuitM (Vector (Value 32) 8) :=
  composite "merkle root" <| (keys.toList.zip path.toList).foldlM
    (fun node layer => merkleNode layer.1 node layer.2.1 layer.2.2) leaf

end Gadgets.Blake3
