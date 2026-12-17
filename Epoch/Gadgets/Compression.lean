import Epoch.Spec.Blake3
import Epoch.Arithmetization.Builder
import Epoch.Arithmetization.TypedChip

/-!
# The BLAKE3 compression chip

The compression chip, built with the chip builder, and its interface as a typed chip. Its kernel
check (`compression.checks`) is the slowest part of the build, so this module imports only the
chip builder and typed chips; the circuit gadgets that call it are in
`Epoch/Gadgets/Blake3.lean`.

The compression chip is one compression of a block of the first chunk, with the next chaining
value as its output.

The inputs are the chaining value (8 words, `chaining_value_0` onward), the block (16 words,
`block_0` onward), `block_length`, `flags`, and the swap bits `swap_wide` and `swap_narrow`.
The outputs are `output_0` to `output_7`. The counter is zero. Before the rounds, words 0–3 of
the block are swapped with words 4–7 if the narrow bit is 1, then words 0–7 with 8–15 if the
wide bit is 1.
-/

namespace Gadgets.Blake3

open Arithmetization Arithmetization.Builder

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
  /-- The chaining value, `chaining_value_0` onward. -/
  cv          : Vector (Vec 32) 8
  /-- The block, `block_0` onward. -/
  block       : Vector (Vec 32) 16
  /-- `block_length`, the number of bytes of the block in use. -/
  blockLength : Vec 32
  /-- `flags`, BLAKE3's domain flags. -/
  flags       : Vec 32
  /-- `swap_wide`: if 1, words 0–7 of the block are swapped with words 8–15. -/
  swapWide    : Vec 1
  /-- `swap_narrow`: if 1, words 0–3 of the block are swapped with words 4–7, before the wide
  swap. -/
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

end Gadgets.Blake3
