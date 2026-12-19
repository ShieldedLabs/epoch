import Epoch.Spec.Blake2b
import Epoch.Arithmetization.Builder
import Epoch.Arithmetization.TypedChip

/-!
# The BLAKE2b compression chip

One call of BLAKE2b's compression function on 64-bit words: twelve rounds of the mixing function
`G`, whose additions are the chip's only rows.

The inputs are the chaining value (8 words, `chaining_value_0` onward), the message block (16
words, `block_0` onward), the byte `counter` and the `final` block's mask, all ones for the last
block and zero otherwise. The outputs are the next chaining value, `output_0` to `output_7`.
-/

namespace Gadgets.Blake2b

open Arithmetization Arithmetization.Builder

/-- Half of `G`: `a ← a + b + m`, `d ← (d ⊕ a) ⋙ r₁`, `c ← c + d`, `b ← (b ⊕ c) ⋙ r₂`. The
additions whose results are XORed into `d` or `b` commit that XOR instead of the sum. -/
def halfStep (a b c d m : Vec 64) (r₁ r₂ : Nat) :
    BuilderM (Vec 64 × Vec 64 × Vec 64 × Vec 64) := do
  let sum ← wrappingAdd a b
  let (a', mixed) ← wrappingAddXor sum m d
  let d' ← rotateRight mixed r₁
  let (c', mixed') ← wrappingAddXor c d' b
  let b' ← rotateRight mixed' r₂
  return (a', b', c', d')

/-- The function `G`: two halves, with rotations 32 and 24, then 16 and 63. -/
def mix (state : Vector (Vec 64) 16) (a b c d : Fin 16) (mx my : Vec 64) :
    BuilderM (Vector (Vec 64) 16) := do
  let (a₁, b₁, c₁, d₁) ← halfStep state[a] state[b] state[c] state[d] mx 32 24
  let (a₂, b₂, c₂, d₂) ← halfStep a₁ b₁ c₁ d₁ my 16 63
  return ((state.set a a₂).set b b₂ |>.set c c₂).set d d₂

/-- The steps of a round, as in `Blake2b.round`: the state words `G` mixes and the two scheduled
message words it takes, on the four columns, then on the four diagonals. -/
def roundSteps : List (Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [(0, 4, 8, 12, 0, 1), (1, 5, 9, 13, 2, 3), (2, 6, 10, 14, 4, 5), (3, 7, 11, 15, 6, 7),
   (0, 5, 10, 15, 8, 9), (1, 6, 11, 12, 10, 11), (2, 7, 8, 13, 12, 13), (3, 4, 9, 14, 14, 15)]

/-- One round on scheduled message words: `G` at each of `roundSteps`. -/
def applyRound (state m : Vector (Vec 64) 16) : BuilderM (Vector (Vec 64) 16) :=
  roundSteps.foldlM (fun s (a, b, c, d, x, y) => mix s a b c d m[x] m[y]) state

/-- The message's words in round `r`'s order. -/
def scheduled (m : Vector (Vec 64) 16) (r : Nat) : Vector (Vec 64) 16 :=
  Vector.ofFn fun i => m[_root_.Blake2b.SIGMA[r % 10][i]]

/-- `n` rounds from round `r`. -/
def applyRounds : Nat → Nat → Vector (Vec 64) 16 → Vector (Vec 64) 16 →
    BuilderM (Vector (Vec 64) 16)
  | 0, _, s, _ => pure s
  | n + 1, r, s, m => do
    let s ← applyRound s (scheduled m r)
    applyRounds n (r + 1) s m

/-- The name of output `k`. -/
def outputName (k : Fin 8) : String := "output_" ++ toString k.val

/-- The inputs of one compression. -/
structure Inputs where
  cv      : Vector (Vec 64) 8
  block   : Vector (Vec 64) 16
  counter : Vec 64
  final   : Vec 64

/-- Declare the inputs, in order. -/
def readInputs : BuilderM Inputs := do
  let cv ← inputs "chaining_value" 8 64
  let block ← inputs "block" 16 64
  let counter ← input "counter" 64
  let final ← input "final" 64
  return { cv, block, counter, final }

/-- The initialization vector as constants. -/
def ivConstants : BuilderM (Vector (Vec 64) 8) :=
  Vector.ofFnM fun i : Fin 8 => constant 64 _root_.Blake2b.IV[i].toNat

/-- The next chaining value's words, as outputs: `cv[k] ⊕ state[k] ⊕ state[k + 8]`. -/
def outputWords (cv : Vector (Vec 64) 8) (state : Vector (Vec 64) 16) : BuilderM Unit := do
  let _ ← Vector.ofFnM fun k : Fin 8 => do
    let word ← xor (← xor cv[k] state[k]) state[k.val + 8]
    output (outputName k) word
  return ()

/-- The compression, of its inputs: the state before the rounds, the twelve rounds, and the
outputs. -/
def compression (inp : Inputs) : BuilderM Unit := do
  let iv ← ivConstants
  let v12 ← xor iv[4] inp.counter
  let v14 ← xor iv[6] inp.final
  let state : Vector (Vec 64) 16 :=
    #v[inp.cv[0], inp.cv[1], inp.cv[2], inp.cv[3], inp.cv[4], inp.cv[5], inp.cv[6], inp.cv[7],
       iv[0], iv[1], iv[2], iv[3], v12, iv[5], v14, iv[7]]
  let state ← applyRounds 12 0 state inp.block
  outputWords inp.cv state

/-- The chip's program: the inputs, then the compression. -/
def program : BuilderM Unit := readInputs >>= compression

/-- The BLAKE2b compression chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def compressionChip : Chip := build readInputs compression

theorem compressionChip_eq : compressionChip = build readInputs compression := by
  unfold compressionChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (readInputs.run {}).2.finish

/-- The chip's inputs, with `id` finding each by name: the chaining value, the block, the
counter and the final block's mask. -/
def inputSegmentsOf (id : String → Nat) : List Segment :=
  [⟨64, 8, Vector.ofFn fun k : Fin 8 => id ("chaining_value_" ++ toString k.val)⟩,
    ⟨64, 16, Vector.ofFn fun k : Fin 16 => id ("block_" ++ toString k.val)⟩,
    ⟨64, 1, #v[id "counter"]⟩, ⟨64, 1, #v[id "final"]⟩]

/-- The chip's interface: its inputs, then the output words. -/
def compressionInterface : Interface where
  inputs := inputSegmentsOf compressionChip.input
  outputs := [⟨64, 8, Vector.ofFn fun k => compressionChip.output (outputName k)⟩]

/-- What soundness rests on, of what the declaration of the inputs alone builds. -/
theorem declaredSoundChecks :
    (⟨inputSegmentsOf declaredChip.input, compressionInterface.outputs⟩ : Interface).InputsOf
        declaredChip ∧ declaredChip.Sound = true ∧
      declaredChip.committedWidths.all (· ≤ 64) = true := by decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    compressionInterface.InputsOf compressionChip ∧ compressionChip.Sound = true ∧
      compressionChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : compressionChip.input = declaredChip.input := by
    rw [compressionChip_eq]; exact build_input readInputs compression
  have hsegments : compressionInterface =
      ⟨inputSegmentsOf declaredChip.input, compressionInterface.outputs⟩ := by
    unfold compressionInterface
    rw [hinput]
  rw [hsegments, compressionChip_eq]
  exact build_sound declaredSoundChecks

/-- The BLAKE2b compression chip, with its interface. -/
def compressionTyped : TypedChip where
  name := "blake2b compression"
  chip := compressionChip
  interface := compressionInterface
  sound := soundChecks

end Gadgets.Blake2b
