import Epoch.Spec.Blake3
import Epoch.Arithmetization.Log

/-!
# The BLAKE3 compression gadget

One compression of a block, with the next chaining value as its result. It is an ordinary
program (`compress`), which any program can run inline, and a chip of that program
(`compression`), which any program can call.

The inputs are the chaining value (8 words), the block (16 words), the counter (64 bits), the
block length and the flags. The chip is laid out as the reference prover's (`epoch-joinsplit`,
`lean/Circuit/Blake3.lean`), word for word: 14 words of inputs, three words for each pair of
half `G`s, and the result in four words of its own. A prover need not run
the chip's witness program to fill its frame: a writer by hand, which computes the compression
on words and writes each frame's words directly, was written for this layout during development
and filled the same witness. It is not kept; nothing here rules one out. A caller that hashes two values in an order a bit chooses swaps them first
(`Gadgets.swap`).
-/

namespace Gadgets.Blake3

open Arithmetization

/-- The four state words `G` mixes. -/
structure Mixed where
  /-- The word `a`. -/
  a : Value 32
  /-- The word `b`. -/
  b : Value 32
  /-- The word `c`. -/
  c : Value 32
  /-- The word `d`. -/
  d : Value 32

/-- Half of `G`, on two sets of state words at once, as the reference prover's builder writes
it: `a ← a + b + m`, `d ← (d ⊕ a) ⋙ r₁`, `c ← c + d`, `b ← (b ⊕ c) ⋙ r₂` for `g` with `m`
and for `h` with `n`. Each addition of `g` is followed by the same addition of `h`, and the
first starts a word, so the two sums share a word, lane for lane, and their rows a gate. The
additions whose results are XORed into `d` or `b` commit that XOR instead of the sum. -/
def halfPair (g h : Mixed) (m n : Value 32) (r₁ r₂ : Nat) : CircuitM (Mixed × Mixed) := do
  align true false
  let sum ← wrappingAdd g.a g.b
  let sum' ← wrappingAdd h.a h.b
  let (a, mixed) ← wrappingAddXor sum m g.d
  let (a', mixed') ← wrappingAddXor sum' n h.d
  let d := mixed.rotateRight r₁
  let d' := mixed'.rotateRight r₁
  let (c, mixed₂) ← wrappingAddXor g.c d g.b
  let (c', mixed₂') ← wrappingAddXor h.c d' h.b
  return (⟨a, mixed₂.rotateRight r₂, c, d⟩, ⟨a', mixed₂'.rotateRight r₂, c', d'⟩)

/-- Two of a round's `G`s: the state words each mixes and the two message words it takes. The
two mix different state words. -/
structure PairStep where
  /-- The index of the first `G`'s state word `a`. -/
  a : Fin 16
  /-- The index of the first `G`'s state word `b`. -/
  b : Fin 16
  /-- The index of the first `G`'s state word `c`. -/
  c : Fin 16
  /-- The index of the first `G`'s state word `d`. -/
  d : Fin 16
  /-- The index of the first `G`'s first message word. -/
  x : Fin 16
  /-- The index of the first `G`'s second message word. -/
  y : Fin 16
  /-- The index of the second `G`'s state word `a`. -/
  a' : Fin 16
  /-- The index of the second `G`'s state word `b`. -/
  b' : Fin 16
  /-- The index of the second `G`'s state word `c`. -/
  c' : Fin 16
  /-- The index of the second `G`'s state word `d`. -/
  d' : Fin 16
  /-- The index of the second `G`'s first message word. -/
  x' : Fin 16
  /-- The index of the second `G`'s second message word. -/
  y' : Fin 16
  /-- The second `G` mixes none of the first's state words. -/
  apart : ∀ i ∈ [a', b', c', d'], i ∉ [a, b, c, d]

/-- Two `G`s at once: two halves each, with rotations 16 and 12, then 8 and 7. -/
def quarterPair (state : Vector (Value 32) 16) (p : PairStep) (m : Vector (Value 32) 16) :
    CircuitM (Vector (Value 32) 16) := do
  let (g, h) ← halfPair ⟨state[p.a], state[p.b], state[p.c], state[p.d]⟩
    ⟨state[p.a'], state[p.b'], state[p.c'], state[p.d']⟩ m[p.x] m[p.x'] 16 12
  let (g, h) ← halfPair g h m[p.y] m[p.y'] 8 7
  let state := ((state.set p.a g.a).set p.b g.b |>.set p.c g.c).set p.d g.d
  return ((state.set p.a' h.a).set p.b' h.b |>.set p.c' h.c).set p.d' h.d

/-- The steps of a round, as in `Blake3.round`, two `G`s at a time: the four columns, then the
four diagonals. -/
def roundSteps : List PairStep :=
  [⟨0, 4, 8, 12, 0, 1, 1, 5, 9, 13, 2, 3, by decide⟩,
   ⟨2, 6, 10, 14, 4, 5, 3, 7, 11, 15, 6, 7, by decide⟩,
   ⟨0, 5, 10, 15, 8, 9, 1, 6, 11, 12, 10, 11, by decide⟩,
   ⟨2, 7, 8, 13, 12, 13, 3, 4, 9, 14, 14, 15, by decide⟩]

/-- One round: `G` at each of `roundSteps`. -/
def applyRound (state m : Vector (Value 32) 16) : CircuitM (Vector (Value 32) 16) :=
  roundSteps.foldlM (fun s p => quarterPair s p m) state

/-- `n` rounds, permuting the message after each. -/
def applyRounds :
    Nat → Vector (Value 32) 16 → Vector (Value 32) 16 → CircuitM (Vector (Value 32) 16)
  | 0, s, _ => pure s
  | n + 1, s, m => do
    let s ← applyRound s m
    applyRounds n s (Vector.ofFn fun i => m[_root_.Blake3.MSG_PERMUTATION[i]])

/-- The inputs of one compression: the chaining value, the block, the counter, the block length
and the flags, in the order and the words the reference prover's chip takes them. -/
abbrev Inputs :=
  Vector (Value 32) 8 × Vector (Value 32) 16 × Value 64 × Value 32 × Value 32

/-- One compression: the next chaining value, `state[k] ⊕ state[k + 8]` after the rounds, in
four words of its own, as the reference prover's chip has it. -/
def compress (inputs : Inputs) : CircuitM (Vector (Value 32) 8) := do
  let (cv, block, counter, blockLength, flags) := inputs
  let iv : Vector (Value 32) 8 :=
    Vector.ofFn fun i => Value.constant 32 _root_.Blake3.IV[i].toNat
  let state : Vector (Value 32) 16 :=
    #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
       iv[0], iv[1], iv[2], iv[3], counter.slice 0 32, counter.slice 32 32, blockLength, flags]
  let state ← applyRounds 7 state block
  align true true
  Vector.ofFnM fun k : Fin 8 => materialize (state[k.val].xor state[k.val + 8])

/-- What a compression means: the BLAKE3 chaining value of the chaining value, the block, the
counter, the block length and the flags. -/
def compressWords (inputs : Wires.Meaning Inputs) : Vector (BitVec 32) 8 :=
  let (cv, block, counter, blockLength, flags) := inputs
  _root_.Blake3.chainingValue cv block counter blockLength flags

/-- The compression chip. Its name is the reference prover's for the chip of this layout; the
name has no effect on what the chip means. -/
def compression : Template Inputs (Vector (Value 32) 8) := Template.of "blake3Compress" compress

end Gadgets.Blake3
