import Epoch.Arithmetization.Log

/-!
# Public values

A public word is 64 bits, and a value wider than a word is made public a whole word at a time:
a digest's eight 32-bit words are four public words. The prover's kernels read whole words
fastest. A copy shape the circuit uses fewer than 16 times is split by the prover into one
channel a bit, at a roughly fixed cost each, so a few partial-word bindings of public values
cost about as much as hundreds of compressions.
-/

namespace Gadgets

open Arithmetization

/-- Two 32-bit words as one 64-bit word, `low` its low half. -/
def joined (low high : BitVec 32) : BitVec 64 := high ++ low

/-- Two 32-bit values as one 64-bit value, `low` in its low half. -/
def joinWords (low high : Value 32) : Value 64 :=
  (low.place 0 32 0 64).xor (high.place 0 32 32 64)

/-- Asserts that the eight 32-bit words `words` are the four public words `publics`: words
`2 * j` and `2 * j + 1` are the low and high halves of `publics[j]`. -/
def assertPublicWords (words : Vector (Value 32) 8) (publics : Vector (Value 64) 4) :
    CircuitM Unit := do
  let _ ← Vector.ofFnM fun j : Fin 4 =>
    assertZero ((joinWords words[2 * j.val] words[2 * j.val + 1]).xor publics[j])
  return ()

end Gadgets
