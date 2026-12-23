import Epoch.Arithmetization.Log

/-!
# Conditional swap

`swap bit x y` is `(x, y)` if `bit` is 0 and `(y, x)` if it is 1, written as the reference
prover's builder writes it (`epoch-joinsplit`, `lean/Circuit/Builder.lean`, `swap`): the left
result is committed, pinned by rows `bit ∧ (x ⊕ y) = left ⊕ x`, and the right result is
`x ⊕ y ⊕ left`. Values that the rows cannot read, such as a called chip's results, are first
stored (`own`). Inside a chip whose inputs they are, as in a network's chip, nothing is
stored. A stored operand of 64 bits or more starts a word, as the reference's builder places a
called chip's results.
-/

namespace Gadgets

open Arithmetization

/-- `(x, y)` if `bit` is 0, and `(y, x)` if it is 1. -/
def swap {w n : Nat} (bit : Value 1) (x y : Vector (Value w) n) :
    CircuitM (Vector (Value w) n × Vector (Value w) n) := do
  let bit ← own bit
  align (decide (64 ≤ n * w) && x.toList.any (!·.term.IsOwn)) false
  let x ← Vector.ofFnM fun i : Fin n => own x[i]
  align (decide (64 ≤ n * w) && y.toList.any (!·.term.IsOwn)) false
  let y ← Vector.ofFnM fun i : Fin n => own y[i]
  align true true
  let left ← Vector.ofFnM fun i : Fin n => commit w (.mux bit.term x[i].term y[i].term)
  let _ ← Vector.ofFnM fun i : Fin n =>
    pushRow (bit.broadcast w) (x[i].xor y[i]) (left[i].xor x[i])
  return (left, Vector.ofFn fun i => (x[i].xor y[i]).xor left[i])

end Gadgets
