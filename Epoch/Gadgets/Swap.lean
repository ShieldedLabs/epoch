import Epoch.Arithmetization.Log

/-!
# Conditional swap

`swap bit x y` is `(x, y)` if `bit` is 0 and `(y, x)` if it is 1, written as the reference
prover's builder writes it (`epoch-joinsplit`, `lean/Circuit/Builder.lean`, `swap`): the left
result is committed, pinned by rows `bit ∧ (x ⊕ y) = left ⊕ x`, and the right result is
`x ⊕ y ⊕ left`. Values that the rows cannot read, such as a called chip's results, are first
stored (`own`). Inside a chip whose inputs they are, as in the Merkle node chip, nothing is
stored; there the reference's rows and the rows `t = bit ∧ (x ⊕ y)`, `(x ⊕ t, y ⊕ t)` measure
the same, and these are kept because they are
the reference's.
-/

namespace Gadgets

open Arithmetization

/-- `(x, y)` if `bit` is 0, and `(y, x)` if it is 1. -/
def swap {w n : Nat} (bit : Value 1) (x y : Vector (Value w) n) :
    CircuitM (Vector (Value w) n × Vector (Value w) n) := do
  let bit ← own bit
  let x ← Vector.ofFnM fun i : Fin n => own x[i]
  let y ← Vector.ofFnM fun i : Fin n => own y[i]
  align true true
  let left ← Vector.ofFnM fun i : Fin n => commit w (.mux bit.term x[i].term y[i].term)
  let _ ← Vector.ofFnM fun i : Fin n =>
    pushRow (bit.broadcast w) (x[i].xor y[i]) (left[i].xor x[i])
  return (left, Vector.ofFn fun i => (x[i].xor y[i]).xor left[i])

end Gadgets
