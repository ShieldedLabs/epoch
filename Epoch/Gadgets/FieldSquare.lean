import Epoch.Gadgets.FieldProduct

/-!
# The Pallas field square

The square relation, as part of a chip's program: values `a`, `q` and `r`, each 255 bits, satisfy
it exactly when `a * a = p * q + r` and `r < p`, for `p` the Pallas base field's prime. It is the
field product's relation with both factors the same value, checked modulo the same moduli, at
about three quarters of the cost: a chip that squares a value of its own holds the relation
itself, where a product of two of its values takes a call of the product chip.
`Proofs/Gadgets/FieldSquare.lean` proves it sound.

A square needs fewer summands than a product. With the value split in halves,
`(low + 2^h * high)^2 = low^2 + 2^(2h) * high^2 + 2 * 2^h * low * high`: the product of the halves
is wanted doubled, which is what the signed digits of one half give (`subtractTwiceProduct`), so
it takes half the words of a product and each is half as long. The squares of the halves are
split again, down to words of eight bits, whose bits are multiplied directly.

The summands are short words at any column, pieces for every modulus.
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

namespace Summands

variable {k : Nat}

/-- Subtract `2 * x * y * 2 ^ shift`. Digit `j` of `y` adds `(1 - 2 y_j) * 2^(shift + j) * x`: the
word `x` with every bit XORed with `y_j`, less `y_j` times the word's weight. The digits together
add `(2^n - 1 - 2 y) * 2^shift * x`, for `y` of `n` bits, and the last step takes the first part
of that away. -/
def subtractTwiceProduct (s : Summands k) {wx wy : Nat} (x : Vec wx) (y : Vec wy)
    (shift : Nat) : BuilderM (Summands k) := do
  let s ← (List.range wy).foldlM (fun (s : Summands k) j => do
    if s.kept (shift + j) 1 = 0 then return s
    let digit ← slice y j 1
    let s ← s.add (← xor x (← broadcast digit wx)) (shift + j)
    s.scaled digit (-((2 ^ wx - 1) * 2 ^ (shift + j)))) s
  s.scaled x (-((2 ^ wy - 1) * 2 ^ shift))

/-- Subtract `x * x * 2 ^ shift`, for `x` of `w` bits. A word of at most eight bits gives its bits,
each at twice its place, and each bit's products with the bits above it, at double weight. A
longer word gives the squares of its halves and twice the halves' product. -/
def subtractSquare : Nat → Summands k → (w : Nat) → Vec w → Nat → BuilderM (Summands k)
  | 0, s, _, _, _ => pure s
  | fuel + 1, s, w, x, shift =>
    if s.kept shift 1 = 0 then pure s
    else if w ≤ 8 then
      (List.range w).foldlM (fun (s : Summands k) i => do
        let bit ← slice x i 1
        let s ← s.add bit (shift + 2 * i) true
        let above := s.kept (shift + 2 * i + 2) (w - i - 1)
        if above = 0 then return s
        s.add (← and (← broadcast bit above) (← slice x (i + 1) above)) (shift + 2 * i + 2) true) s
    else do
      let half := w / 2
      let low ← slice x 0 half
      let high ← slice x half (w - half)
      let s ← subtractSquare fuel s half low shift
      let s ← subtractSquare fuel s (w - half) high (shift + 2 * half)
      s.subtractTwiceProduct low high (shift + half)

end Summands

/-- `a * a = p * q + r` modulo the modulus of `columns` columns under `wrap`, for values or
residues of `w` bits. -/
def squareCongruence (columns : Nat) (wrap : Wrap) {w : Nat} (a q r : Vec w) : BuilderM Unit := do
  let s : Summands columns := { wrap }
  let s ← s.subtractSquare w w a 0
  let s ← s.scaled q prime
  let s ← s.add r 0
  s.check

/-- The three values' residues for one width. -/
structure SquareResidues where
  width : Nat
  a     : Residues width
  q     : Residues width
  r     : Residues width

/-- One width's residues of the three values, as inputs: `a16_fold` onward for width 16, for the
names given. -/
def squarePairInputs (a q r : String) (j : Nat) : BuilderM SquareResidues := do
  let name := fun (value : String) => value ++ toString j
  return ⟨j, ← residueInputs (name a) j, ← residueInputs (name q) j, ← residueInputs (name r) j⟩

/-- The three values' residues for every width, as inputs. -/
def squareResidueInputs (a q r : String) : BuilderM (List SquareResidues) :=
  pairWidths.mapM (squarePairInputs a q r)

/-- One width's checks: the three values' residues are theirs, and the residues satisfy the two
congruences. -/
def checkSquarePair (a q r : Limbs) (pair : SquareResidues) : BuilderM Unit := do
  checkResidues a pair.a
  checkResidues q pair.q
  checkResidues r pair.r
  squareCongruence pair.width .cyclic pair.a.cyclic pair.q.cyclic pair.r.cyclic
  squareCongruence pair.width .negacyclic pair.a.negacyclic pair.q.negacyclic pair.r.negacyclic

/-- `a * a = p * q + r` and `r < p`, given the three values' residues for every width: `r`
canonical; the congruence modulo `2^59`; and each width's checks. -/
def checkSquare (a q r : Limbs) (residues : List SquareResidues) : BuilderM Unit := do
  canonical prime r
  squareCongruence 59 .dropped (← slice a.limb0 0 59) (← slice q.limb0 0 59) (← slice r.limb0 0 59)
  residues.foldlM (fun _ pair => checkSquarePair a q r pair) ()

end Gadgets.FieldProduct
