import Epoch.Gadgets.FieldSquare

/-!
# Congruences of a row of field values

A product chip checks `a * b = p * q + r` one modulus at a time, on the values' residues. The
same summands check any equation of a product and constant multiples of values, such as a row of
a matrix with public entries: `a * b = Σ cᵢ xᵢ` modulo one modulus (`rowCongruence`), or
`0 = Σ cᵢ xᵢ` (`linearCongruence`), the quotient and the remainder being among the `xᵢ`. So a
chip of several equations takes each value's residues once.
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

/-- A term of a row: a word, and the constant it is multiplied by. -/
structure Scaled where
  width : Nat
  word  : Vec width
  scale : Int

/-- The place whose weight is half of one, modulo the modulus: twice a product at that place is
the product. Modulo a power of two there is none. -/
def halfShift : Wrap → Nat → Nat
  | .cyclic, columns => columns - 1
  | .negacyclic, columns => 2 * columns - 1
  | .dropped, _ => 0

/-- The modulus a row's congruence with a product holds for: that of the summands, or half of it
for a power of two, where the whole row is doubled. -/
def rowModulus : Wrap → Nat → Int
  | .cyclic, columns => 2 ^ columns - 1
  | .negacyclic, columns => 2 ^ columns + 1
  | .dropped, columns => 2 ^ (columns - 1)

/-- `0 = Σ scale * word` modulo the modulus of `columns` columns under `wrap`. -/
def linearCongruence (columns : Nat) (wrap : Wrap) (terms : List Scaled) : BuilderM Unit := do
  let s ← terms.foldlM (fun s term => s.scaled term.word term.scale)
    ({ wrap } : Summands columns)
  s.check

/-- `a * b = Σ scale * word` modulo `rowModulus wrap columns`. -/
def rowCongruence (columns : Nat) (wrap : Wrap) {wa wb : Nat} (a : Vec wa) (b : Vec wb)
    (terms : List Scaled) : BuilderM Unit := do
  let s : Summands columns := { wrap }
  let s ← s.subtractTwiceProduct a b (halfShift wrap columns)
  let double : Int := if wrap = .dropped then 2 else 1
  let s ← terms.foldlM (fun s term => s.scaled term.word (double * term.scale)) s
  s.check

end Gadgets.FieldProduct
