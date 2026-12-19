import Epoch.Gadgets.FieldSquare

/-!
# Field values that hints compute

What a field chip's rows check but do not compute, made where it is used: limbs of a product, a
quotient or a slope, and a value's residues, each a committed vector whose witness source is a
hint (`WitnessSource.hint`). Witness generation computes them from the limbs they are made from,
so a chip needs no hint code of its own.

To the rows a hinted vector is free, as an input is: other rows must check it.
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

/-- The limbs of `x` as a hint's argument: positions and widths, least significant first. -/
def Limbs.hintArgument (x : Limbs) : List (Nat × Nat) :=
  [(x.limb0.expr, 64), (x.limb1.expr, 64), (x.limb2.expr, 64), (x.limb3.expr, 63)]

/-- Limbs of what hint `op` computes from `arguments`. -/
def hintLimbs (op : HintOp) (arguments : List Limbs) : BuilderM Limbs := do
  let args := arguments.map Limbs.hintArgument
  return ⟨← hint 64 op args 0, ← hint 64 op args 64, ← hint 64 op args 128,
    ← hint 63 op args 192⟩

/-- `a * b` modulo `p`, in limbs. -/
def productHint (p : Nat) (a b : Limbs) : BuilderM Limbs := hintLimbs (.productRemainder p) [a, b]

/-- `a * b` divided by `p`, in limbs. -/
def productQuotientHint (p : Nat) (a b : Limbs) : BuilderM Limbs :=
  hintLimbs (.productQuotient p) [a, b]

/-- `a / b` in the field of prime `p`, in limbs: a slope from its rise and its run. -/
def quotientHint (p : Nat) (a b : Limbs) : BuilderM Limbs := hintLimbs (.quotient p) [a, b]

/-- The residues of `x` for width `j`. -/
def residueHints (x : Limbs) (j : Nat) : BuilderM (Residues j) := do
  let args := [x.hintArgument]
  return ⟨← hint (2 * j) (.fold j) args 0, ← hint j (.cyclic j) args 0,
    ← hint (j + 1) (.negacyclic j) args 0⟩

/-- One width's residues of `a`, `q` and `r`, for a square's checks. -/
def squarePairHints (a q r : Limbs) (j : Nat) : BuilderM SquareResidues := do
  return ⟨j, ← residueHints a j, ← residueHints q j, ← residueHints r j⟩

/-- Every width's residues of `a`, `q` and `r`, for a square's checks. -/
def squareResidueHints (a q r : Limbs) : BuilderM (List SquareResidues) :=
  pairWidths.mapM (squarePairHints a q r)

/-! ## The top bits of three rows' quotients

A chip of three rows modulo the prime `p` holds each row's quotient as 255 bits `q` and one top
bit `t`: the row says `S = p (q + 2^255 t) + r`, for `S` its sum of products and `r` its result.
The chip takes the three top bits as one vector of 3 bits, so one hint computes them together:
`t₀ + 2 t₁ + 4 t₂` is `(S₀ - p q₀ - r₀) + 2 (S₁ - p q₁ - r₁) + 4 (S₂ - p q₂ - r₂)` modulo any
number that `p 2^255 - 1` is a multiple of and that is above 7, the sum being
`p 2^255 (t₀ + 2 t₁ + 4 t₂)`. Modulo such a number a subtraction is a multiplication by the
number less one, so the sum is one of products (`HintOp.sumProductsRemainder`). -/

/-- The modulus of the hint of three top bits: `prime * 2^255` is one modulo it
(`topsModulus_spec`), and it is above 7. -/
def topsModulus : Nat := 13

/-- Row `i`'s part of the sum whose remainder modulo `topsModulus` is the three top bits, as the
products' factors in order, a constant or a value: `2^i (Σ c x - p q - r)`, for the row's
`terms`, each a constant `c` and a value `x`, its quotient's low 255 bits `q` and its result
`r`. A product of two values is not among `terms`: where row 0 has one, it is added as it is. -/
def topsTerms {α : Type} (i : Nat) (terms : List (Nat × α)) (q r : α) : List (Nat ⊕ α) :=
  terms.flatMap (fun term => [.inl (2 ^ i * term.1 % topsModulus), .inr term.2]) ++
    [.inl ((topsModulus - 1) * 2 ^ i * prime % topsModulus), .inr q,
      .inl ((topsModulus - 1) * 2 ^ i % topsModulus), .inr r]

/-- A factor as a hint's argument: a value's limbs, or a constant below `2^64` as one limb. -/
def topsArgument : Nat ⊕ Limbs → BuilderM (List (Nat × Nat))
  | .inl n => do return [((← constant 64 n).expr, 64)]
  | .inr x => pure x.hintArgument

/-- The top bits of three rows' quotients, bit `i` row `i`'s: the remainder modulo `topsModulus`
of the sum of the products of `factors`, in pairs. -/
def topsHint (factors : List (Nat ⊕ Limbs)) : BuilderM (Vec 3) := do
  hint 3 (.sumProductsRemainder topsModulus) (← factors.mapM topsArgument) 0

end Gadgets.FieldProduct
