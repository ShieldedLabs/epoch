import Epoch.Gadgets.FieldLimbs
import Epoch.Gadgets.FieldRow
import Epoch.Gadgets.FieldHint
import Epoch.Gadgets.Chord

/-!
# The power round chip

A partial round of Poseidon in one chip. From a state `w` and round constants `k`, with
`x = w₀ + k₀`, `v₁ = w₁ + k₁` and `v₂ = w₂ + k₂`, the round's result is a public matrix applied
to `(x^5, v₁, v₂)`, the matrix having a row that starts with one. The chip checks five equations
modulo the prime:

* `x^2` and `x^4`, by squares;
* the row that starts with one, `x * x^4 + c₁ v₁ + c₂ v₂`, so that the fifth power is never a
  value of its own;
* the other two rows, each as a combination of the first row's result with `v₁` and `v₂`.

Every value's residues are taken once and shared by the equations. A row's quotient has one bit
more than a field value.

The chip's inputs are the state, the constants, and the values that are numbers modulo the prime
of them: the squares, the second square's quotient and the rows' results. What takes `x`, `v₁`
or `v₂` as numbers, which only the chip holds, hints compute inside it: the other quotients, with
their top bits, and every value's residues.

The design is ShieldedLabs/epoch-joinsplit's `powerRound`.
-/

namespace Gadgets.PowerRound

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-- The round's public numbers: the first row's two multipliers of `v₁` and `v₂`, and each
other row's three, of the first row's result, `v₁` and `v₂`. -/
structure Rows where
  unit  : Nat × Nat
  left  : Nat × Nat × Nat
  right : Nat × Nat × Nat

/-- One width's residues of the round's thirteen values. -/
structure RoundResidues where
  width        : Nat
  x            : Residues width
  square       : Residues width
  squareQ      : Residues width
  fourth       : Residues width
  fourthQ      : Residues width
  v1           : Residues width
  v2           : Residues width
  unitQ        : Residues width
  unit         : Residues width
  leftQ        : Residues width
  left         : Residues width
  rightQ       : Residues width
  right        : Residues width

/-- The chip's values. -/
structure Values where
  x       : Limbs
  square  : Limbs
  squareQ : Limbs
  fourth  : Limbs
  fourthQ : Limbs
  v1      : Limbs
  v2      : Limbs
  unitQ   : Limbs
  unit    : Limbs
  leftQ   : Limbs
  left    : Limbs
  rightQ  : Limbs
  right   : Limbs
  /-- Bit 255 of each row's quotient: the first row's, the left's and the right's. -/
  tops    : Vec 3

/-- One width's residues of the round's values, each a hint of the value. -/
def roundResidueHints (values : Values) (j : Nat) : BuilderM RoundResidues := do
  return ⟨j, ← residueHints values.x j, ← residueHints values.square j,
    ← residueHints values.squareQ j, ← residueHints values.fourth j,
    ← residueHints values.fourthQ j, ← residueHints values.v1 j, ← residueHints values.v2 j,
    ← residueHints values.unitQ j, ← residueHints values.unit j, ← residueHints values.leftQ j,
    ← residueHints values.left j, ← residueHints values.rightQ j, ← residueHints values.right j⟩

/-- A term of a row: `scale` times `word`. -/
def term {w : Nat} (scale : Int) (word : Vec w) : Scaled := ⟨w, word, scale⟩

/-- The first row's terms other than the product: `p q + r - c₁ v₁ - c₂ v₂`, for the quotient
with its top bit. -/
def unitTerms (rows : Rows) {w : Nat} (q r v1 v2 : Vec w) (top : Vec 1) : List Scaled :=
  [term prime q, term (prime * 2 ^ 255) top, term 1 r, term (-(rows.unit.1 : Int)) v1,
    term (-(rows.unit.2 : Int)) v2]

/-- Another row's terms: `p q + r - c₀ u - c₁ v₁ - c₂ v₂`, for `u` the first row's result. -/
def otherTerms (c : Nat × Nat × Nat) {w : Nat} (q r u v1 v2 : Vec w) (top : Vec 1) :
    List Scaled :=
  [term prime q, term (prime * 2 ^ 255) top, term 1 r, term (-(c.1 : Int)) u,
    term (-(c.2.1 : Int)) v1, term (-(c.2.2 : Int)) v2]

/-- The five equations modulo one modulus, on words of the values: residues, or low bits. For a
power of two the product's row takes one column more than the others. -/
def congruences (rows : Rows) (columns : Nat) (wrap : Wrap) {w : Nat}
    (x square squareQ fourth fourthQ v1 v2 unitQ unit leftQ left rightQ right : Vec w)
    (tops : Vec 3) : BuilderM Unit := do
  let top0 ← slice tops 0 1
  let top1 ← slice tops 1 1
  let top2 ← slice tops 2 1
  squareCongruence columns wrap x squareQ square
  squareCongruence columns wrap square fourthQ fourth
  rowCongruence columns wrap x fourth (unitTerms rows unitQ unit v1 v2 top0)
  linearCongruence columns wrap (otherTerms rows.left leftQ left unit v1 v2 top1)
  linearCongruence columns wrap (otherTerms rows.right rightQ right unit v1 v2 top2)

/-- One width's checks: each value's residues are its own, and the residues satisfy the five
equations modulo `2^j - 1` and modulo `2^j + 1`. -/
def checkWidth (rows : Rows) (values : Values) (r : RoundResidues) : BuilderM Unit := do
  checkResidues values.x r.x
  checkResidues values.square r.square
  checkResidues values.squareQ r.squareQ
  checkResidues values.fourth r.fourth
  checkResidues values.fourthQ r.fourthQ
  checkResidues values.v1 r.v1
  checkResidues values.v2 r.v2
  checkResidues values.unitQ r.unitQ
  checkResidues values.unit r.unit
  checkResidues values.leftQ r.leftQ
  checkResidues values.left r.left
  checkResidues values.rightQ r.rightQ
  checkResidues values.right r.right
  congruences rows r.width .cyclic r.x.cyclic r.square.cyclic r.squareQ.cyclic r.fourth.cyclic
    r.fourthQ.cyclic r.v1.cyclic r.v2.cyclic r.unitQ.cyclic r.unit.cyclic r.leftQ.cyclic
    r.left.cyclic r.rightQ.cyclic r.right.cyclic values.tops
  congruences rows r.width .negacyclic r.x.negacyclic r.square.negacyclic r.squareQ.negacyclic
    r.fourth.negacyclic r.fourthQ.negacyclic r.v1.negacyclic r.v2.negacyclic r.unitQ.negacyclic
    r.unit.negacyclic r.leftQ.negacyclic r.left.negacyclic r.rightQ.negacyclic
    r.right.negacyclic values.tops

/-- The low `width` bits of a value's first limb. -/
def low (x : Limbs) (width : Nat) : BuilderM (Vec width) := slice x.limb0 0 width

/-- The five equations, given the values' residues for every width: the squares and the rows'
results canonical; the equations modulo `2^59`; and each width's checks. -/
def checkRound (rows : Rows) (values : Values) (residues : List RoundResidues) :
    BuilderM Unit := do
  canonical prime values.square
  canonical prime values.fourth
  canonical prime values.unit
  canonical prime values.left
  canonical prime values.right
  let top0 ← slice values.tops 0 1
  let top1 ← slice values.tops 1 1
  let top2 ← slice values.tops 2 1
  squareCongruence 59 .dropped (← low values.x 59) (← low values.squareQ 59)
    (← low values.square 59)
  squareCongruence 59 .dropped (← low values.square 59) (← low values.fourthQ 59)
    (← low values.fourth 59)
  rowCongruence 60 .dropped (← low values.x 60) (← low values.fourth 60)
    (unitTerms rows (← low values.unitQ 60) (← low values.unit 60) (← low values.v1 60)
      (← low values.v2 60) top0)
  linearCongruence 59 .dropped (otherTerms rows.left (← low values.leftQ 59)
    (← low values.left 59) (← low values.unit 59) (← low values.v1 59) (← low values.v2 59) top1)
  linearCongruence 59 .dropped (otherTerms rows.right (← low values.rightQ 59)
    (← low values.right 59) (← low values.unit 59) (← low values.v1 59) (← low values.v2 59)
    top2)
  residues.foldlM (fun _ r => checkWidth rows values r) ()

/-- The chip's inputs: the state, the round's constants, the squares, the second square's
quotient, and each row's result. -/
structure Inputs where
  w0      : Limbs
  w1      : Limbs
  w2      : Limbs
  k0      : Limbs
  k1      : Limbs
  k2      : Limbs
  square  : Limbs
  fourth  : Limbs
  fourthQ : Limbs
  unit    : Limbs
  left    : Limbs
  right   : Limbs

/-- The names of the chip's inputs in limbs, in order. -/
def valueNames : List String :=
  ["w0", "w1", "w2", "k0", "k1", "k2", "square", "fourth", "fourth_quotient", "unit", "left",
    "right"]

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let w0 ← limbs "w0"
  let w1 ← limbs "w1"
  let w2 ← limbs "w2"
  let k0 ← limbs "k0"
  let k1 ← limbs "k1"
  let k2 ← limbs "k2"
  let square ← limbs "square"
  let fourth ← limbs "fourth"
  let fourthQ ← limbs "fourth_quotient"
  let unit ← limbs "unit"
  let left ← limbs "left"
  let right ← limbs "right"
  return ⟨w0, w1, w2, k0, k1, k2, square, fourth, fourthQ, unit, left, right⟩

/-- The quotient of another row, `c₀ u + c₁ v₁ + c₂ v₂` divided by the prime, less its top bit:
a hint of the row's values. -/
def otherQuotientHint (c : Nat × Nat × Nat) (u v1 v2 : Limbs) : BuilderM Limbs := do
  let c0 ← constantLimbs c.1
  let c1 ← constantLimbs c.2.1
  let c2 ← constantLimbs c.2.2
  hintLimbs (.sumProductsQuotient prime) [c0, u, c1, v1, c2, v2]

/-- The chip's checks, of its inputs: the constants are added to the state, and the five
equations hold, with the quotients that take the sums and every residue hinted: the first
square's quotient is `x * x` divided by the prime, the first row's `x * x^4 + c₁ v₁ + c₂ v₂`
divided by it. -/
def checks (rows : Rows) (inputs : Inputs) : BuilderM Unit := do
  let x ← addField prime inputs.w0 inputs.k0
  let v1 ← addField prime inputs.w1 inputs.k1
  let v2 ← addField prime inputs.w2 inputs.k2
  let squareQ ← productQuotientHint prime x x
  let c1 ← constantLimbs rows.unit.1
  let c2 ← constantLimbs rows.unit.2
  let unitQ ← hintLimbs (.sumProductsQuotient prime) [x, inputs.fourth, c1, v1, c2, v2]
  let leftQ ← otherQuotientHint rows.left inputs.unit v1 v2
  let rightQ ← otherQuotientHint rows.right inputs.unit v1 v2
  let tops ← topsHint (.inr x :: .inr inputs.fourth ::
    (topsTerms 0 [(rows.unit.1, v1), (rows.unit.2, v2)] unitQ inputs.unit ++
      topsTerms 1 [(rows.left.1, inputs.unit), (rows.left.2.1, v1), (rows.left.2.2, v2)] leftQ
        inputs.left ++
      topsTerms 2 [(rows.right.1, inputs.unit), (rows.right.2.1, v1), (rows.right.2.2, v2)]
        rightQ inputs.right))
  let values : Values := ⟨x, inputs.square, squareQ, inputs.fourth, inputs.fourthQ, v1, v2, unitQ,
    inputs.unit, leftQ, inputs.left, rightQ, inputs.right, tops⟩
  let residues ← pairWidths.mapM (roundResidueHints values)
  checkRound rows values residues

/-- The chip's program: the inputs, then the checks. -/
def program (rows : Rows) : BuilderM Unit := inputs >>= checks rows

/-- The power round chip for `rows`. It is irreducible, so that elaboration never evaluates
it. -/
@[irreducible] def roundChip (rows : Rows) : Chip := build inputs (checks rows)

theorem roundChip_eq (rows : Rows) : roundChip rows = build inputs (checks rows) := by
  unfold roundChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs, with `id` finding each by name: the values in limbs. -/
def inputSegmentsOf (id : String → Nat) : List Segment :=
  valueNames.flatMap (Chord.limbSegments id)

/-- The chip's inputs. -/
def inputSegments (rows : Rows) : List Segment := inputSegmentsOf (roundChip rows).input

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨inputSegmentsOf declaredChip.input, []⟩ : Interface).InputsOf declaredChip ∧
      declaredChip.Sound = true ∧ declaredChip.committedWidths.all (· ≤ 64) = true := by
  decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks (rows : Rows) :
    (⟨inputSegments rows, []⟩ : Interface).InputsOf (roundChip rows) ∧
      (roundChip rows).Sound = true ∧ (roundChip rows).committedWidths.all (· ≤ 64) = true := by
  have hinput : (roundChip rows).input = declaredChip.input := by
    rw [roundChip_eq]; exact build_input inputs (checks rows)
  have hsegments : inputSegments rows = inputSegmentsOf declaredChip.input := by
    unfold inputSegments
    rw [hinput]
  rw [hsegments, roundChip_eq]
  exact build_sound declaredSoundChecks

/-- The power round chip for `rows`, named `name`, with its interface. -/
def round (name : String) (rows : Rows) : TypedChip where
  name := name
  chip := roundChip rows
  interface := ⟨inputSegments rows, []⟩
  sound := soundChecks rows

end Gadgets.PowerRound
