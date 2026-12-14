import Epoch.Arithmetization.IR
import Epoch.R1CS

/-!
# Lowering a chip to the R1CS

One invocation of a circuit `Chip` as an `R1CS.Chip` of `Epoch/R1CS.lean`, as the Rust
`chip_system` module builds it, using the placement `Chip.layout` computes as Rust's `ChipLayout`
does:

- Columns are packed 64 to a word: column `c` is bit `c % 64` of word `c / 64`.
- Rows are packed 64 to a gate: row `r` is lane `r % 64` of gate `r / 64`. Bit `i` of an AND
  constraint is row `row + i`.
- Each bit of an expression is an affine form over the columns: a list of columns to XOR and a
  constant bit.

The chip's size is given, not computed: `RowsFit` says the constraints' rows come in order,
without overlapping, and fit it. Rows need this because two constraints on one row would
overwrite the lane and drop one of them from the chip. Columns need no such check: lowering's
soundness concludes that the constraints hold on the assignment `decode` reads from the words,
and overlapping or out-of-range columns only restrict which assignment that is, while what a
chip's proofs derive holds for every assignment satisfying its constraints.
-/

namespace Arithmetization

open R1CS

/-! ## Layout -/

/-- The first multiple of `w` at or after `cursor`: where a block of width `w` goes. Rust rejects
width 0; such a block goes at the cursor. -/
def nextMultiple (cursor w : Nat) : Nat := if w = 0 then cursor else (cursor + w - 1) / w * w

/-- The first column of each block of widths `widths`, placed in order from `cursor`, each at
the next multiple of its width. -/
def placeBlocks : Nat → List Nat → List Nat
  | _, [] => []
  | cursor, w :: ws =>
    let column := nextMultiple cursor w
    column :: placeBlocks (column + w) ws

/-- An AND constraint with its first row: bit `i` is at row `row + i`. -/
structure PlacedConstraint extends AndConstraint where
  row : Nat

/-- The constraints placed in order from row `cursor`, each at the next multiple of its width. -/
def placeConstraints : Nat → List AndConstraint → List PlacedConstraint
  | _, [] => []
  | cursor, c :: cs =>
    let row := nextMultiple cursor c.width
    { c with row } :: placeConstraints (row + c.width) cs

/-- The first column of each committed vector of `chip`. -/
def Chip.columns (chip : Chip) : List Nat := placeBlocks 0 chip.committedWidths

/-- The AND constraints of `chip`, placed. -/
def Chip.placedConstraints (chip : Chip) : List PlacedConstraint :=
  placeConstraints 0 chip.andConstraints

/-- The constraints' rows come in order from `cursor`, without overlapping, and end by
`bound`. -/
def rowsFitFrom (bound : Nat) : Nat → List PlacedConstraint → Bool
  | _, [] => true
  | cursor, c :: cs =>
    cursor ≤ c.row && c.row + c.width ≤ bound && rowsFitFrom bound (c.row + c.width) cs

/-- The AND constraints of `chip` fit, in order and without overlapping, in `2 ^ gateLog` gates of
64 rows. -/
def Chip.RowsFit (chip : Chip) (gateLog : Nat) : Bool :=
  rowsFitFrom (2 ^ gateLog * 64) 0 chip.placedConstraints

/-! ## Affine forms -/

/-- A GF(2)-affine form over an invocation's columns: the XOR of `cols` and `const`. -/
structure Form where
  cols  : List Nat
  const : Bool
  deriving DecidableEq, Repr

/-- The sum of two lists of columns, with each column that is in both dropped. Columns are
kept sorted when both lists are. -/
def addColumns : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x = y then addColumns xs ys
    else if x < y then x :: addColumns xs (y :: ys)
    else y :: addColumns (x :: xs) ys

def Form.add (f g : Form) : Form := ⟨addColumns f.cols g.cols, f.const ^^ g.const⟩

def Form.zero : Form := ⟨[], false⟩

/-- An expression's forms bit by bit, given the first column of each committed vector and the
forms of the expressions before it: `Op.eval` with forms for bits. -/
def Op.form (col : Nat → Nat) (prior : Nat → Nat → Form) (width : Nat) : Op → Nat → Form
  | .committed id      => fun i => ⟨[col id + i], false⟩
  | .constant value    => fun i => ⟨[], value.testBit i⟩
  | .xor a b           => fun i => (prior a i).add (prior b i)
  | .rotateRight x n   => fun i => prior x ((i + n) % width)
  | .shiftLeft x n     => fun i => if n ≤ i then prior x (i - n) else Form.zero
  | .broadcast x       => fun _ => prior x 0
  | .slice x low       => fun i => prior x (low + i)

/-- The forms of the expression at each position of a list given in reverse: `valueRev` with
forms. -/
def formRev (col : Nat → Nat) : List Expression → Nat → Nat → Form
  | [] => fun _ _ => Form.zero
  | e :: rest => fun j =>
    if j = rest.length then e.op.form col (formRev col rest) e.width else formRev col rest j

/-- The form of bit `i` of expression `j` from `table` if it is there, and from `formRev`
otherwise; well-formed chips never need the latter. -/
def lookupForm (col : Nat → Nat) (es : List Expression) (table : Array (Array Form))
    (j i : Nat) : Form :=
  match table[j]?.bind fun fs => fs[i]? with
  | some f => f
  | none => formRev col es j i

/-- The forms of every expression of a list given in reverse, below its width, each computed
once from the forms before it. -/
def formTableRev (col : Nat → Nat) : List Expression → Array (Array Form)
  | [] => #[]
  | e :: rest =>
    let t := formTableRev col rest
    t.push (Array.ofFn fun i : Fin e.width => e.op.form col (lookupForm col rest t) e.width i.val)

/-! ## The chip -/

/-- The bit at column `c` of an invocation's words, or `false` past them. -/
def columnBit {numWords : Nat} (words : Fin numWords → Word) (c : Nat) : Bool :=
  if h : c / 64 < numWords then (words ⟨c / 64, h⟩).getLsbD (c % 64) else false

/-- The bit references of a form's columns. A column past the words is left out; a laid-out
chip has none. -/
def Form.refs (numWords : Nat) (f : Form) : Array (LocalBitRef numWords) :=
  (f.cols.filterMap fun c =>
    if h : c / 64 < numWords then some ⟨⟨c / 64, h⟩, ⟨c % 64, Nat.mod_lt _ (by decide)⟩⟩
    else none).toArray

/-- The operand whose lane `k` is form `lane k`. Its lanes are computed once, into an array. -/
def operandOfForms (numWords : Nat) (lane : Lane → Form) : LocalOperand numWords :=
  let refs := Array.ofFn fun k : Lane => (lane k).refs numWords
  { lanes := fun k => refs[k.val]'(by simp [refs])
    const := pack64 fun k => (lane k).const }

/-- The first column of committed vector `id` of `chip`. -/
def Chip.column (chip : Chip) (id : Nat) : Nat := chip.columns.getD id 0

/-- The forms of every expression of `chip`, below its width. -/
def Chip.formTable (chip : Chip) : Array (Array Form) :=
  formTableRev chip.column chip.expressions.reverse

/-- The form on side `side` of row `r` of `chip`, from its form table `table` and its placed
constraints `placed`, or zero on a padding row. -/
def Chip.rowForm (chip : Chip) (table : Array (Array Form)) (placed : List PlacedConstraint)
    (side : AndConstraint → Nat) (r : Nat) : Form :=
  ((placed.find? fun c => c.row ≤ r ∧ r < c.row + c.width).map
    fun c => lookupForm chip.column chip.expressions.reverse table (side c.toAndConstraint)
      (r - c.row)).getD Form.zero

/-- A port reading bits `low` to `low + length - 1` of committed vector `id` at lanes
`lane` onward. -/
structure PortSpec where
  id     : Nat
  low    : Nat
  lane   : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- The operands on side `side` of the `count` gates of `chip`, from its form table `table`:
lane `k` of gate `g` is the form of row `64 * g + k`. The lowered chip looks gates up in this
array, so evaluation finds each row's constraint once, not once per invocation. -/
def Chip.gateOperands (chip : Chip) (table : Array (Array Form)) (placed : List PlacedConstraint)
    (side : AndConstraint → Nat) (numWords count : Nat) : Array (LocalOperand numWords) :=
  Array.ofFn fun g : Fin count =>
    operandOfForms numWords fun k => chip.rowForm table placed side (64 * g.val + k.val)

/-- One invocation of `chip` as an R1CS chip named `name`, with ports `ports`, `2 ^ wordLog` words
and `2 ^ gateLog` gates. -/
def Chip.lower (chip : Chip) (name : String) (ports : List PortSpec)
    (wordLog gateLog : Nat) : R1CS.Chip :=
  let col := chip.column
  let table := chip.formTable
  let placed := chip.placedConstraints
  let numWords := 2 ^ wordLog
  let aOperands := chip.gateOperands table placed (·.a) numWords (2 ^ gateLog)
  let bOperands := chip.gateOperands table placed (·.b) numWords (2 ^ gateLog)
  let cOperands := chip.gateOperands table placed (·.c) numWords (2 ^ gateLog)
  { name    := name
    wordLog := wordLog
    gateLog := gateLog
    numIO   := ports.length
    a := fun g => aOperands[g.val]'(by simp [aOperands, Chip.gateOperands])
    b := fun g => bOperands[g.val]'(by simp [bOperands, Chip.gateOperands])
    c := fun g => cOperands[g.val]'(by simp [cOperands, Chip.gateOperands])
    io := fun p =>
      let port := ports[p.val]'(by simp)
      operandOfForms numWords fun k =>
        if port.lane ≤ k.val ∧ k.val < port.lane + port.length then
          ⟨[col port.id + port.low + (k.val - port.lane)], false⟩
        else Form.zero }

/-- The committed vectors of `chip` that an invocation's words hold. -/
def Chip.decode (chip : Chip) {numWords : Nat} (words : Fin numWords → Word) :
    Nat → Bits :=
  fun id i => columnBit words (chip.column id + i)

end Arithmetization
