import Epoch.Arithmetization.IR

/-!
# Chip builder

A Lean mirror of the Rust `ChipBuilder`: each operation appends the same expressions,
committed vectors and AND constraints, in the same order, so that a circuit written here
produces the same `Chip` as its Rust original. Proofs reason about the builder program, and a
compiled check compares the lowered chip with the one Rust exports. Placement is not the
builder's concern: `Epoch/Arithmetization/Layout.lean` computes it afterwards, as Rust's
`ChipLayout` does.

The state holds its lists last element first, so that each operation is one cons.
-/

namespace Arithmetization

/-- A vector of the chip being built, `w` bits wide: an expression position. Its width is part
of its type, so programs and their proofs never carry width facts; Rust checks the same widths
when it builds. -/
structure Vec (w : Nat) where
  expr : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The chip built so far, each list last element first, with the lengths of the
expression and committed lists. -/
structure BuildState where
  expressions    : List Expression := []
  numExpressions : Nat := 0
  committed      : List Nat := []
  numCommitted   : Nat := 0
  constraints    : List AndConstraint := []
  inputs         : List NamedVector := []
  outputs        : List NamedVector := []
  sources        : List WitnessSource := []

abbrev BuilderM := StateM BuildState

/-- The chip a finished build state describes. -/
def BuildState.finish (s : BuildState) : Chip where
  committedWidths := s.committed.reverse
  expressions     := s.expressions.reverse
  andConstraints  := s.constraints.reverse
  inputs          := s.inputs.reverse
  outputs         := s.outputs.reverse
  witnessSources  := s.sources.reverse

/-- Run a builder program from the empty state and return its chip. -/
def build (program : BuilderM Unit) : Chip :=
  (program.run {}).2.finish

namespace Builder

def addExpression (op : Op) (width : Nat) : BuilderM (Vec width) :=
  modifyGet fun s =>
    (⟨s.numExpressions⟩,
     { s with expressions := ⟨width, op⟩ :: s.expressions,
              numExpressions := s.numExpressions + 1 })

/-- A new committed vector, which witness generation computes from `source`. -/
def addCommitted (width : Nat) (source : WitnessSource) : BuilderM (Vec width) := do
  let id := (← get).numCommitted
  let vector ← addExpression (.committed id) width
  modify fun s => { s with committed := width :: s.committed, numCommitted := id + 1,
                           sources := source :: s.sources }
  return vector

/-- Push the AND constraint `a ∧ b = c`. -/
def pushConstraint {w : Nat} (a b c : Vec w) : BuilderM Unit :=
  modify fun s => { s with constraints := ⟨a.expr, b.expr, c.expr, w⟩ :: s.constraints }

def input (name : String) (width : Nat) : BuilderM (Vec width) := do
  let vector ← addCommitted width .input
  modify fun s => { s with inputs := ⟨name, (s.numCommitted - 1)⟩ :: s.inputs }
  return vector

/-- The vector of `f 0`, …, `f (n - 1)`, run in that order. -/
def ofFnM {α : Type} : (n : Nat) → (Fin n → BuilderM α) → BuilderM (Vector α n)
  | 0, _ => pure #v[]
  | n + 1, f => do
    let first ← ofFnM n fun i => f i.castSucc
    let last ← f (Fin.last n)
    return first.push last

/-- `n` inputs named `name_0` onward. -/
def inputs (name : String) (n width : Nat) : BuilderM (Vector (Vec width) n) :=
  ofFnM n fun i => input (name ++ "_" ++ toString i.val) width

def constant (width value : Nat) : BuilderM (Vec width) := addExpression (.constant value) width

section

variable {w : Nat}

def xor (a b : Vec w) : BuilderM (Vec w) := addExpression (.xor a.expr b.expr) w

def rotateRight (a : Vec w) (amount : Nat) : BuilderM (Vec w) :=
  addExpression (.rotateRight a.expr amount) w

def shiftLeft (a : Vec w) (amount : Nat) : BuilderM (Vec w) :=
  addExpression (.shiftLeft a.expr amount) w

/-- `bit`, one bit, repeated `width` times. -/
def broadcast (bit : Vec 1) (width : Nat) : BuilderM (Vec width) :=
  addExpression (.broadcast bit.expr) width

def and (x y : Vec w) : BuilderM (Vec w) := do
  let product ← addCommitted w (.and x.expr y.expr)
  pushConstraint x y product
  return product

def assertAndZero (x y : Vec w) : BuilderM Unit := do
  let zero ← constant w 0
  pushConstraint x y zero

def assertZero (value : Vec w) : BuilderM Unit := do
  let ones ← constant w (2 ^ w - 1)
  assertAndZero value ones

/-- The committed vector that `value` reads directly in `s`, if it is one. -/
def committedId? (s : BuildState) (value : Vec w) : Option Nat :=
  match (s.expressions.reverse[value.expr]?).map (·.op) with
  | some (Op.committed id) => some id
  | _ => none

/-- Name `value` as an output, committing it first unless it is a committed vector. -/
def output (name : String) (value : Vec w) : BuilderM Unit := do
  let s ← get
  match committedId? s value with
  | some id => modify fun t => { t with outputs := ⟨name, id⟩ :: t.outputs }
  | none =>
    let stored ← addCommitted w (.expression value.expr)
    let difference ← xor stored value
    assertZero difference
    modify fun t => { t with outputs := ⟨name, s.numCommitted⟩ :: t.outputs }

/-- `v` with its top bit 0: shifted up one place, then rotated back. -/
def clearTopBit (v : Vec w) : BuilderM (Vec w) := do
  let shifted ← shiftLeft v 1
  rotateRight shifted 1

/-- The rows saying `sum = x + y` modulo `2 ^ width`; returns `x ^ y` and `y ^ sum`. -/
def pushAdditionRows (x y sum : Vec w) : BuilderM (Vec w × Vec w) := do
  let xY ← xor x y
  let carry ← xor xY sum
  let ySum ← xor y sum
  let bSide ← clearTopBit ySum
  let next ← rotateRight carry 1
  let xBelowTop ← clearTopBit x
  let cSide ← xor next xBelowTop
  pushConstraint xY bSide cSide
  return (xY, ySum)

/-- `x + y` modulo `2 ^ width`, committing the sum. -/
def wrappingAdd (x y : Vec w) : BuilderM (Vec w) := do
  let sum ← addCommitted w (.sum x.expr y.expr none)
  let _ ← pushAdditionRows x y sum
  return sum

/-- `x + y` modulo `2 ^ width` and `(x + y) ^ mask`, committing the latter. -/
def wrappingAddXor (x y mask : Vec w) : BuilderM (Vec w × Vec w) := do
  let sumXorMask ← addCommitted w (.sum x.expr y.expr (some mask.expr))
  let sum ← xor sumXorMask mask
  let _ ← pushAdditionRows x y sum
  return (sum, sumXorMask)

end

end Builder

end Arithmetization
