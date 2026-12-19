import Epoch.Arithmetization.TypedChip

/-!
# Chip builder

A chip is written as a program: each operation appends expressions, committed vectors and AND
constraints, and `build` runs the program to give the `Chip`. `build` checks the chip the program
describes, once, and gives it only if it is sound (`Chip.checked`): so that every chip built is
sound needs no check of any one chip, and a chip whose check passes is exactly what its program
describes. Proofs reason about the program,
not the chip it builds. Placement is not the builder's concern:
`Epoch/Arithmetization/Layout.lean` computes it afterwards.

The state holds its lists last element first, so that each operation is one cons. It also lists
the constraints that are assertions: those no committed vector's witness source accounts for, so
that a chip's constraints hold exactly when its committed vectors are what their sources compute
and its assertions hold (`CompleteSpec.holds_iff`).
-/

namespace Arithmetization

/-- A vector of the chip being built, `w` bits wide: an expression position. Its width is part
of its type, so programs and their proofs never carry width facts. -/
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
  /-- The constraints that are assertions, last first. The chip does not record them. -/
  assertions     : List AndConstraint := []

abbrev BuilderM := StateM BuildState

/-- The chip a finished build state describes. -/
def BuildState.finish (s : BuildState) : Chip where
  committedWidths := s.committed.reverse
  expressions     := s.expressions.reverse
  andConstraints  := s.constraints.reverse
  inputs          := s.inputs.reverse
  outputs         := s.outputs.reverse
  witnessSources  := s.sources.reverse

/-- The chip no assignment satisfies, with inputs `inputs` and committed widths `widths`: its one
constraint has the row `1 ∧ 1 = 0`. It is sound, and it is not well formed, its constraint being
wider than its expressions: so a built chip that is well formed is its program's. -/
def Chip.refusing (widths : List Nat) (inputs : List NamedVector) : Chip where
  committedWidths := widths
  expressions := [⟨1, .constant 1⟩, ⟨1, .constant 0⟩]
  andConstraints := [⟨0, 0, 1, 2⟩]
  inputs := inputs
  outputs := []
  witnessSources := []

/-- `chip`, if it is sound, its committed vectors are at most 64 bits, and its inputs, with their
widths, are those of `declared`; if not, the chip no assignment satisfies, with the inputs of
`declared`. -/
def Chip.checked (chip declared : Chip) : Chip :=
  if chip.Sound && chip.committedWidths.all (· ≤ 64) && decide (chip.inputs = declared.inputs) &&
      decide (chip.inputs.map (fun n => chip.committedWidth n.id) =
        declared.inputs.map (fun n => declared.committedWidth n.id)) then chip
  else Chip.refusing declared.committedWidths declared.inputs

/-- Run a builder program from the empty state and return its chip, checked: `declare`, which
declares the inputs, then `body` on its result. What `checked` gives has the inputs `declare`
alone declares, so a chip's interface is found by running `declare`, not `body`. A program with
no `body` declares what it builds. -/
def build {α : Type} (declare : BuilderM α) (body : α → BuilderM Unit := fun _ => pure ()) :
    Chip :=
  let declared := declare.run {}
  ((body declared.1).run declared.2).2.finish.checked declared.2.finish

/-- The inputs of a checked chip are the declared ones. -/
theorem Chip.checked_inputs (chip declared : Chip) :
    (chip.checked declared).inputs = declared.inputs := by
  unfold Chip.checked
  split
  · next hok =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.2
  · rfl

/-- **A checked chip has what soundness rests on**, if the declared chip has: the interface's
inputs are its inputs, it is sound, and its committed vectors are at most 64 bits. Nothing here
evaluates `chip`. -/
theorem Chip.checked_sound {I : Interface} {chip declared : Chip}
    (h : I.InputsOf declared ∧ declared.Sound = true ∧
      declared.committedWidths.all (· ≤ 64) = true) :
    I.InputsOf (chip.checked declared) ∧ (chip.checked declared).Sound = true ∧
      (chip.checked declared).committedWidths.all (· ≤ 64) = true := by
  obtain ⟨hI, hS, hW⟩ := h
  unfold Chip.checked
  split
  · next hok =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hs, hw⟩, hin⟩, hwid⟩ := hok
    refine ⟨?_, hs, hw⟩
    unfold Interface.InputsOf at hI ⊢
    rw [← hI, hin]
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hi := congrArg (·[i]?) hwid
    simp only [List.getElem?_map, hin] at hi
    rw [List.getElem?_eq_getElem (by simpa using h₂)] at hi
    simpa using hi
  · refine ⟨hI, ?_, hW⟩
    simp only [Chip.Sound, Bool.and_eq_true] at hS ⊢
    exact ⟨⟨rfl, hS.1.2⟩, by simp [Chip.refusing]⟩

/-- **A built chip has what soundness rests on**, if what its declaration alone builds has: the
kernel finds that by running the declaration, with no evaluation of the body. -/
theorem build_sound {α : Type} {I : Interface} {declare : BuilderM α} {body : α → BuilderM Unit}
    (h : I.InputsOf (declare.run {}).2.finish ∧ (declare.run {}).2.finish.Sound = true ∧
      (declare.run {}).2.finish.committedWidths.all (· ≤ 64) = true) :
    I.InputsOf (build declare body) ∧ (build declare body).Sound = true ∧
      (build declare body).committedWidths.all (· ≤ 64) = true :=
  Chip.checked_sound h

/-- A built chip finds its inputs by name as what its declaration alone builds does. -/
theorem build_input {α : Type} (declare : BuilderM α) (body : α → BuilderM Unit) :
    (build declare body).input = (declare.run {}).2.finish.input :=
  funext fun name => congrArg (NamedVector.lookup · name) (Chip.checked_inputs _ _)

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

/-- A committed vector of `width` bits holding bits `low` on of what hint `op` computes from
`arguments` (`WitnessSource.hint`). The rows leave it free, as they leave an input; it has no
name, and other rows must check it. -/
def hint (width : Nat) (op : HintOp) (arguments : List (List (Nat × Nat))) (low : Nat) :
    BuilderM (Vec width) :=
  addCommitted width (.hint op arguments low)

/-- `n` inputs named `name_0` onward. -/
def inputs (name : String) (n width : Nat) : BuilderM (Vector (Vec width) n) :=
  Vector.ofFnM fun i : Fin n => input (name ++ "_" ++ toString i.val) width

def constant (width value : Nat) : BuilderM (Vec width) := addExpression (.constant value) width

section

variable {w : Nat}

def xor (a b : Vec w) : BuilderM (Vec w) := addExpression (.xor a.expr b.expr) w

def rotateRight (a : Vec w) (amount : Nat) : BuilderM (Vec w) :=
  addExpression (.rotateRight a.expr amount) w

def shiftLeft (a : Vec w) (amount : Nat) : BuilderM (Vec w) :=
  addExpression (.shiftLeft a.expr amount) w

/-- Bits `low` to `low + width - 1` of `a`. -/
def slice (a : Vec w) (low width : Nat) : BuilderM (Vec width) :=
  addExpression (.slice a.expr low) width

/-- `a` at bits `low` to `low + w - 1` of a vector `width` bits wide, zero elsewhere. -/
def place (a : Vec w) (low width : Nat) : BuilderM (Vec width) :=
  addExpression (.place a.expr low w) width

/-- A constant linear map of `a` over GF(2), `width` bits wide: bit `i` is the XOR of the bits of
`a` at the set bits of `masks[i]`. -/
def linear (a : Vec w) (masks : List Nat) (width : Nat) : BuilderM (Vec width) :=
  addExpression (.linear a.expr masks) width

/-- `bit`, one bit, repeated `width` times. -/
def broadcast (bit : Vec 1) (width : Nat) : BuilderM (Vec width) :=
  addExpression (.broadcast bit.expr) width

def and (x y : Vec w) : BuilderM (Vec w) := do
  let product ← addCommitted w (.and x.expr y.expr)
  pushConstraint x y product
  return product

/-- Assert `x ∧ y = 0`, bit by bit. -/
def assertAndZero (x y : Vec w) : BuilderM Unit := do
  let zero ← constant w 0
  let c : AndConstraint := ⟨x.expr, y.expr, zero.expr, w⟩
  modify fun s => { s with constraints := c :: s.constraints, assertions := c :: s.assertions }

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
    -- `difference = 0`: the rows that make `stored` its source's value, not an assertion.
    let ones ← constant w (2 ^ w - 1)
    let zero ← constant w 0
    pushConstraint difference ones zero
    modify fun t => { t with outputs := ⟨name, s.numCommitted⟩ :: t.outputs }

/-- `v` with its top bit 0: shifted up one place, then rotated back. -/
def clearTopBit (v : Vec w) : BuilderM (Vec w) := do
  let shifted ← shiftLeft v 1
  rotateRight shifted 1

/-- The sides of the rows saying `sum = x + y` modulo `2 ^ width`, `xY ∧ bSide = cSide`:
returns `xY = x ^ y`, `y ^ sum`, `bSide` and `cSide`. -/
def additionSides (x y sum : Vec w) : BuilderM (Vec w × Vec w × Vec w × Vec w) := do
  let xY ← xor x y
  let carry ← xor xY sum
  let ySum ← xor y sum
  let bSide ← clearTopBit ySum
  let next ← rotateRight carry 1
  let xBelowTop ← clearTopBit x
  let cSide ← xor next xBelowTop
  return (xY, ySum, bSide, cSide)

/-- The rows saying `sum = x + y` modulo `2 ^ width`; returns `x ^ y` and `y ^ sum`. -/
def pushAdditionRows (x y sum : Vec w) : BuilderM (Vec w × Vec w) := do
  let (xY, ySum, bSide, cSide) ← additionSides x y sum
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

/-- Asserts `x = y` where `guard` is 1, and nothing where it is 0: the rows
`broadcast(guard) ∧ (x ⊕ y) = 0`. -/
def assertEqualWhere (guard : Vec 1) (x y : Vec w) : BuilderM Unit := do
  let spread ← broadcast guard w
  let difference ← xor x y
  assertAndZero spread difference

/-- The rows saying `sum = x + y + carryIn` modulo `2 ^ width`, with `carryIn` one bit: those of
`pushAdditionRows`, with the top row saying the carry into position 0 is `carryIn`. Returns
`x ^ y` and `y ^ sum`. -/
def pushCarryAdditionRows (x y sum : Vec w) (carryIn : Vec 1) : BuilderM (Vec w × Vec w) := do
  let (xY, ySum, bSide, cSide) ← additionSides x y sum
  let spread ← broadcast carryIn w
  let atTop ← shiftLeft spread (w - 1)
  let cSideCarry ← xor cSide atTop
  pushConstraint xY bSide cSideCarry
  return (xY, ySum)

/-- `x + y + carryIn` modulo `2 ^ width`, committing the sum. -/
def addWithCarry (x y : Vec w) (carryIn : Vec 1) : BuilderM (Vec w) := do
  let sum ← addCommitted w (.sumWithCarry x.expr y.expr carryIn.expr)
  let _ ← pushCarryAdditionRows x y sum carryIn
  return sum

/-- `x + y + carryIn` modulo `2 ^ width`, and the carry out of it, committing both. The carry
out is one more row at the top position: `(x ⊕ y)[top] ∧ (y ⊕ sum)[top] = carryOut ⊕ x[top]`. -/
def addWithCarryOut (x y : Vec w) (carryIn : Vec 1) : BuilderM (Vec w × Vec 1) := do
  let sum ← addCommitted w (.sumWithCarry x.expr y.expr carryIn.expr)
  let (xY, ySum) ← pushCarryAdditionRows x y sum carryIn
  let carryOut ← addCommitted 1 (.carryOut x.expr y.expr carryIn.expr w)
  let a ← slice xY (w - 1) 1
  let b ← slice ySum (w - 1) 1
  let xTop ← slice x (w - 1) 1
  let c ← xor carryOut xTop
  pushConstraint a b c
  return (sum, carryOut)

end

end Builder

end Arithmetization
