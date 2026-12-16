/-!
# Chip IR

The IR that circuits are written in before they are lowered to the chip R1CS of
`Epoch/R1CS.lean`: a straight-line program over vectors of bits.

A chip has committed vectors, which the witness stores, and a list of expressions, each a
vector whose bits are GF(2)-affine in the committed bits. Its constraints are AND constraints:
for every bit position `i` of the three sides, `a[i] ∧ b[i] = c[i]`. Expressions refer to
earlier expressions by their position in the list. Vectors are at most 64 bits wide;
lowering rejects a wider one.
Bit 0 is the least significant bit when a vector is read as an integer.

Placement is a separate pass, in `Epoch/Arithmetization/Layout.lean`.
-/

namespace Arithmetization

/-- How an expression's bits are computed. Positions refer to earlier expressions. -/
inductive Op where
  /-- The bits of committed vector `id`. -/
  | committed (id : Nat)
  /-- The bits of `value`. -/
  | constant (value : Nat)
  /-- The bitwise XOR of two expressions of the same width. -/
  | xor (a b : Nat)
  /-- Bit `i` is bit `(i + amount) mod width` of the input. -/
  | rotateRight (input amount : Nat)
  /-- Bit `i` is bit `i - amount` of the input, or zero when `i < amount`. -/
  | shiftLeft (input amount : Nat)
  /-- Every bit is bit 0 of the input, which has width 1. -/
  | broadcast (input : Nat)
  /-- Bit `i` is bit `i + low` of the input. -/
  | slice (input low : Nat)
  deriving DecidableEq, Repr

/-- An expression with its width. -/
structure Expression where
  /-- The number of bits in the expression. -/
  width : Nat
  /-- How the expression's bits are computed. -/
  op    : Op
  deriving DecidableEq, Repr

/-- R1CS rows over GF(2): for each bit position `i < width`, `a[i] ∧ b[i] = c[i]`, with the
expressions at positions `a`, `b` and `c`. -/
structure AndConstraint where
  /-- The position of the left expression. -/
  a     : Nat
  /-- The position of the right expression. -/
  b     : Nat
  /-- The position of the expression the AND of the other two must equal. -/
  c     : Nat
  /-- The number of bit positions constrained, the width of all three expressions. -/
  width : Nat
  deriving DecidableEq, Repr

/-- A committed vector with a name. -/
structure NamedVector where
  /-- The name the chip's interface knows the vector by. -/
  name : String
  /-- Which of the chip's committed vectors it is, by index. -/
  id   : Nat
  deriving DecidableEq, Repr

/-- How witness generation computes a committed vector, from expressions before the committed
vector's own. This is not a constraint: a committed vector is only as constrained as the AND
constraints make it. -/
inductive WitnessSource where
  /-- Supplied from outside the chip: the value the call passes. -/
  | input
  /-- The bitwise AND of two expressions. -/
  | and (x y : Nat)
  /-- The sum of two expressions as integers, modulo `2 ^ width`, XORed with a mask if there is
  one. -/
  | sum (x y : Nat) (mask : Option Nat)
  /-- The sum of two expressions and bit 0 of a third, the carry in, as integers, modulo
  `2 ^ width`. -/
  | sumWithCarry (x y carryIn : Nat)
  /-- The carry out of the sum of two expressions of `width` bits and bit 0 of a third, the carry
  in: one bit. -/
  | carryOut (x y carryIn : Nat) (width : Nat)
  /-- The value of an expression, stored so that a copy constraint can read it. -/
  | expression (x : Nat)
  deriving DecidableEq, Repr

/-- The constraints of one invocation, with its named inputs and outputs, and how witness
generation computes each committed vector. -/
structure Chip where
  /-- The width of each committed vector, by index. -/
  committedWidths : List Nat
  /-- The chip's expressions, which positions index. -/
  expressions     : List Expression
  /-- The AND constraints one invocation must satisfy. -/
  andConstraints  : List AndConstraint
  /-- The vectors a call supplies, by name. -/
  inputs          : List NamedVector
  /-- The vectors a call reads back, by name. -/
  outputs         : List NamedVector
  /-- How witness generation computes each committed vector, by index. -/
  witnessSources  : List WitnessSource
  deriving DecidableEq, Repr, Inhabited

/-- The committed vector of the first entry named `name` in `vectors`, or 0 if there is none. -/
def NamedVector.lookup (vectors : List NamedVector) (name : String) : Nat :=
  ((vectors.find? (·.name == name)).map (·.id)).getD 0

/-- The committed vector of the input named `name`. -/
def Chip.input (chip : Chip) (name : String) : Nat := NamedVector.lookup chip.inputs name

/-- The committed vector of the output named `name`. -/
def Chip.output (chip : Chip) (name : String) : Nat := NamedVector.lookup chip.outputs name

/-- The positions an operation reads are all below `j`. -/
def Op.readsBelow (j : Nat) : Op → Bool
  | .committed _       => true
  | .constant _        => true
  | .xor a b           => a < j && b < j
  | .rotateRight x _   => x < j
  | .shiftLeft x _     => x < j
  | .broadcast x       => x < j
  | .slice x _         => x < j

/-- Every expression from position `j` on reads only earlier positions. -/
def readsEarlierFrom : Nat → List Expression → Bool
  | _, [] => true
  | j, e :: rest => e.op.readsBelow j && readsEarlierFrom (j + 1) rest

/-- The positions a witness source reads are all below `j`. -/
def WitnessSource.readsBelow (j : Nat) : WitnessSource → Bool
  | .input          => true
  | .and x y        => x < j && y < j
  | .sum x y mask   => x < j && y < j && mask.all (· < j)
  | .sumWithCarry x y c => x < j && y < j && c < j
  | .carryOut x y c _ => x < j && y < j && c < j
  | .expression x   => x < j

/-- From position `j` on, each expression that reads a committed vector comes after every
position that vector's witness source reads, so witness generation, which computes the vector
when it reaches it, has what it needs. A vector with no source reads nothing. -/
def sourcesReadEarlierFrom (sources : List WitnessSource) : Nat → List Expression → Bool
  | _, [] => true
  | j, e :: rest =>
    (match e.op with
      | .committed id => (sources.getD id .input).readsBelow j
      | _ => true) &&
      sourcesReadEarlierFrom sources (j + 1) rest

/-- A map from naturals to naturals, by their digits in bijective base 2: key 0 is the root,
`2m + 1` is `m` in the `one` branch and `2m + 2` is `m` in the `two` branch. A lookup or an
insert takes as many steps as the key has digits, so the kernel checks a chip's widths in steps
near its size. -/
inductive NatMap where
  /-- The map with no keys. -/
  | empty
  /-- The map with `value` at key 0, and the `one` and `two` branches below it. -/
  | node (value : Option Nat) (one two : NatMap)
  deriving Inhabited

/-- The value at key `k`. -/
def NatMap.get? : NatMap → Nat → Option Nat
  | .empty, _ => none
  | .node value one two, k =>
    if k = 0 then value else if k % 2 = 1 then one.get? (k / 2) else two.get? (k / 2 - 1)

/-- The value at the root of `m`. -/
def NatMap.value : NatMap → Option Nat
  | .empty => none
  | .node value _ _ => value

/-- The `one` branch of `m`. -/
def NatMap.one : NatMap → NatMap
  | .empty => .empty
  | .node _ one _ => one

/-- The `two` branch of `m`. -/
def NatMap.two : NatMap → NatMap
  | .empty => .empty
  | .node _ _ two => two

/-- `m` with key `k` holding `x`, if `k` is below `fuel`. -/
def NatMap.insertFuel (x : Nat) : Nat → NatMap → Nat → NatMap
  | 0, m, _ => m
  | fuel + 1, m, k =>
    if k = 0 then .node (some x) m.one m.two
    else if k % 2 = 1 then .node m.value (insertFuel x fuel m.one (k / 2)) m.two
    else .node m.value m.one (insertFuel x fuel m.two (k / 2 - 1))

/-- `m` with key `k` holding `x`. -/
def NatMap.insert (m : NatMap) (k x : Nat) : NatMap := NatMap.insertFuel x (k + 1) m k

/-- The width at position `x` of `widths`, or 0. -/
def NatMap.width (widths : NatMap) (x : Nat) : Nat := (widths.get? x).getD 0

/-- An operation of width `w` reads only bits below the widths of what it reads, given the
widths of the committed vectors and `widthOf` each position: a committed vector is at least `w`
wide, and so is an operand, except that a broadcast reads one bit and a slice from `low` reads
`low + w`. -/
def Op.widthsFit (committedWidths : List Nat) (widthOf : Nat → Nat) (w : Nat) : Op → Bool
  | .committed id      => w ≤ committedWidths.getD id 0
  | .constant _        => true
  | .xor a b           => w ≤ widthOf a && w ≤ widthOf b
  | .rotateRight x _   => w ≤ widthOf x
  | .shiftLeft x _     => w ≤ widthOf x
  | .broadcast x       => w == 0 || 1 ≤ widthOf x
  | .slice x low       => w == 0 || low + w ≤ widthOf x

/-- From position `j` on, every expression reads only bits below the widths of what it reads,
with `widths` the widths of the positions before `j`. Returns the widths of every position, or
none if one does not. -/
def widthsFitFrom (committedWidths : List Nat) : NatMap → Nat → List Expression → Option NatMap
  | widths, _, [] => some widths
  | widths, j, e :: rest =>
    if e.op.widthsFit committedWidths widths.width e.width then
      widthsFitFrom committedWidths (widths.insert j e.width) (j + 1) rest
    else none

/-- Every AND constraint reads only bits below its sides' widths, given the widths of the
positions: each side is at least as wide as the constraint. -/
def constraintsFit (widths : NatMap) (constraints : List AndConstraint) : Bool :=
  constraints.all fun c =>
    c.width ≤ widths.width c.a && c.width ≤ widths.width c.b && c.width ≤ widths.width c.c

/-- Every expression and AND constraint of `chip` reads only bits below the widths of what it
reads, so that its constraints mean the same whatever lies above a vector's width. -/
def Chip.WidthsFit (chip : Chip) : Bool :=
  match widthsFitFrom chip.committedWidths .empty 0 chip.expressions with
  | some widths => constraintsFit widths chip.andConstraints
  | none => false

/-- The chip's inputs are distinct committed vectors, each with source `input`: witness
generation stores what the call passes. -/
def Chip.InputsPlain (chip : Chip) : Bool :=
  (chip.inputs.map (·.id)).Nodup &&
    chip.inputs.all fun n => chip.witnessSources.getD n.id .input == .input

/-- The chip is well formed: every expression reads only earlier ones, and its inputs, and its
outputs, have distinct names, every committed vector's witness source reads only positions
before it, it reads only bits below the widths of what it reads, and its inputs are plain. -/
def Chip.WellFormed (chip : Chip) : Bool :=
  readsEarlierFrom 0 chip.expressions &&
    (chip.inputs.map (·.name)).Nodup && (chip.outputs.map (·.name)).Nodup &&
    sourcesReadEarlierFrom chip.witnessSources 0 chip.expressions && chip.WidthsFit &&
    chip.InputsPlain

/-! ## Meaning -/

/-- The bits of a vector, bit `i` at `i`. Only bits below the vector's width are meaningful. -/
abbrev Bits := Nat → Bool

/-- An expression's bits, given the committed vectors `v` and the bits `prior` of the
expressions before it. -/
def Op.eval (v : Nat → Bits) (prior : Nat → Bits) (width : Nat) : Op → Bits
  | .committed id      => v id
  | .constant value    => fun i => value.testBit i
  | .xor a b           => fun i => prior a i ^^ prior b i
  | .rotateRight x n   => fun i => prior x ((i + n) % width)
  | .shiftLeft x n     => fun i => if n ≤ i then prior x (i - n) else false
  | .broadcast x       => fun _ => prior x 0
  | .slice x low       => fun i => prior x (i + low)


/-- The bits of the expression at each position of a list given in reverse, last expression
first, with committed vectors `v`. Positions past the end read as zero. -/
def valueRev (v : Nat → Bits) : List Expression → Nat → Bits
  | [] => fun _ _ => false
  | e :: rest => fun j =>
    if j = rest.length then e.op.eval v (valueRev v rest) e.width else valueRev v rest j

/-- The bits of the expression at position `j` of `expressions`. -/
def value (v : Nat → Bits) (expressions : List Expression) (j : Nat) : Bits :=
  valueRev v expressions.reverse j

/-- The first `w` bits of `f` as a `w`-bit vector. -/
def toWord (w : Nat) (f : Bits) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin w => f i)).cast (by simp)

/-- Every AND constraint of `chip` holds on committed vectors `v`. -/
def Chip.Holds (chip : Chip) (v : Nat → Bits) : Prop :=
  ∀ c ∈ chip.andConstraints, ∀ i < c.width,
    (value v chip.expressions c.a i && value v chip.expressions c.b i) =
      value v chip.expressions c.c i

/-- What source `source` says of committed vector `out`, of width `w`, given the bits `val` of
the expressions: the value witness generation computes for it, below its width. An input is
whatever the call passes. -/
def WitnessSource.Holds (val : Nat → Bits) (w : Nat) (out : Bits) : WitnessSource → Prop
  | .input => True
  | .and x y => ∀ i < w, out i = (val x i && val y i)
  | .sum x y mask => toWord w out =
      (toWord w (val x) + toWord w (val y)) ^^^ ((mask.map fun m => toWord w (val m)).getD 0)
  | .sumWithCarry x y c => toWord w out =
      toWord w (val x) + toWord w (val y) + BitVec.ofNat w (val c 0).toNat
  | .carryOut x y c width => ∀ i < w, out i =
      (decide (i = 0) && ((toWord width (val x)).toNat + (toWord width (val y)).toNat +
        (val c 0).toNat).testBit width)
  | .expression x => ∀ i < w, out i = val x i

/-- What source `source` computes for a committed vector of width `w`, given the bits `val` of
the expressions and, for an input, the bits `input` the call passes: `Holds` of it
(`WitnessSource.holds_compute`). -/
def WitnessSource.compute (val : Nat → Bits) (w : Nat) (input : Bits) : WitnessSource → Bits
  | .input => input
  | .and x y => fun i => val x i && val y i
  | .sum x y mask => fun i =>
    ((toWord w (val x) + toWord w (val y)) ^^^
      ((mask.map fun m => toWord w (val m)).getD 0)).getLsbD i
  | .sumWithCarry x y c => fun i =>
    (toWord w (val x) + toWord w (val y) + BitVec.ofNat w (val c 0).toNat).getLsbD i
  | .carryOut x y c width => fun i =>
    decide (i = 0) && ((toWord width (val x)).toNat + (toWord width (val y)).toNat +
      (val c 0).toNat).testBit width
  | .expression x => val x

/-- The bits of each position of a list of expressions given in reverse, as witness generation
computes them with inputs `inputs`: a committed vector is what its source computes from the
positions before it. -/
def computeRev (sources : List WitnessSource) (widths : List Nat) (inputs : Nat → Bits) :
    List Expression → Nat → Bits
  | [] => fun _ _ => false
  | e :: rest => fun j =>
    if j = rest.length then
      e.op.eval (fun id => (sources.getD id .input).compute
        (computeRev sources widths inputs rest) (widths.getD id 0) (inputs id))
        (computeRev sources widths inputs rest) e.width
    else computeRev sources widths inputs rest j

/-- The committed vectors witness generation computes for `chip` with inputs `inputs`: each is
what its source computes from the positions, an input what the call passes. -/
def Chip.compute (chip : Chip) (inputs : Nat → Bits) : Nat → Bits := fun id =>
  (chip.witnessSources.getD id .input).compute
    (computeRev chip.witnessSources chip.committedWidths inputs chip.expressions.reverse)
    (chip.committedWidths.getD id 0) (inputs id)

/-- Every committed vector of `chip` holds, on committed vectors `v`, what its witness source
computes. -/
def Chip.Computes (chip : Chip) (v : Nat → Bits) : Prop :=
  ∀ (id : Nat) (source : WitnessSource), chip.witnessSources[id]? = some source →
    source.Holds (value v chip.expressions) (chip.committedWidths.getD id 0) (v id)

end Arithmetization
