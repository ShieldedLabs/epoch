import Epoch.Spec.Pallas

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
  /-- The low `width` bits of the input, from bit `low`, and zero elsewhere: bit `i` is bit
  `i - low` of the input when `low ≤ i < low + width`. -/
  | place (input low width : Nat)
  /-- A linear map over GF(2) with a constant matrix: bit `i` is the XOR of the input's bits at
  the set bits of `masks[i]`, and zero past the masks. A table is read with it, from the bits
  that say which entry. -/
  | linear (input : Nat) (masks : List Nat)
  deriving DecidableEq, Repr

/-- An expression with its width. -/
structure Expression where
  width : Nat
  op    : Op
  deriving DecidableEq, Repr

/-- R1CS rows over GF(2): for each bit position `i < width`, `a[i] ∧ b[i] = c[i]`, with the
expressions at positions `a`, `b` and `c`. -/
structure AndConstraint where
  a     : Nat
  b     : Nat
  c     : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- A committed vector with a name. -/
structure NamedVector where
  name : String
  id   : Nat
  deriving DecidableEq, Repr

/-- `value` reduced modulo `modulus` as end-around addition reduces it: zero only for zero, and
`modulus` for a nonzero multiple of it. -/
def wrapModulo (value modulus : Nat) : Nat :=
  if value = 0 then 0 else if value % modulus = 0 then modulus else value % modulus

/-- `base ^ exponent` modulo `modulus`, by squaring. -/
def powMod (base exponent modulus : Nat) : Nat :=
  ((List.range (exponent.log2 + 1)).foldl (fun (acc, square) i =>
    (if exponent.testBit i then acc * square % modulus else acc, square * square % modulus))
    (1 % modulus, base % modulus)).1

/-- An operation on numbers that a hint computes: the values a chip's rows check but do not
compute, such as a field product's quotient or a residue. -/
inductive HintOp where
  /-- `a * b` modulo `p`. -/
  | productRemainder (p : Nat)
  /-- `a * b` divided by `p`, rounded down. -/
  | productQuotient (p : Nat)
  /-- `a / b` in the field of prime `p`: `a * b ^ (p - 2)` modulo `p`; zero if `b` is. -/
  | quotient (p : Nat)
  /-- `x` folded modulo `2 ^ (2 * j) - 1` by end-around addition. -/
  | fold (j : Nat)
  /-- The fold of `x` folded once more, modulo `2 ^ j - 1`. -/
  | cyclic (j : Nat)
  /-- The fold of `x` modulo `2 ^ j + 1`. -/
  | negacyclic (j : Nat)
  /-- `a₁ * b₁ + … + aₙ * bₙ` modulo `p`, of the arguments `a₁, b₁, …, aₙ, bₙ`. -/
  | sumProductsRemainder (p : Nat)
  /-- `a₁ * b₁ + … + aₙ * bₙ` divided by `p`, rounded down. -/
  | sumProductsQuotient (p : Nat)
  /-- The split of the scalar `k` over `a - b ω`, the four sub-scalars packed as
  `packedSubScalars` packs them (`shortSplit`). -/
  | scalarSplit (a b : Nat)
  /-- The `x` of `[k] (x, y)` on the Pallas curve, of the arguments `x`, `y`, `k`; `(0, 0)` is
  the point at infinity, given or computed (`multiplyPoint`). -/
  | multiplyPointX
  /-- The `y` of `[k] (x, y)` on the Pallas curve, as `multiplyPointX` has its `x`. -/
  | multiplyPointY
  deriving DecidableEq, Repr

/-- `a₁ * b₁ + … + aₙ * bₙ`, of `a₁, b₁, …, aₙ, bₙ`; a last number without a pair adds nothing. -/
def sumProducts : List Nat → Nat
  | a :: b :: rest => a * b + sumProducts rest
  | _ => 0

/-- How many bits `n` has: zero for zero. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- The product of two Eisenstein integers, each `x₀ + x₁ ω` as `(x₀, x₁)`, where
`ω ^ 2 = -1 - ω`. -/
def eisensteinProduct (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Euclid's algorithm on the Eisenstein integers `r₀` and `r₁`, for at most `steps` steps, with
cofactors `t₀` and `t₁`. A step's quotient is `r₀ / r₁` with each coordinate rounded to the
nearest integer, a half rounded up. Returns, of the remainders `r₁` it meets whose cofactor `t₁`
is not zero, the first pair `(r₁, t₁)` whose longest coordinate has the fewest bits, with that
number of bits; `best` is the pair so far. -/
def shortestRemainder : Nat → Int × Int → Int × Int → Int × Int → Int × Int →
    Option (Nat × (Int × Int) × (Int × Int)) → Option (Nat × (Int × Int) × (Int × Int))
  | 0, _, _, _, _, best => best
  | steps + 1, r₀, r₁, t₀, t₁, best =>
    if r₁ = (0, 0) then best else
    let size := max (max (bitLength r₁.1.natAbs) (bitLength r₁.2.natAbs))
      (max (bitLength t₁.1.natAbs) (bitLength t₁.2.natAbs))
    let best := if t₁ ≠ (0, 0) ∧ best.all (size < ·.1) then some (size, r₁, t₁) else best
    let norm := r₁.1 * r₁.1 - r₁.1 * r₁.2 + r₁.2 * r₁.2
    let scaled := eisensteinProduct r₀ (r₁.1 - r₁.2, -r₁.2)
    let quotient : Int × Int :=
      ((2 * scaled.1 + norm) / (2 * norm), (2 * scaled.2 + norm) / (2 * norm))
    let after := fun (x y : Int × Int) =>
      let product := eisensteinProduct quotient y
      (x.1 - product.1, x.2 - product.2)
    shortestRemainder steps r₁ (after r₀ r₁) t₁ (after t₀ t₁) best

/-- A split of the scalar `k` over the Eisenstein integer `π = a - b ω`, whose norm
`q = a ^ 2 + a b + b ^ 2` is the group's order: short `(w₁, w₂, w₃, w₄)` with
`w₁ + w₂ ω = k (w₃ + w₄ ω)` modulo `π`, and `w₃`, `w₄` not both zero. Since `ω` is `λ` modulo
`π`, that is `w₁ + λ w₂ = k (w₃ + λ w₄)` modulo `q`. It is the shortest remainder, with its
cofactor, of Euclid's algorithm on `π` and `k` reduced modulo `q`; `(0, 0, 1, 0)` when that is
zero. The steps are enough for the algorithm to end: a step takes at least a quarter off the
remainder's norm. -/
def shortSplit (a b k : Nat) : Int × Int × Int × Int :=
  let reduced := k % (a ^ 2 + a * b + b ^ 2)
  match shortestRemainder (5 * bitLength reduced) (a, -b) (reduced, 0) (0, 0) (1, 0) none with
  | some (_, r, t) => (r.1, r.2, t.1, t.2)
  | none => (0, 0, 1, 0)

/-- A sub-scalar `w = 2 E - (2 ^ 65 - 1) - e`, of at least `-2 ^ 65` and below `2 ^ 65`, as
the 66 bits `E + 2 ^ 65 e`: the 65-bit `E`, then the bit `e`. -/
def packedSubScalar (w : Int) : Nat :=
  let shifted := (w + 2 ^ 65).toNat % 2 ^ 66
  shifted / 2 + 2 ^ 65 * (1 - shifted % 2)

/-- Four sub-scalars as one number: the 66 bits of each (`packedSubScalar`), the first lowest. -/
def packedSubScalars (w : Int × Int × Int × Int) : Nat :=
  packedSubScalar w.1 + 2 ^ 66 * packedSubScalar w.2.1 + 2 ^ 132 * packedSubScalar w.2.2.1 +
    2 ^ 198 * packedSubScalar w.2.2.2

/-- `[k] (x, y)` on the Pallas curve, by doubling and adding from `k`'s top bit down; `(0, 0)`
is the point at infinity. -/
def multiplyPoint (x y k : Nat) : Pallas.Point :=
  let point := if x = 0 ∧ y = 0 then .identity else .affine (Pallas.field x) (Pallas.field y)
  (List.range (bitLength k)).foldr (fun i sum =>
    let doubled := sum.add sum
    if k.testBit i then doubled.add point else doubled) .identity

/-- A point's coordinates as numbers: `(0, 0)` for the point at infinity. -/
def pointCoordinates : Pallas.Point → Nat × Nat
  | .identity => (0, 0)
  | .affine x y => (x.val, y.val)

/-- What `op` computes from its arguments, as numbers; zero for the wrong number of them. -/
def HintOp.eval : HintOp → List Nat → Nat
  | .productRemainder p, [a, b] => a * b % p
  | .productQuotient p, [a, b] => a * b / p
  | .quotient p, [a, b] => a * powMod b (p - 2) p % p
  | .fold j, [x] => wrapModulo x (2 ^ (2 * j) - 1)
  | .cyclic j, [x] =>
    let fold := wrapModulo x (2 ^ (2 * j) - 1)
    wrapModulo (fold % 2 ^ j + fold / 2 ^ j) (2 ^ j - 1)
  | .negacyclic j, [x] => wrapModulo x (2 ^ (2 * j) - 1) % (2 ^ j + 1)
  | .sumProductsRemainder p, arguments => sumProducts arguments % p
  | .sumProductsQuotient p, arguments => sumProducts arguments / p
  | .scalarSplit a b, [k] => packedSubScalars (shortSplit a b k)
  | .multiplyPointX, [x, y, k] => (pointCoordinates (multiplyPoint x y k)).1
  | .multiplyPointY, [x, y, k] => (pointCoordinates (multiplyPoint x y k)).2
  | _, _ => 0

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
  /-- The bitwise AND of two expressions, XORed with a third. -/
  | andXor (x y z : Nat)
  /-- Bits `low` on of what `op` computes from its arguments. An argument is a number in limbs,
  least significant first: each an expression's position and its width, the next limb's bits
  following them. Like an input, the vector is free as far as the rows go: a hint computes what
  an honest prover supplies, which other rows check. -/
  | hint (op : HintOp) (arguments : List (List (Nat × Nat))) (low : Nat)
  deriving DecidableEq, Repr

/-- The constraints of one invocation, with its named inputs and outputs, and how witness
generation computes each committed vector. -/
structure Chip where
  committedWidths : List Nat
  expressions     : List Expression
  andConstraints  : List AndConstraint
  inputs          : List NamedVector
  outputs         : List NamedVector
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
  | .place x _ _       => x < j
  | .linear x _        => x < j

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
  | .andXor x y z   => x < j && y < j && z < j
  | .hint _ args _  => args.all fun limbs => limbs.all fun limb => limb.1 < j

/-- From position `j` on, the expressions that read committed vectors read them in order, the
next being `next`, whose source is the first of `sources`, and each comes after every position
its vector's witness source reads: witness generation, which computes a vector when it reaches
it, has what it needs. A vector with no source reads nothing. Taking the sources in step with the
expressions, rather than finding each by its vector, keeps this one pass over the chip. -/
def sourcesReadEarlierFrom : List WitnessSource → Nat → Nat → List Expression → Bool
  | _, _, _, [] => true
  | sources, j, next, e :: rest =>
    match e.op with
    | .committed id =>
      id == next && (sources.head?.getD .input).readsBelow j &&
        sourcesReadEarlierFrom sources.tail (j + 1) (next + 1) rest
    | _ => sourcesReadEarlierFrom sources (j + 1) next rest

/-- Widths, each below 128, as one number: width `j` is bits `7j` to `7j + 6`. The kernel
shifts and reduces numbers natively, so finding a position's width in this takes it one step,
and checking a chip's widths takes it steps near the chip's size. -/
def packWidths : List Nat → Nat
  | [] => 0
  | w :: ws => packWidths ws * 128 + w

/-- Width `j` of `widths`, packed by `packWidths`. -/
def packedWidth (widths j : Nat) : Nat := (widths >>> (7 * j)) % 128

/-- An operation of width `w` reads only bits below the widths of what it reads, given the
width `committedWidth` of each committed vector and `widthOf` each position: a committed vector
is at least `w` wide, and so is an operand, except that a broadcast reads one bit and a slice from
`low` reads `low + w`; a placed operand is at least as wide as the bits placed. -/
def Op.widthsFit (committedWidth widthOf : Nat → Nat) (w : Nat) : Op → Bool
  | .committed id      => w ≤ committedWidth id
  | .constant _        => true
  | .xor a b           => w ≤ widthOf a && w ≤ widthOf b
  | .rotateRight x _   => w ≤ widthOf x
  | .shiftLeft x _     => w ≤ widthOf x
  | .broadcast x       => w == 0 || 1 ≤ widthOf x
  | .slice x low       => w == 0 || low + w ≤ widthOf x
  | .place x _ width   => width ≤ widthOf x
  | .linear x masks    => masks.all (· < 2 ^ widthOf x)

/-- Every expression and AND constraint of `chip` reads only bits below the widths of what it
reads, so that its constraints mean the same whatever lies above a vector's width. Widths are
found in two packed tables, so each must be below 128; lowering takes none above 64. -/
def Chip.WidthsFit (chip : Chip) : Bool :=
  let widths := packWidths (chip.expressions.map (·.width))
  let committed := packWidths chip.committedWidths
  chip.committedWidths.all (· < 128) &&
    (chip.expressions.all fun e =>
      e.width < 128 && e.op.widthsFit (packedWidth committed) (packedWidth widths) e.width) &&
    chip.andConstraints.all fun c =>
      c.width ≤ packedWidth widths c.a && c.width ≤ packedWidth widths c.b &&
        c.width ≤ packedWidth widths c.c

/-- The chip's inputs are distinct committed vectors, each with source `input`: witness
generation stores what the call passes. -/
def Chip.InputsPlain (chip : Chip) : Bool :=
  (chip.inputs.map (·.id)).Nodup &&
    chip.inputs.all fun n => chip.witnessSources.getD n.id .input == .input

/-- What a chip's soundness rests on: every expression reads only earlier ones, so that a
position's value is its operation on the values before it, and its inputs, and its outputs, have
distinct names, so that a name finds one vector. -/
def Chip.Sound (chip : Chip) : Bool :=
  readsEarlierFrom 0 chip.expressions &&
    (chip.inputs.map (·.name)).Nodup && (chip.outputs.map (·.name)).Nodup

/-- The chip is well formed: every expression reads only earlier ones, and its inputs, and its
outputs, have distinct names, every committed vector's witness source reads only positions
before it, it reads only bits below the widths of what it reads, and its inputs are plain. -/
def Chip.WellFormed (chip : Chip) : Bool :=
  readsEarlierFrom 0 chip.expressions &&
    (chip.inputs.map (·.name)).Nodup && (chip.outputs.map (·.name)).Nodup &&
    sourcesReadEarlierFrom chip.witnessSources 0 0 chip.expressions && chip.WidthsFit &&
    chip.InputsPlain

/-- A well-formed chip is sound. -/
theorem Chip.WellFormed.sound {chip : Chip} (h : chip.WellFormed = true) : chip.Sound = true := by
  simp only [Chip.WellFormed, Bool.and_eq_true] at h
  simp only [Chip.Sound, Bool.and_eq_true]
  exact h.1.1.1

/-! ## Meaning -/

/-- The bits of a vector, bit `i` at `i`. Only bits below the vector's width are meaningful. -/
abbrev Bits := Nat → Bool

/-- The XOR of the bits of `f` below `n` at the set bits of `mask`. -/
def maskedParity (f : Nat → Bool) (mask : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => maskedParity f mask n ^^ (mask.testBit n && f n)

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
  | .place x low width => fun i => decide (low ≤ i ∧ i < low + width) && prior x (i - low)
  | .linear x masks    => fun i => maskedParity (prior x) (masks.getD i 0) 64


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
  | .andXor x y z => ∀ i < w, out i = ((val x i && val y i) ^^ val z i)
  | .hint _ _ _ => True

/-- The number whose limbs are `limbs`, least significant first, each the bits of an
expression below its width. -/
def limbsValue (val : Nat → Bits) : List (Nat × Nat) → Nat
  | [] => 0
  | (x, w) :: rest => (toWord w (val x)).toNat + 2 ^ w * limbsValue val rest

/-- What hint `op` computes from `arguments`, given the bits `val` of the expressions. -/
def hintValue (val : Nat → Bits) (op : HintOp) (arguments : List (List (Nat × Nat))) : Nat :=
  op.eval (arguments.map (limbsValue val))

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
  | .andXor x y z => fun i => (val x i && val y i) ^^ val z i
  | .hint op args low => fun i => (hintValue val op args).testBit (low + i)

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
