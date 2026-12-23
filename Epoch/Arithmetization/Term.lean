/-!
# Values

A circuit program's values are GF(2)-affine terms over variables: each bit of a value is the XOR
of bits of committed vectors, and a constant bit. A value is data, not a
position in a program, so what it means depends only on the bits of the variables it reads: an
environment, which gives each variable its bits, gives each value its bits. Building a value
writes nothing: XOR, rotation, shift, slice and placement are functions on terms.

Variables are relative to a frame. A program writes into one frame, frame 0, and each chip it
calls gets later frames; `Var.shift` moves a variable of a called chip to where the caller sees
it.
-/

namespace Arithmetization

/-- The bits of a vector, bit `i` at `i`. Only bits below the vector's width are meaningful.
Bit 0 is the least significant bit when a vector is read as an integer. -/
abbrev Bits := Nat → Bool

/-- The first `w` bits of `f` as a `w`-bit vector. -/
def toWord (w : Nat) (f : Bits) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin w => f i)).cast (by simp)

/-- A variable, relative to the frame of the program that reads it: committed vector `id` of
frame `frame`. -/
structure Var where
  /-- Committed vector `id` of frame `frame`. -/
  vec ::
  /-- The frame: 0 is the program's own, and each chip it calls has later ones. -/
  frame : Nat
  /-- The vector's number among the frame's committed vectors. -/
  id    : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The variable a caller sees for variable `v` of a chip it called at frame `k`. -/
def Var.shift (k : Nat) (v : Var) : Var := .vec (k + v.frame) v.id

/-- An environment: the bits of each variable. -/
abbrev Env := Var → Bits

/-- The environment a chip called at frame `k` sees, in a caller's environment `env`. -/
def Env.shift (env : Env) (k : Nat) : Env := fun v => env (v.shift k)

/-- `env` on the program's own frame, and zero elsewhere: what a chip's own rows can read. -/
def Env.own (env : Env) : Env
  | .vec 0 id => env (.vec 0 id)
  | _ => fun _ => false

/-- Bits `sourceLow` onward of `source`, `length` of them, placed at bits `destinationLow` onward
of a value. -/
structure Placement (S : Type) where
  /-- Where the bits come from. -/
  source         : S
  /-- The first source bit placed. -/
  sourceLow      : Nat
  /-- The first bit of the value the bits are placed at. -/
  destinationLow : Nat
  /-- The number of bits placed. -/
  length         : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All `width` bits of `source`, at bits 0 onward. -/
def Placement.whole {S : Type} (source : S) (width : Nat) : Placement S := ⟨source, 0, 0, width⟩

/-- A value over sources `S`: the XOR of its placements and its constant, `width` bits wide. -/
structure Linear (S : Type) where
  /-- The number of bits in the value. -/
  width    : Nat
  /-- The placements XORed into the value. -/
  terms    : List (Placement S)
  /-- The constant XORed into the value. -/
  constant : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All `width` bits of `source`. -/
def Linear.whole {S : Type} (width : Nat) (source : S) : Linear S :=
  ⟨width, [Placement.whole source width], 0⟩

/-- `e`, with each source read through `f`. -/
def Linear.map {S T : Type} (f : S → T) (e : Linear S) : Linear T :=
  ⟨e.width, e.terms.map fun p => { p with source := f p.source }, e.constant⟩

/-- The XOR of a list of bits. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorList bs

/-- Bit `row` of placement `p`, with `val` the bits of its sources. -/
def Placement.bitAt {S : Type} (val : S → Bits) (p : Placement S) (row : Nat) : Bool :=
  decide (p.destinationLow ≤ row ∧ row < p.destinationLow + p.length) &&
    val p.source (p.sourceLow + (row - p.destinationLow))

/-- Bit `row` of the XOR of `terms`. -/
def termsAt {S : Type} (val : S → Bits) (terms : List (Placement S)) (row : Nat) : Bool :=
  xorList (terms.map fun p => p.bitAt val row)

/-- The bits of a value, with `val` the bits of its sources. -/
def Linear.eval {S : Type} (val : S → Bits) (e : Linear S) : Bits :=
  fun row => termsAt val e.terms row ^^ e.constant.testBit row

/-- A value over variables. -/
abbrev Term := Linear Var

/-- `t` as a caller sees it, for a chip called at frame `k`. -/
def Term.shift (k : Nat) (t : Term) : Term := t.map (Var.shift k)

/-- `t` reads only the program's own frame. -/
def Term.IsOwn (t : Term) : Bool :=
  t.terms.all fun p => match p.source with
    | .vec 0 _ => true
    | _ => false

/-- A value of `w` bits. -/
structure Value (w : Nat) where
  /-- The value as a term over variables. -/
  term     : Term
  /-- The term is `w` bits wide. -/
  width_eq : term.width = w

/-- The `w`-bit word a value holds in `env`. -/
abbrev wordOf {w : Nat} (env : Env) (v : Value w) : BitVec w := toWord w (v.term.eval env)

/-- The words of a vector of values. -/
abbrev wordsOf {w n : Nat} (env : Env) (v : Vector (Value w) n) : Vector (BitVec w) n :=
  Vector.ofFn fun k => wordOf env v[k]

namespace Value

/-- The constant `value`, reduced to `w` bits. -/
def constant (w value : Nat) : Value w := ⟨⟨w, [], value % 2 ^ w⟩, rfl⟩

instance (w : Nat) : Inhabited (Value w) := ⟨constant w 0⟩

/-- All `w` bits of variable `v`. -/
def whole (w : Nat) (v : Var) : Value w := ⟨.whole w v, rfl⟩

end Value

/-- Placement `p` restricted to bits `low` to `low + width - 1`, moved down to start at bit 0,
or none if it places nothing there. -/
def Placement.slice {S : Type} (p : Placement S) (low width : Nat) : Option (Placement S) :=
  let start := max p.destinationLow low
  let stop := min (p.destinationLow + p.length) (low + width)
  if start < stop then
    some ⟨p.source, p.sourceLow + (start - p.destinationLow), start - low, stop - start⟩
  else none

namespace Value

/-- Bits `low` to `low + width - 1` of `v`. -/
def slice {w : Nat} (v : Value w) (low width : Nat) : Value width :=
  ⟨⟨width, v.term.terms.filterMap (·.slice low width), (v.term.constant / 2 ^ low) % 2 ^ width⟩,
    rfl⟩

/-- `v` at bits `offset` onward of a value of `w'` bits, which is zero below them. It must fit:
`offset + w ≤ w'`. -/
def raise {w : Nat} (v : Value w) (offset w' : Nat) : Value w' :=
  ⟨⟨w', v.term.terms.map fun p => { p with destinationLow := p.destinationLow + offset },
    v.term.constant * 2 ^ offset⟩, rfl⟩

/-- Bits `low` to `low + width - 1` of `v`, at bits `offset` onward of a value of `w'` bits,
which is zero elsewhere. They must fit: `offset + width ≤ w'`. -/
def place {w : Nat} (v : Value w) (low width offset w' : Nat) : Value w' :=
  (v.slice low width).raise offset w'

/-- The bitwise XOR of two values. -/
def xor {w : Nat} (a b : Value w) : Value w :=
  ⟨⟨w, a.term.terms ++ b.term.terms, a.term.constant ^^^ b.term.constant⟩, rfl⟩

/-- `v` rotated right by `n` bits, `n` at most the width: bit `i` is bit `(i + n) % w` of `v`. -/
def rotateRight {w : Nat} (v : Value w) (n : Nat) : Value w :=
  (v.place n (w - n) 0 w).xor (v.place 0 n (w - n) w)

/-- `v` shifted left by `n` bits, with zeros shifted in. -/
def shiftLeft {w : Nat} (v : Value w) (n : Nat) : Value w := v.place 0 (w - n) n w

/-- Bit 0 of `bit` at each of `w` bits. -/
def broadcast (bit : Value 1) (w : Nat) : Value w :=
  ⟨⟨w, bit.term.terms.flatMap (fun p =>
      if p.destinationLow = 0 ∧ 0 < p.length then
        (List.range w).map fun row => ⟨p.source, p.sourceLow, row, 1⟩
      else []),
    if bit.term.constant.testBit 0 then 2 ^ w - 1 else 0⟩, rfl⟩

/-- `v` as a caller sees it, for a chip called at frame `k`. -/
def shift {w : Nat} (k : Nat) (v : Value w) : Value w := ⟨v.term.shift k, v.width_eq⟩

end Value

end Arithmetization
