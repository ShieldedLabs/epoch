import Epoch.Arithmetization.TypedChip

/-!
# Circuit assembly

What lowering reads of a circuit, and how `assemble` (`Epoch/Arithmetization/Log.lean`) builds
it from a program's log. A circuit is calls to regions, each region one chip stamped into
invocations, and its values are GF(2)-linear expressions over the regions' committed vectors,
the public values and the private inputs. Each call input becomes one copy constraint, the input
vector XOR its expression, except the first input to take a private input whole: the private
input lives there, with no constraint. `finish` turns the calls, public outputs and assertions into
copy constraints, with every private input read where it lives, and finds what no circuit can mean:
a value placed outside its source or its width, or a private input no call takes. A circuit with an
error does not lower (`Circuit.lower`). Lowering also checks what assembly ensures, since a
`Circuit` is data.

The operations here are internal: a program writes a log (`Arithmetization.Log`), and assembly
replays it through them. A call takes its inputs in the chip's declaration order and returns its
outputs in that order.
-/

namespace Arithmetization

/-- A committed vector of one invocation of a region. -/
structure InvocationVector where
  /-- The region the invocation is in. -/
  region     : Nat
  /-- The invocation within that region. -/
  invocation : Nat
  /-- The committed vector within that invocation, by index. -/
  committed  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Where the bits of an expression come from. -/
inductive Origin where
  /-- A committed vector of an invocation. -/
  | invocation (vector : InvocationVector)
  /-- Public value `id`. -/
  | publicValue (id : Nat)
  /-- Private input `id`. -/
  | privateInput (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Bits `sourceLow` onward of `source`, `length` of them, placed at rows `destinationLow` onward
of a copy constraint or expression. -/
structure Placement (S : Type) where
  /-- Where the bits come from. -/
  source         : S
  /-- The first source bit placed. -/
  sourceLow      : Nat
  /-- The first row the bits are placed at. -/
  destinationLow : Nat
  /-- The number of bits placed. -/
  length         : Nat
  deriving DecidableEq, Repr

/-- All `width` bits of `source`, at rows 0 onward. -/
def Placement.whole {S : Type} (source : S) (width : Nat) : Placement S := ⟨source, 0, 0, width⟩

/-- A value of up to 64 bits over sources `S`: the XOR of its placements and its constant. A
circuit program's values are over its variables (`Term`), the circuit builder's over origins
(`LinearExpression`). -/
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

/-- A value of the circuit builder: over origins. -/
abbrev LinearExpression := Linear Origin

/-- The private input this expression is, if it is exactly one, whole. -/
def LinearExpression.asWholePrivate (e : LinearExpression) : Option Nat :=
  match e.terms with
  | [⟨.privateInput id, 0, 0, length⟩] =>
    if length = e.width ∧ e.constant = 0 then some id else none
  | _ => none

/-! ## Normal form

Terms sort by their origin, an invocation vector before a public value before a private input,
then by their fields in declaration order. -/

/-- The sort key of an origin. -/
def Origin.key : Origin → List Int
  | .invocation v => [0, v.region, v.invocation, v.committed]
  | .publicValue id => [1, id]
  | .privateInput id => [2, id]

/-- Lexicographic `≤` on keys. -/
def keyLe : List Int → List Int → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x < y || (x == y && keyLe xs ys)

/-- One placed bit: its origin, its offset (source bit minus row) and its row. -/
abbrev PlacedBit := Origin × Int × Nat

/-- The sort key of a placed bit: its origin's key, then its offset, then its row. -/
def PlacedBit.key (b : PlacedBit) : List Int := b.1.key ++ [b.2.1, (b.2.2 : Int)]

/-- The sort key of a placement: its origin's key, then its fields in declaration order. -/
def Placement.key (p : Placement Origin) : List Int :=
  p.source.key ++ [(p.sourceLow : Int), p.destinationLow, p.length]

/-- The bits a placement places. -/
def Placement.bits (p : Placement Origin) : List PlacedBit :=
  (List.range p.length).map fun t =>
    (p.source, (p.sourceLow : Int) - p.destinationLow, p.destinationLow + t)

/-- Pushes `bit` onto the stack `kept`, or pops the top if it is the same bit. -/
def cancelStep (kept : List PlacedBit) (bit : PlacedBit) : List PlacedBit :=
  match kept with
  | last :: rest => if last = bit then rest else bit :: kept
  | [] => [bit]

/-- Of a sorted list, the bits placed an odd number of times, last first. -/
def cancelPairs (bits : List PlacedBit) : List PlacedBit := bits.foldl cancelStep []

/-- Adds `bit` to the placements, last first: to the last one if it continues it, on the next row
and source bit of the same origin, and as a new one-bit placement otherwise. -/
def mergeStep (placements : List (Placement Origin)) (bit : PlacedBit) :
    List (Placement Origin) :=
  let sourceLow := ((bit.2.2 : Int) + bit.2.1).toNat
  match placements with
  | last :: rest =>
    if last.source = bit.1 ∧ last.destinationLow + last.length = bit.2.2 ∧
        last.sourceLow + last.length = sourceLow then
      { last with length := last.length + 1 } :: rest
    else ⟨bit.1, sourceLow, bit.2.2, 1⟩ :: placements
  | [] => [⟨bit.1, sourceLow, bit.2.2, 1⟩]

/-- Runs of bits of one origin and offset on consecutive rows, as placements, last first. -/
def mergeRuns (bits : List PlacedBit) : List (Placement Origin) := bits.foldl mergeStep []

/-- XORs away bits placed twice on one row, merges runs of the same source and offset, and
sorts. -/
def normalize (terms : List (Placement Origin)) : List (Placement Origin) :=
  let bits := (terms.flatMap Placement.bits).mergeSort fun a b => keyLe a.key b.key
  let kept := (cancelPairs bits).reverse
  (mergeRuns kept).reverse.mergeSort fun a b => keyLe a.key b.key

/-! ## Regions and the builder -/

/-- Where one input of one invocation gets its value. -/
inductive InputSource where
  /-- The private input that lives in this input, with no copy constraint. -/
  | privateInput (id : Nat)
  /-- An expression, which a copy constraint equates the input with. -/
  | expression (e : LinearExpression)
  deriving Inhabited

/-- One chip with the sources of its invocations' inputs: input `i` of invocation `s` at
`s * inputs + i`. -/
structure Region where
  /-- The region's name; it only labels the region. -/
  name         : String
  /-- The chip each invocation in the region is an instance of. -/
  chip         : Chip
  /-- The number of invocations in the region. -/
  invocations  : Nat
  /-- Where each input of each invocation gets its value. -/
  inputSources : Array InputSource
  deriving Inhabited

/-- The circuit built so far. -/
structure CircuitBuilder where
  /-- The regions, one per chip the program calls. -/
  regions         : Array Region := #[]
  /-- The width of each public value, in order. -/
  publicWidths    : Array Nat := #[]
  /-- Each public value's index, with the value it is. -/
  publicOutputs   : Array (Nat × LinearExpression) := #[]
  /-- Each private input's width, and the call input it lives in once a call takes it whole. -/
  privateInputs   : Array (Nat × Option InvocationVector) := #[]
  /-- The calls, in the order the program made them, as region and invocation. -/
  invocationOrder : Array (Nat × Nat) := #[]
  /-- What the program asked that the circuit cannot mean. -/
  errors          : Array String := #[]
  /-- The values asserted to be zero. -/
  assertions      : Array LinearExpression := #[]

/-- Assembling a circuit: the circuit builder's state. -/
abbrev AssemblyM := StateM CircuitBuilder

/-- A private input of `width` bits. Returns it, whole. -/
def Internal.privateInput (width : Nat) : AssemblyM LinearExpression :=
  modifyGet fun s =>
    (.whole width (.privateInput s.privateInputs.size),
     { s with privateInputs := s.privateInputs.push (width, none) })

/-- Where one input of a call gets its value: the private input it is, if it is one whole that
lives nowhere yet, which then lives in `target`; else the expression. -/
def CircuitBuilder.bindInput (s : CircuitBuilder) (target : InvocationVector)
    (value : LinearExpression) :
    InputSource × CircuitBuilder :=
  match value.asWholePrivate with
  | some id =>
    match s.privateInputs[id]? with
    | some (width, none) =>
      if width = value.width then
        (.privateInput id, { s with privateInputs := s.privateInputs.set! id (width, some target) })
      else (.expression value, s)
    | _ => (.expression value, s)
  | none => (.expression value, s)

/-- Records `message` as an error: the circuit will not lower. -/
def reject (message : String) : AssemblyM Unit :=
  modify fun s => { s with errors := s.errors.push message }

/-- Binds one input of a call: see `CircuitBuilder.bindInput`. -/
def bindInput (target : InvocationVector) (value : LinearExpression) : AssemblyM InputSource :=
  modifyGet fun s => s.bindInput target value

/-- Binds the inputs of invocation `invocation` of region `region`, of chip `chip`, to
`inputs`, in the chip's declaration order; an error, binding none, unless their widths are the
chip's inputs' widths, one for one. -/
def bindInputs (region invocation : Nat) (chip : Chip) (inputs : List LinearExpression) :
    AssemblyM (List InputSource) :=
  if inputs.map (·.width) = chip.inputs.map (chip.committedWidth ·.id) then
    (chip.inputs.zip inputs).mapM fun p => bindInput ⟨region, invocation, p.1.id⟩ p.2
  else do
    reject s!"a call to region {region} passes inputs of widths {inputs.map (·.width)}, not its \
      chip's {chip.inputs.map (chip.committedWidth ·.id)}"
    pure []

namespace Internal

/-- The next invocation of region `region`, which exists, with `inputs` in its chip's
declaration order. Returns its outputs, in declaration order. Inputs whose number or widths are
not the chip's are an error. -/
def callRegion (region : Nat) (inputs : List LinearExpression) :
    AssemblyM (List LinearExpression) := do
  let r := (← get).regions[region]!
  let invocation := r.invocations
  let target := fun committed => InvocationVector.mk region invocation committed
  let sources ← bindInputs region invocation r.chip inputs
  modify fun s => { s with
    regions := s.regions.modify region fun r =>
      { r with inputSources := r.inputSources ++ sources.toArray, invocations := invocation + 1 }
    invocationOrder := s.invocationOrder.push (region, invocation) }
  return r.chip.outputs.map fun named =>
    Linear.whole (r.chip.committedWidth named.id) (.invocation (target named.id))

end Internal

/-- The region of `T` in `s`, if it has one: the first with `T`'s chip. `T`'s name only labels
the region, so two typed chips of one chip share it. -/
def CircuitBuilder.regionOf? (s : CircuitBuilder) (T : TypedChip) : Option Nat :=
  s.regions.findIdx? fun r => r.chip == T.chip

/-- The region of `T`: the one the circuit has, or a new one. -/
def regionOf (T : TypedChip) : AssemblyM Nat := modifyGet fun s =>
  match s.regionOf? T with
  | some region => (region, s)
  | none => (s.regions.size, { s with regions := s.regions.push ⟨T.name, T.chip, 0, #[]⟩ })

/-- Asserts that `x` is zero. -/
def Internal.assertValueZero (x : LinearExpression) : AssemblyM Unit := modify fun s =>
  { s with assertions := s.assertions.push x }

/-- Makes `x` the next public value. -/
def Internal.publish (x : LinearExpression) : AssemblyM Unit := modify fun s =>
  { s with publicWidths := s.publicWidths.push x.width
           publicOutputs := s.publicOutputs.push (s.publicWidths.size, x) }

/-! ## Finishing -/

/-- A copy constraint: the XOR of the committed placements is the constant XOR the public
placements, on each of its rows. -/
structure CopyConstraint where
  /-- The placements of invocation vectors. -/
  committed : List (Placement InvocationVector)
  /-- The placements of public values. -/
  publics   : List (Placement Nat)
  /-- The constant the placements XOR to. -/
  constant  : Nat
  deriving DecidableEq, Repr

/-- A finished circuit: its regions, the widths of its public values, and its copy
constraints. -/
structure Circuit where
  /-- The regions, one per chip the program calls. -/
  regions         : Array Region
  /-- The width of each public value, in order. -/
  publicWidths    : Array Nat
  /-- The copy constraints of each call in call order, then of the public outputs, then of the
  assertions. -/
  copyConstraints : List CopyConstraint
  /-- Whether every private input lives in a call input; lowering fails if one does not. -/
  privatesHomed   : Bool
  /-- What is wrong with the circuit: what its program asked that it cannot mean, and what
  `finish` finds does not fit. Lowering fails unless there is nothing, and also if a private
  input lives in no call input or a chip's rows do not fit (`Circuit.lower`). -/
  errors          : List String

/-- The invocation vector private input `id` lives in, once a call has taken it whole. -/
def CircuitBuilder.home? (s : CircuitBuilder) (id : Nat) : Option InvocationVector :=
  s.privateInputs[id]?.bind (·.2)

/-- `origin`, or the invocation vector it lives in if it is a private input. -/
def CircuitBuilder.resolveOrigin (s : CircuitBuilder) : Origin → Origin
  | .privateInput id =>
    match s.home? id with
    | some home => .invocation home
    | none => .privateInput id
  | origin => origin

/-- `e` with every private input replaced by the invocation vector it lives in. -/
def CircuitBuilder.resolve (s : CircuitBuilder) (e : LinearExpression) : LinearExpression :=
  { e with terms := normalize (e.terms.map fun p => { p with source := s.resolveOrigin p.source }) }

/-- An assignment of bits to a circuit: each invocation vector's, and each public value's. -/
structure Assignment where
  /-- The bits of each invocation vector. -/
  vec     : InvocationVector → Bits
  /-- The bits of each public value. -/
  pubBits : Nat → Bits

/-- The bits of an origin in the circuit `s` builds, under assignment `e`: a private input's
are those of the invocation vector it lives in, or zero if it lives in none. -/
def CircuitBuilder.val (s : CircuitBuilder) (e : Assignment) : Origin → Bits
  | .invocation v => e.vec v
  | .publicValue id => e.pubBits id
  | .privateInput id =>
    match s.home? id with
    | some home => e.vec home
    | none => fun _ => false

/-! ## Values

What a value holds, given the bits of each origin. -/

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

/-- The value of `x` in the circuit `F` finishes as, under assignment `e`. -/
abbrev CircuitBuilder.eval (F : CircuitBuilder) (e : Assignment) (x : LinearExpression) :
    Bits :=
  x.eval (F.val e)

/-- A copy constraint from normalized terms, split into committed and public placements. -/
def copyConstraint (terms : List (Placement Origin)) (constant : Nat) : CopyConstraint where
  committed := terms.filterMap fun p => match p.source with
    | .invocation v => some { p with source := v }
    | _ => none
  publics := terms.filterMap fun p => match p.source with
    | .publicValue id => some { p with source := id }
    | _ => none
  constant := constant

/-- The copy constraint equating `target`, `width` bits wide, with `e`. -/
def CircuitBuilder.equate (s : CircuitBuilder) (e : LinearExpression) (target : Origin)
    (width : Nat) : CopyConstraint :=
  let e := s.resolve e
  copyConstraint (normalize (e.terms ++ [Placement.whole target width])) e.constant

/-- `c` constrains nothing: it has no placements and constant zero, as when a public input is
made public as itself. -/
def CopyConstraint.IsEmpty (c : CopyConstraint) : Bool :=
  c.committed.isEmpty && c.publics.isEmpty && c.constant == 0

/-- The copy constraints of public output `id`, equal to `e`: none if that constrains nothing. -/
def CircuitBuilder.publicOutputConstraints (s : CircuitBuilder) (id : Nat) (e : LinearExpression) :
    List CopyConstraint :=
  let c := s.equate e (.publicValue id) e.width
  if c.IsEmpty then [] else [c]

/-- The copy constraint asserting `e` is zero. -/
def CircuitBuilder.assertion (s : CircuitBuilder) (e : LinearExpression) : CopyConstraint :=
  let e := s.resolve e
  copyConstraint e.terms e.constant

/-- The copy constraints of invocation `invocation` of region `region`: one per input fed by
an expression, in declaration order. -/
def CircuitBuilder.callConstraints (s : CircuitBuilder) (region invocation : Nat) :
    List CopyConstraint :=
  let r := s.regions[region]!
  r.chip.inputs.zipIdx.filterMap fun (named, i) =>
    match r.inputSources[invocation * r.chip.inputs.length + i]? with
    | some (.expression e) =>
      some (s.equate e (.invocation ⟨region, invocation, named.id⟩)
        (r.chip.committedWidth named.id))
    | _ => none

/-! ## What must fit -/

/-- The width of `origin` in `s`, if it exists: an invocation vector of an invocation made by
the end of the program (a circuit is a relation, so a value may read an invocation made after
it, or the invocation it feeds), a public value or a private input. -/
def CircuitBuilder.originWidth? (s : CircuitBuilder) : Origin → Option Nat
  | .invocation v => s.regions[v.region]?.bind fun r =>
    if v.invocation < r.invocations then r.chip.committedWidths[v.committed]? else none
  | .publicValue id => s.publicWidths[id]?
  | .privateInput id => (s.privateInputs[id]?).map (·.1)

/-- `e` fits: at most 64 bits, its constant below `2 ^ width`, and each placement inside its
source, which exists, and inside `e`'s width. -/
def CircuitBuilder.Fits (s : CircuitBuilder) (e : LinearExpression) : Bool :=
  e.width ≤ 64 && e.constant < 2 ^ e.width && e.terms.all fun p =>
    p.destinationLow + p.length ≤ e.width &&
      match s.originWidth? p.source with
      | some w => p.sourceLow + p.length ≤ w
      | none => false

/-- What does not fit in the circuit `s` builds: a chip vector or expression wider than 64 bits,
which a copy constraint cannot hold; and an input or public output expression that does not fit
(`Fits`), which also keeps every public value, the width of the expression it outputs, to 64
bits; and an assertion that does not fit, whose copy constraint would check only its low 64
bits. A call binds all its inputs or, as an error, none (`bindInputs`), so every invocation has a
source for each input. -/
def CircuitBuilder.misfits (s : CircuitBuilder) : List String :=
  (s.regions.toList.zipIdx.flatMap fun (r, i) =>
    (if r.chip.committedWidths.all (· ≤ 64) && r.chip.expressions.all (·.width ≤ 64) then []
      else [s!"region {i}'s chip has a vector wider than 64 bits"]) ++
    (r.inputSources.toList.zipIdx.filterMap fun (source, k) => match source with
      | .expression e => if s.Fits e then none else some s!"input {k} of region {i} does not fit"
      | .privateInput _ => none)) ++
  (s.publicOutputs.toList.filterMap fun (id, e) =>
    if s.Fits e then none else some s!"public output {id} does not fit") ++
  s.assertions.toList.zipIdx.filterMap fun (e, k) =>
    if s.Fits e then none else some s!"assertion {k} does not fit"

/-- The circuit: each call's copy constraints in call order, then each public output's that
constrains something, then each assertion's. -/
def CircuitBuilder.finish (s : CircuitBuilder) : Circuit where
  regions := s.regions
  publicWidths := s.publicWidths
  privatesHomed := s.privateInputs.all (·.2.isSome)
  errors := s.errors.toList ++ s.misfits
  copyConstraints :=
    s.invocationOrder.toList.flatMap (fun (region, invocation) =>
      s.callConstraints region invocation) ++
    s.publicOutputs.toList.flatMap (fun (id, e) => s.publicOutputConstraints id e) ++
    s.assertions.toList.map s.assertion

/-- Each committed placement of `S`'s copy constraints reads bits inside its vector's width: what
a witness holds there is the vector's, not a neighbour's. The builder's fit checks
(`Circuit.errors`) should give this, but that is not proved, so assembly checks it. -/
def Circuit.PlacementsFit (S : Circuit) : Bool :=
  S.copyConstraints.all fun c => c.committed.all fun p =>
    p.sourceLow + p.length ≤
      ((S.regions[p.source.region]?).map (·.chip.committedWidths.getD p.source.committed 0)).getD
        0

end Arithmetization
