import Epoch.Arithmetization.IR

/-!
# Circuit builder

A circuit is calls to regions, each region one chip stamped into invocations, and values are
GF(2)-linear expressions over the regions' committed vectors, the public values and the private
inputs. Each call input becomes one copy constraint, the input vector XOR its expression, except
the first input to take a private input whole: the private input lives there, with no
constraint. `finish` turns the calls and public outputs into copy constraints, with every
private input read where it lives.

A program calls a chip only through a `TypedChip`: the chip, its interface, and the kernel's
check that the interface is the chip's and that every vector is at most 64 bits. The call finds
the chip's region, or adds it, so a call's region exists and its inputs are its chip's, in number
and width, by construction. What a program can still ask for that no circuit means, a value placed
outside its source or its width, or a private input no call takes, `finish` finds; a circuit with
an error does not lower (`Circuit.lower`). Lowering also checks what the builder ensures, since a
`Circuit` is data. This holds for programs built with the builder's operations; a program that
writes the builder's state directly, or calls `callRegion`, is outside it. The specifications
require what the types ensure; the fits only lowering checks, so a proved circuit is also shown to
lower, as its soundness theorem assumes.

A call takes its inputs in the chip's declaration order and returns its outputs in that order.
-/

namespace Arithmetization

/-- A committed vector of one invocation of a region. -/
structure InvocationVector where
  region     : Nat
  invocation : Nat
  committed  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Where the bits of an expression come from. -/
inductive Origin where
  | invocation (vector : InvocationVector)
  | publicValue (id : Nat)
  | privateInput (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Bits `sourceLow` onward of `source`, `length` of them, placed at rows `destinationLow` onward
of a copy constraint or expression. -/
structure Placement (S : Type) where
  source         : S
  sourceLow      : Nat
  destinationLow : Nat
  length         : Nat
  deriving DecidableEq, Repr

/-- All `width` bits of `source`, at rows 0 onward. -/
def Placement.whole {S : Type} (source : S) (width : Nat) : Placement S := ⟨source, 0, 0, width⟩

/-- A value of up to 64 bits: the XOR of its placements and its constant. -/
structure LinearExpression where
  width    : Nat
  terms    : List (Placement Origin)
  constant : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All `width` bits of `origin`. -/
def LinearExpression.whole (width : Nat) (origin : Origin) : LinearExpression :=
  ⟨width, [Placement.whole origin width], 0⟩

/-- A value of the circuit, of `w` bits: a linear expression, with its width as the value's
type, so programs and their proofs need no width facts. -/
structure Value (w : Nat) where
  expr     : LinearExpression
  width_eq : expr.width = w

/-- The constant `value`, reduced to `w` bits. -/
def Value.constant (w value : Nat) : Value w := ⟨⟨w, [], value % 2 ^ w⟩, rfl⟩

/-- All `w` bits of `origin`. -/
def Value.whole (w : Nat) (origin : Origin) : Value w := ⟨.whole w origin, rfl⟩

instance (w : Nat) : Inhabited (Value w) := ⟨Value.constant w 0⟩

-- The equations of `Value.constant` and `Value.whole`, generated here so that every module that
-- unfolds them shares one copy.
theorem Value.constant_expr (w value : Nat) :
    (Value.constant w value).expr = ⟨w, [], value % 2 ^ w⟩ := by
  simp only [Value.constant]

theorem Value.whole_expr (w : Nat) (origin : Origin) :
    (Value.whole w origin).expr = .whole w origin := by
  simp only [Value.whole]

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

def PlacedBit.key (b : PlacedBit) : List Int := b.1.key ++ [b.2.1, (b.2.2 : Int)]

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
  name         : String
  chip         : Chip
  invocations  : Nat
  inputSources : Array InputSource
  deriving Inhabited

/-- The width of committed vector `id` of `chip`. -/
def Chip.committedWidth (chip : Chip) (id : Nat) : Nat := chip.committedWidths.getD id 0

/-- How far a circuit has been built: its calls, its public outputs and each region's
invocations. -/
structure Extent where
  calls             : Nat
  publicOutputs     : Nat
  regionInvocations : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- One run of a composite chip: its name, and the circuit's extent before and after it. -/
structure Scope where
  name   : String
  before : Extent
  after  : Extent
  deriving DecidableEq, Repr, Inhabited

/-- The circuit built so far. -/
structure CircuitBuilder where
  regions         : Array Region := #[]
  publicWidths    : Array Nat := #[]
  publicOutputs   : Array (Nat × LinearExpression) := #[]
  /-- Each private input's width, and the call input it lives in once a call takes it whole. -/
  privateInputs   : Array (Nat × Option InvocationVector) := #[]
  invocationOrder : Array (Nat × Nat) := #[]
  /-- What the program asked that the circuit cannot mean. -/
  errors          : Array String := #[]
  /-- Each composite chip's run, as it returned: nothing the circuit means reads them. -/
  scopes          : Array Scope := #[]

abbrev CircuitM := StateM CircuitBuilder

/-- A private input of `width` bits. -/
def privateInput (width : Nat) : CircuitM (Value width) :=
  modifyGet fun s =>
    (Value.whole width (.privateInput s.privateInputs.size),
     { s with privateInputs := s.privateInputs.push (width, none) })

/-- `n` private inputs of `width` bits. -/
def privateInputs (n width : Nat) : CircuitM (Vector (Value width) n) :=
  Vector.ofFnM fun _ => privateInput width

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
def reject (message : String) : CircuitM Unit :=
  modify fun s => { s with errors := s.errors.push message }

/-- Binds one input of a call: see `CircuitBuilder.bindInput`. -/
def bindInput (target : InvocationVector) (value : LinearExpression) : CircuitM InputSource :=
  modifyGet fun s => s.bindInput target value

/-- Binds the inputs of invocation `invocation` of region `region`, of chip `chip`, to
`inputs`, in the chip's declaration order; an error, binding none, unless their widths are the
chip's inputs' widths, one for one. -/
def bindInputs (region invocation : Nat) (chip : Chip) (inputs : List LinearExpression) :
    CircuitM (List InputSource) :=
  if inputs.map (·.width) = chip.inputs.map (chip.committedWidth ·.id) then
    (chip.inputs.zip inputs).mapM fun p => bindInput ⟨region, invocation, p.1.id⟩ p.2
  else do
    reject s!"a call to region {region} passes inputs of widths {inputs.map (·.width)}, not its \
      chip's {chip.inputs.map (chip.committedWidth ·.id)}"
    pure []

namespace Internal

/-- The next invocation of region `region`, which exists, with `inputs` in its chip's
declaration order. Returns its outputs, in declaration order. Internal: a program calls a chip
through `callTyped`, which finds its region and passes inputs of its interface's widths. Inputs
whose number or widths are not the chip's are an error. -/
def callRegion (region : Nat) (inputs : List LinearExpression) :
    CircuitM (List LinearExpression) := do
  let r := (← get).regions[region]!
  let invocation := r.invocations
  let target := fun committed => InvocationVector.mk region invocation committed
  let sources ← bindInputs region invocation r.chip inputs
  modify fun s => { s with
    regions := s.regions.modify region fun r =>
      { r with inputSources := r.inputSources ++ sources.toArray, invocations := invocation + 1 }
    invocationOrder := s.invocationOrder.push (region, invocation) }
  return r.chip.outputs.map fun named =>
    LinearExpression.whole (r.chip.committedWidth named.id) (.invocation (target named.id))

end Internal

/-! ## Typed calls

A chip's interface lists its inputs and outputs in segments of one width; a call passes values
of those widths, and gets values back. -/

/-- A run of a chip's inputs or outputs of one width: their committed vectors, in order. -/
structure Segment where
  width : Nat
  count : Nat
  ids   : Vector Nat count
  deriving DecidableEq

/-- A chip's interface: its inputs and its outputs, in declaration order, in segments. -/
structure Interface where
  inputs  : List Segment
  outputs : List Segment
  deriving DecidableEq

/-- Values for segments: for each, one value of its width per committed vector. -/
def Values : List Segment → Type
  | [] => Unit
  | g :: gs => Vector (Value g.width) g.count × Values gs

/-- The values' expressions, in order. -/
def Values.exprs : {segments : List Segment} → Values segments → List LinearExpression
  | [], () => []
  | _ :: _, (xs, rest) => xs.toList.map (·.expr) ++ rest.exprs

/-- The vectors of segments in invocation `inv` of region `region`, as values. -/
def Values.of : (segments : List Segment) → (region inv : Nat) → Values segments
  | [], _, _ => ()
  | g :: gs, region, inv =>
    (Vector.ofFn fun k => Value.whole g.width (.invocation ⟨region, inv, g.ids[k]⟩),
      Values.of gs region inv)

/-- The pairs of committed vector and width that segments list, in order. -/
def Segment.flatten (segments : List Segment) : List (Nat × Nat) :=
  segments.flatMap fun g => g.ids.toList.map (·, g.width)

/-- `I` is `chip`'s interface: its inputs and outputs, with their widths, in order. A
`TypedChip` checks this once, in the kernel. -/
def Interface.Of (I : Interface) (chip : Chip) : Prop :=
  chip.inputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.inputs ∧
  chip.outputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.outputs

instance (I : Interface) (chip : Chip) : Decidable (I.Of chip) := by
  unfold Interface.Of; infer_instance

/-- A chip a program can call: the chip, its name, and its interface, with the kernel's check
that the interface is the chip's, that the chip is well formed, and that every vector of it is at
most 64 bits, which a copy constraint can hold. -/
structure TypedChip where
  name      : String
  chip      : Chip
  interface : Interface
  checks    : interface.Of chip ∧ chip.WellFormed = true ∧
    chip.committedWidths.all (· ≤ 64) ∧ chip.expressions.all (·.width ≤ 64)

/-- The region of `T` in `s`, if it has one: the first with `T`'s chip. `T`'s name only labels
the region, so two typed chips of one chip share it. -/
def CircuitBuilder.regionOf? (s : CircuitBuilder) (T : TypedChip) : Option Nat :=
  s.regions.findIdx? fun r => r.chip == T.chip

/-- The region of `T`: the one the circuit has, or a new one. -/
def regionOf (T : TypedChip) : CircuitM Nat := modifyGet fun s =>
  match s.regionOf? T with
  | some region => (region, s)
  | none => (s.regions.size, { s with regions := s.regions.push ⟨T.name, T.chip, 0, #[]⟩ })

namespace Internal

/-- `callRegion`, with inputs and outputs typed by the chip's interface `I`. Internal, as
`callRegion` is; a missing region reads as the default, as there. -/
def callRegionTyped (region : Nat) (I : Interface) (inputs : Values I.inputs) :
    CircuitM (Values I.outputs) := do
  let invocation := ((← get).regions[region]!).invocations
  let _ ← callRegion region inputs.exprs
  return Values.of I.outputs region invocation

end Internal

/-- A call of chip `T`: the next invocation of its region, with `inputs` for its interface's
inputs. Returns the invocation's outputs. -/
def callTyped (T : TypedChip) (inputs : Values T.interface.inputs) :
    CircuitM (Values T.interface.outputs) := do
  let region ← regionOf T
  Internal.callRegionTyped region T.interface inputs

/-! ## Composite chips

A composite chip is a program that calls chips, under its name: `composite name body` runs `body`
and records the calls and public outputs it made (`Scope`), so the circuit can be described one
composite at a time, in the order the composites return. A composite is called like any program,
and its specification is its body's (`composite_spec`). The description groups runs by name and
then by shape, so a name only groups: runs that differ get definitions of their own. -/

/-- How far `s` has been built. -/
def CircuitBuilder.extent (s : CircuitBuilder) : Extent :=
  ⟨s.invocationOrder.size, s.publicOutputs.size, s.regions.map (·.invocations)⟩

/-- Runs `body` as the composite chip `name`. -/
def composite {α : Type} (name : String) (body : CircuitM α) : CircuitM α := fun s =>
  let r := body.run s
  (r.1, { r.2 with scopes := r.2.scopes.push ⟨name, s.extent, r.2.extent⟩ })

/-- A public value of `w` bits: its position among the circuit's public values. -/
structure PublicValue (w : Nat) where
  id : Nat

/-- Makes one value public. Returns its public value, the next. -/
def publishOne {w : Nat} (value : Value w) : CircuitM (PublicValue w) := modifyGet fun s =>
  (⟨s.publicWidths.size⟩,
   { s with publicWidths := s.publicWidths.push w
            publicOutputs := s.publicOutputs.push (s.publicWidths.size, value.expr) })

/-- Makes each value public, in order. Returns their public values. -/
def publicOutput {w n : Nat} (values : Vector (Value w) n) :
    CircuitM (Vector (PublicValue w) n) :=
  Vector.ofFnM fun k => publishOne values[k]

/-! ## Finishing -/

/-- A copy constraint: the XOR of the committed placements is the constant XOR the public
placements, on each of its rows. -/
structure CopyConstraint where
  committed : List (Placement InvocationVector)
  publics   : List (Placement Nat)
  constant  : Nat
  deriving DecidableEq, Repr

/-- A finished circuit: its regions, the widths of its public values, and its copy
constraints. -/
structure Circuit where
  regions         : Array Region
  publicWidths    : Array Nat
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
  vec     : InvocationVector → Bits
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

/-- The bits of a linear expression. -/
def LinearExpression.eval (val : Origin → Bits) (e : LinearExpression) : Bits :=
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
bits. A call binds all its inputs or, as an error, none (`bindInputs`), so every invocation has a
source for each input. -/
def CircuitBuilder.misfits (s : CircuitBuilder) : List String :=
  (s.regions.toList.zipIdx.flatMap fun (r, i) =>
    (if r.chip.committedWidths.all (· ≤ 64) && r.chip.expressions.all (·.width ≤ 64) then []
      else [s!"region {i}'s chip has a vector wider than 64 bits"]) ++
    (r.inputSources.toList.zipIdx.filterMap fun (source, k) => match source with
      | .expression e => if s.Fits e then none else some s!"input {k} of region {i} does not fit"
      | .privateInput _ => none)) ++
  s.publicOutputs.toList.filterMap fun (id, e) =>
    if s.Fits e then none else some s!"public output {id} does not fit"

/-- The circuit: each call's copy constraints in call order, then each public output's. -/
def CircuitBuilder.finish (s : CircuitBuilder) : Circuit where
  regions := s.regions
  publicWidths := s.publicWidths
  privatesHomed := s.privateInputs.all (·.2.isSome)
  errors := s.errors.toList ++ s.misfits
  copyConstraints :=
    s.invocationOrder.toList.flatMap (fun (region, invocation) =>
      s.callConstraints region invocation) ++
    s.publicOutputs.toList.map fun (id, e) => s.equate e (.publicValue id) e.width

end Arithmetization
