import Epoch.Arithmetization.ChipBody

/-!
# Chip templates: a chip body run once (study prototype)

A chip template runs a chip body once, on placeholders for its arguments, and keeps what the run
gave: the frame, the log and the result. A call of the template relocates the kept log and
result to where the call is: the template's calls and private inputs are numbered after the
program's, and each placeholder is read as the argument passed for it.

The frame's free vectors, the ones its rows do not compute, are its inputs. A vector the body
materialized from a value that reads only the template's arguments takes that value in the
frame's call, as a leaf chip's input takes it today: one copy constraint, or none where the
argument is a private input, which then lives there. Every other free vector takes a private
input of the call's own, as a leaf chip's hints are today; one materialized from a value the
body's own calls make is also asserted equal to it. So a frame is a chip like any other to
lowering and to witness generation.

A template whose frame has no rows calls no frame: it is a composite.
-/

namespace Arithmetization

/-! ## Relocating a template's values -/

/-- Where a template's variables are in the program that calls it: its call `k` is the
program's call `calls + k - dropped`, its first private inputs are placeholders for `arguments`,
and the private inputs after them are the program's from `privateInputs`. `dropped` is 1 where
the template's frame, its call 0, has no rows and the program does not call it, and else 0. -/
structure Relocation where
  calls         : Nat
  dropped       : Nat
  privateInputs : Nat
  arguments     : List Term

namespace Relocation

/-- A template's call, in the program. -/
def call (σ : Relocation) (k : Nat) : Nat := σ.calls + k - σ.dropped

/-- A template's variable, in the program: a variable, or for a placeholder its argument. -/
def var (σ : Relocation) : Var → Var ⊕ Term
  | .call k id => .inl (.call (σ.call k) id)
  | .privateInput i =>
    match σ.arguments[i]? with
    | some argument => .inr argument
    | none => .inl (.privateInput (σ.privateInputs + (i - σ.arguments.length)))
  | .publicValue j => .inl (.publicValue j)

/-- The bits a template's variables hold, given the program's. -/
def pull (σ : Relocation) (env : Env) : Env := fun v =>
  match σ.var v with
  | .inl v' => env v'
  | .inr argument => argument.eval env

/-- A template's placement, in the program: its placements and a constant. A placement of a
placeholder is the argument's bits it reads, moved to its rows. -/
def placement (σ : Relocation) (p : Placement Var) : List (Placement Var) × Nat :=
  match σ.var p.source with
  | .inl v => ([{ p with source := v }], 0)
  | .inr argument =>
    ((argument.terms.filterMap (·.slice p.sourceLow p.length)).map fun q =>
        { q with destinationLow := q.destinationLow + p.destinationLow },
      (argument.constant / 2 ^ p.sourceLow) % 2 ^ p.length * 2 ^ p.destinationLow)

/-- The placements and the constant of a template's placements, in the program. -/
def placements (σ : Relocation) : List (Placement Var) → Nat → List (Placement Var) × Nat
  | [], constant => ([], constant)
  | p :: ps, constant =>
    let first := σ.placement p
    let rest := σ.placements ps constant
    (first.1 ++ rest.1, first.2 ^^^ rest.2)

/-- A template's term, in the program. -/
def term (σ : Relocation) (t : Term) : Term :=
  ⟨t.width, (σ.placements t.terms t.constant).1, (σ.placements t.terms t.constant).2⟩

/-- A template's value, in the program. -/
def value (σ : Relocation) {w : Nat} (v : Value w) : Value w := ⟨σ.term v.term, v.width_eq⟩

/-- A template's values for segments, in the program. -/
def values (σ : Relocation) : {segments : List Segment} → Values segments → Values segments
  | [], () => ()
  | _ :: _, (xs, rest) => (xs.map σ.value, σ.values rest)

mutual
/-- A template's entry, in the program. -/
def entry (σ : Relocation) : Entry → Entry
  | .privateInput id width source =>
    .privateInput (σ.privateInputs + (id - σ.arguments.length)) width
      (source.map fun h => { h with arguments := h.arguments.map (·.map σ.term) })
  | .call T k inputs => .call T (σ.call k) (σ.values inputs)
  | .assertZero value => .assertZero (σ.term value)
  | .composite name entries => .composite name (σ.entries entries)

/-- `Relocation.entry`, over a list. -/
def entries (σ : Relocation) : List Entry → List Entry
  | [] => []
  | e :: es => σ.entry e :: σ.entries es
end

end Relocation

/-- What a template can give back: a result that can be relocated to a call. -/
class Relocatable (α : Type) where
  relocate : Relocation → α → α

/-- What a template can take: arguments with placeholders, private inputs from a given one on,
and their terms in the placeholders' order. -/
class TemplateArgument (α : Type) extends Relocatable α where
  count       : Nat
  placeholder : Nat → α
  terms       : α → List Term

instance {w : Nat} : TemplateArgument (Value w) where
  relocate σ v := σ.value v
  count := 1
  placeholder n := Value.whole w (.privateInput n)
  terms v := [v.term]

instance : TemplateArgument Unit where
  relocate _ _ := ()
  count := 0
  placeholder _ := ()
  terms _ := []

instance {α β : Type} [Relocatable α] [Relocatable β] : Relocatable (α × β) where
  relocate σ x := (Relocatable.relocate σ x.1, Relocatable.relocate σ x.2)

instance {α β : Type} [TemplateArgument α] [TemplateArgument β] : TemplateArgument (α × β) where
  count := TemplateArgument.count α + TemplateArgument.count β
  placeholder n :=
    (TemplateArgument.placeholder n, TemplateArgument.placeholder (n + TemplateArgument.count α))
  terms x := TemplateArgument.terms x.1 ++ TemplateArgument.terms x.2

/-! ## The frame, with its free vectors as inputs -/

/-- The free vectors of a build state, last first: each committed vector that its rows do not
compute. One the body made as an input keeps that name, followed by how many earlier free
vectors have the name if any has; one the body materialized is named `materialized` likewise.
If two names so made are the same, every free vector is named by its number instead. -/
def BuildState.freeVectors (s : BuildState) : List NamedVector :=
  let ids : List Nat := (s.sources.reverse.zipIdx.filter fun x =>
    match x.1 with
    | .input => true
    | _ => false).map (·.2)
  let given := fun id => ((s.inputs.find? (·.id == id)).map (·.name)).getD "materialized"
  let named : List NamedVector × List String := ids.foldl (fun found id =>
    let earlier := found.2.count (given id)
    (⟨if earlier = 0 then given id else given id ++ "_" ++ toString earlier, id⟩ :: found.1,
      given id :: found.2)) ([], [])
  if (named.1.map NamedVector.name).Nodup then named.1
  else (ids.map fun id => (⟨toString id, id⟩ : NamedVector)).reverse

/-- A frame's chip: what the build state finishes as, with its free vectors as its inputs and no
outputs, if that is sound and its committed vectors are at most 64 bits; if not, the chip no
assignment satisfies. -/
def frameChip (s : BuildState) : Chip :=
  let chip := ({ s with inputs := s.freeVectors, outputs := [] } : BuildState).finish
  if chip.Sound && chip.committedWidths.all (· ≤ 64) then chip else Chip.refusing [] []

/-- One segment for each input of `chip`. -/
def Chip.inputSegments (chip : Chip) : List Segment :=
  chip.inputs.map fun n => ⟨chip.committedWidth n.id, 1, #v[n.id]⟩

theorem Chip.inputsOf_inputSegments (chip : Chip) :
    (⟨chip.inputSegments, []⟩ : Interface).InputsOf chip := by
  unfold Interface.InputsOf Chip.inputSegments Segment.flatten
  generalize chip.inputs = inputs
  induction inputs with
  | nil => rfl
  | cons n ns ih => simp [ih]

theorem frameChip_sound (s : BuildState) :
    (frameChip s).Sound = true ∧ (frameChip s).committedWidths.all (· ≤ 64) = true := by
  unfold frameChip
  dsimp only
  split
  · next h => simpa using h
  · exact ⟨by decide, by decide⟩

/-! ## What the frame's call passes

A free vector of the frame is an input of its call. One the body materialized from a value that
reads only the template's arguments and public values takes that value: the argument's term, as
a leaf chip's input takes it today. Every other takes a private input of the call's own. -/

/-- `t` reads only placeholders, the first `arguments` private inputs, and public values: what
exists before the frame's call. -/
def Term.ReadsArguments (arguments : Nat) (t : Term) : Bool :=
  t.terms.all fun p => match p.source with
    | Var.call _ _ => false
    | Var.privateInput i => i < arguments
    | Var.publicValue _ => true

/-- The value frame vector `id` is given in the frame's call, if any: that of the first of
`materialized` to hold a value that reads only arguments. -/
def frameBinding (arguments : Nat) (materialized : List Materialized) (id : Nat) : Option Term :=
  (materialized.find? fun m => m.id == id && m.term.ReadsArguments arguments).map (·.term)

/-- The value input `n` is given in the frame's call, with its width the input's, if any. -/
def boundTerm (width : Nat → Nat) (binding : Nat → Option Term) (n : NamedVector) :
    Option { t : Term // t.width = width n.id } :=
  match binding n.id with
  | some t => if h : t.width = width n.id then some ⟨t, h⟩ else none
  | none => none

/-- What the frame's call passes for input `n`: its bound value, relocated, or private input
`next`. -/
def frameArgument (width : Nat → Nat) (binding : Nat → Option Term) (σ : Relocation)
    (n : NamedVector) (next : Nat) : Value (width n.id) :=
  match boundTerm width binding n with
  | some t => ⟨σ.term t.1, t.2⟩
  | none => Value.whole (width n.id) (.privateInput next)

/-- The next private input after what the frame's call passes for input `n`. -/
def nextPrivate (width : Nat → Nat) (binding : Nat → Option Term) (n : NamedVector)
    (next : Nat) : Nat :=
  match boundTerm width binding n with
  | some _ => next
  | none => next + 1

/-- What the frame's call passes for each of `inputs`, with private inputs from `next` on. -/
def frameArguments (width : Nat → Nat) (binding : Nat → Option Term) (σ : Relocation) :
    (inputs : List NamedVector) → (next : Nat) →
      Values (inputs.map fun n => ⟨width n.id, 1, #v[n.id]⟩)
  | [], _ => ()
  | n :: ns, next =>
    (#v[frameArgument width binding σ n next],
      frameArguments width binding σ ns (nextPrivate width binding n next))

/-- The log's entries for the private inputs the frame's call passes. -/
def framePrivateEntries (width : Nat → Nat) (binding : Nat → Option Term) :
    List NamedVector → Nat → List Entry
  | [], _ => []
  | n :: ns, next =>
    match boundTerm width binding n with
    | some _ => framePrivateEntries width binding ns next
    | none => .privateInput next (width n.id) :: framePrivateEntries width binding ns (next + 1)

/-- How many private inputs the frame's call passes. -/
def framePrivateCount (width : Nat → Nat) (binding : Nat → Option Term) :
    List NamedVector → Nat
  | [] => 0
  | n :: ns =>
    match boundTerm width binding n with
    | some _ => framePrivateCount width binding ns
    | none => framePrivateCount width binding ns + 1

/-- Materialized vector `m` is given its value in the frame's call: it is an input, of its
value's width, and its value is the one bound to it. -/
def Materialized.Passed (width : Nat → Nat) (binding : Nat → Option Term)
    (inputs : List NamedVector) (m : Materialized) : Bool :=
  inputs.any (·.id == m.id) && decide (binding m.id = some m.term) &&
    decide (m.term.width = width m.id)

/-- The assertion that materialized vector `m`, of the template's frame, call 0, holds its
value: for one the frame's call does not give its value. -/
def Materialized.assertion (m : Materialized) : Entry :=
  .assertZero ⟨m.term.width, Placement.whole (.call 0 m.id) m.term.width :: m.term.terms,
    m.term.constant⟩

/-- The assertions for the materialized vectors the frame's call does not give their values. -/
def templateAssertions (width : Nat → Nat) (binding : Nat → Option Term)
    (inputs : List NamedVector) (materialized : List Materialized) : List Entry :=
  (materialized.filter fun m => !m.Passed width binding inputs).map (·.assertion)

/-! ## Templates -/

/-- A chip body run once on placeholders: its frame, its result, what it materialized, and its
log, followed by the assertions for the materialized vectors the frame's call does not give
their values; with how many arguments it takes, how many calls it made, the frame's among them,
and how many private inputs beside its arguments. -/
structure ChipTemplate (α β : Type) where
  name          : String
  frame         : Chip
  sound         : frame.Sound = true ∧ frame.committedWidths.all (· ≤ 64) = true
  result        : β
  materialized  : List Materialized
  arguments     : Nat
  log           : List Entry
  calls         : Nat
  privateInputs : Nat

/-- The frame of a template, as a chip a program can call: its inputs are its free vectors. -/
def ChipTemplate.typedFrame {α β : Type} (T : ChipTemplate α β) : TypedChip where
  name := T.name
  chip := T.frame
  interface := ⟨T.frame.inputSegments, []⟩
  sound := ⟨Chip.inputsOf_inputSegments _, T.sound⟩

/-- The value each vector of the template's frame is given in the frame's call, if any. -/
def ChipTemplate.binding {α β : Type} (T : ChipTemplate α β) : Nat → Option Term :=
  frameBinding T.arguments T.materialized

/-- Where a template's body starts: the frame is call 0, and the placeholders of the arguments
are the first private inputs. -/
def templateStart (arguments : Nat) : ChipState :=
  { frameCall := 0, counters := { calls := 1, privateInputs := arguments } }

/-- The template of chip `name`: `body`, run once on placeholders for its arguments. -/
def chipTemplate {α β : Type} [TemplateArgument α] (name : String) (body : α → ChipM β) :
    ChipTemplate α β :=
  let r := (body (TemplateArgument.placeholder 0)).run (templateStart (TemplateArgument.count α))
  let frame := frameChip r.2.frame
  let binding := frameBinding (TemplateArgument.count α) r.2.materialized
  { name := name
    frame := frame
    sound := frameChip_sound r.2.frame
    result := r.1
    materialized := r.2.materialized
    arguments := TemplateArgument.count α
    log := r.2.log ++
      templateAssertions frame.committedWidth binding frame.inputs r.2.materialized
    calls := r.2.counters.calls
    privateInputs := r.2.counters.privateInputs - TemplateArgument.count α }

/-- Where a call of template `T` with `arguments` is, in a program at counters `c`: after the
private inputs the frame's call takes. -/
def ChipTemplate.relocation {α β : Type} [TemplateArgument α] (T : ChipTemplate α β) (arguments : α)
    (c : Counters) : Relocation :=
  ⟨c.calls, 0, c.privateInputs + framePrivateCount T.frame.committedWidth T.binding T.frame.inputs,
    TemplateArgument.terms arguments⟩

/-- A call of template `T` whose frame has rows: one call of the frame, which gives each
materialized vector its value where that reads only arguments, and each other free vector a
private input; then the template's log and result, relocated. -/
def ChipTemplate.callWithFrame {α β : Type} [TemplateArgument α] [Relocatable β]
    (T : ChipTemplate α β) (arguments : α) : CircuitM β := fun c =>
  let σ := T.relocation arguments c
  (Relocatable.relocate σ T.result,
    { calls := c.calls + T.calls, privateInputs := σ.privateInputs + T.privateInputs },
    [.composite T.name
      (framePrivateEntries T.frame.committedWidth T.binding T.frame.inputs c.privateInputs ++
        .call T.typedFrame c.calls
            (frameArguments T.frame.committedWidth T.binding σ T.frame.inputs c.privateInputs) ::
          σ.entries T.log)])

/-- The template's frame has no committed vector and no row: its body only calls. Such a
template is a composite: a call of it need not call the frame. -/
def ChipTemplate.frameless {α β : Type} (T : ChipTemplate α β) : Bool :=
  T.frame.committedWidths.isEmpty && T.frame.andConstraints.isEmpty && T.frame.inputs.isEmpty

/-- Where a call of a frameless template `T` with `arguments` is, in a program at counters `c`:
the template's call 1 is the program's next. -/
def ChipTemplate.relocationFrameless {α β : Type} [TemplateArgument α] (_T : ChipTemplate α β)
    (arguments : α) (c : Counters) : Relocation :=
  ⟨c.calls, 1, c.privateInputs, TemplateArgument.terms arguments⟩

/-- A call of a frameless template `T` with `arguments`: the template's log and result,
relocated, and no call of the frame. -/
def ChipTemplate.callFrameless {α β : Type} [TemplateArgument α] [Relocatable β]
    (T : ChipTemplate α β) (arguments : α) : CircuitM β := fun c =>
  let σ := T.relocationFrameless arguments c
  (Relocatable.relocate σ T.result,
    { calls := c.calls + T.calls - 1, privateInputs := c.privateInputs + T.privateInputs },
    [.composite T.name (σ.entries T.log)])

/-- A call of template `T` with `arguments`: with one call of its frame, unless the frame has
no rows. So a body that only calls costs what a composite costs, and no chip type. -/
def ChipTemplate.call {α β : Type} [TemplateArgument α] [Relocatable β] (T : ChipTemplate α β)
    (arguments : α) : CircuitM β :=
  if T.frameless then T.callFrameless arguments else T.callWithFrame arguments

end Arithmetization
