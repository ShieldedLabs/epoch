import Epoch.Arithmetization.Log

/-!
# Nested descriptions

A circuit's copy constraints, described once per composite chip rather than once per run.

Each run of a composite chip adds copy constraints, one per input of each chip call its body makes
and one per value it asserts is zero. Runs of the same composite add the same constraints up to what
they read: their own chip invocations, at positions that move from run to run, and values from
outside the run, which the composite's caller passed in. A description holds each composite's
constraints once, as a definition, which reads its own invocations relative to its run and every
value from outside as an argument: a committed vector or public value from outside the run, and a
constant that differs from run to run. A constant that every run shares stays in the definition. A
definition calls the definitions of the composites its body runs, giving where each callee's run
starts relative to its own, and the callee's arguments in its own terms. The root is the circuit,
the outermost composite, which spans every call and assertion; its arguments are the public values
and constants it reads. The copy constraints that make values public are the root's alone, as only a
program's result is public, and are listed as they are.

A description means its expansion: the flat list of copy constraints its root's run adds for chip
calls, then those of its public outputs, then those its root's run adds for assertions. `describe`
returns a description only if that expansion is exactly the circuit's copy constraints, which it
checks, so a description means what the circuit means (`expand_of_describe`), and everything proved
about the circuit holds of it. Runs of one composite that differ in shape, as when a private input
lives in one run's call but reaches the next by a copy constraint, get one definition per shape, and
so do runs of one name nested in each other. The runs, and which run each is called by, are read off
the program's log, whose composite entries are its runs as a tree.
-/

namespace Arithmetization

/-! ## Descriptions -/

/-- What a definition reads: invocation `invocation` of `region` among those its run makes,
counting from the run's first; argument `index` of its run; or the constant `value`. -/
inductive Reference where
  /-- Committed vector `committed` of invocation `invocation` of `region`, counting from the run's
  first invocation of `region`. -/
  | own (region invocation committed : Nat)
  /-- Argument `index` of the run. -/
  | argument (index : Nat)
  /-- The constant `value`. -/
  | constant (value : Nat)
  deriving DecidableEq, Repr

/-- A value from outside a run, which an argument of the run stands for. -/
inductive Argument where
  /-- A committed vector of an invocation outside the run. -/
  | vector (v : InvocationVector)
  /-- Public value `id`. -/
  | publicValue (id : Nat)
  /-- The constant `value`. -/
  | constant (value : Nat)
  deriving DecidableEq, Repr

/-- A copy constraint of a definition: its committed placements read references, its public
placements read arguments by index, and its constant is a reference. -/
structure DefinitionConstraint where
  /-- The placements of committed vectors, each read through a reference. -/
  committed : List (Placement Reference)
  /-- The placements of public values, each read through the run's argument at that index. -/
  publics   : List (Placement Nat)
  /-- The constant the placements XOR to, a constant written in place or an argument. -/
  constant  : Reference
  deriving DecidableEq, Repr

/-- A call a definition makes: the definition called; for each region, where the callee's run
starts, relative to where the caller's starts; and the callee's arguments, in the caller's
terms. -/
structure DefinitionCall where
  /-- The index of the definition called. -/
  definition : Nat
  /-- For each region, how many of its invocations the caller's run makes before the callee's
  starts. -/
  offsets    : Array Nat
  /-- The callee's arguments, in the caller's terms. -/
  arguments  : Array Reference
  deriving DecidableEq, Repr

/-- One step of a run's copy constraints: those of one chip invocation or assertion of the run's
own, or those of definition call `index` of the run. -/
inductive Step where
  /-- Copy constraints of the run's own: those of one chip invocation or one assertion. -/
  | own (constraints : List DefinitionConstraint)
  /-- The copy constraints of the run of definition call `index`. -/
  | definitionCall (index : Nat)
  deriving DecidableEq, Repr

/-- A composite chip's copy constraints: the calls its body makes of other composites'
definitions, then the steps of its chip calls in call order and of its assertions in order. -/
structure Definition where
  /-- The name of the composite chip. -/
  name           : String
  /-- The calls the composite's body makes of other composites' definitions. -/
  calls          : Array DefinitionCall
  /-- The steps of the run's chip calls, in call order. -/
  chipCallSteps  : List Step
  /-- The steps of the run's assertions, in order. -/
  assertionSteps : List Step
  deriving DecidableEq, Repr, Inhabited

/-- A circuit's copy constraints: its composites' definitions, the root's definition, the root's
arguments, and the copy constraints of its public outputs. -/
structure Description where
  /-- The definitions of the circuit's composites, which calls index. -/
  definitions   : Array Definition
  /-- The index of the root's definition. -/
  root          : Nat
  /-- The root's arguments: the public values and constants it reads. -/
  rootArguments : Array Argument
  /-- The copy constraints that make values public, as they are. -/
  publicOutputs : List CopyConstraint
  deriving Repr

/-! ## Expansion -/

/-- What reference `r` reads, in a run starting at `bases` with arguments `args`. -/
def Reference.resolve (bases : Array Nat) (args : Array Argument) : Reference → Option Argument
  | .own region invocation committed =>
    some (.vector ⟨region, bases.getD region 0 + invocation, committed⟩)
  | .argument index => args[index]?
  | .constant value => some (.constant value)

/-- Constraint `c`, in a run starting at `bases` with arguments `args`. -/
def DefinitionConstraint.instantiate (bases : Array Nat) (args : Array Argument)
    (c : DefinitionConstraint) : Option CopyConstraint := do
  let committed ← c.committed.mapM fun p => do
    match ← p.source.resolve bases args with
    | .vector v => pure { p with source := v }
    | _ => none
  let publics ← c.publics.mapM fun p => do
    match ← args[p.source]? with
    | .publicValue id => pure { p with source := id }
    | _ => none
  let constant ← match ← c.constant.resolve bases args with
    | .constant value => some value
    | _ => none
  pure ⟨committed, publics, constant⟩

/-- The copy constraints of a run of definition `d` starting at `bases` with arguments `args`:
those of its chip calls, and those of its assertions. Calls may nest `fuel` deep. -/
def Description.expandRun (D : Description) :
    Nat → Nat → Array Nat → Array Argument →
      Option (List CopyConstraint × List CopyConstraint)
  | 0, _, _, _ => none
  | fuel + 1, d, bases, args => do
    let definition ← D.definitions[d]?
    let runs ← definition.calls.toList.mapM fun call => do
      let arguments ← call.arguments.toList.mapM (·.resolve bases args)
      D.expandRun fuel call.definition (call.offsets.mapIdx fun r o => bases.getD r 0 + o)
        arguments.toArray
    let expandSteps (part : List CopyConstraint × List CopyConstraint → List CopyConstraint)
        (steps : List Step) : Option (List CopyConstraint) :=
      List.flatten <$> steps.mapM fun
        | .own constraints => constraints.mapM (·.instantiate bases args)
        | .definitionCall index => part <$> runs[index]?
    pure (← expandSteps (·.1) definition.chipCallSteps,
      ← expandSteps (·.2) definition.assertionSteps)

/-- The copy constraints `D` describes, in the order a circuit's are (`CircuitBuilder.finish`):
those of the root's run's chip calls, from the circuit's start, then those of its public outputs,
then those of the root's run's assertions. -/
def Description.expand (D : Description) : Option (List CopyConstraint) := do
  let (calls, assertions) ← D.expandRun D.definitions.size D.root #[] D.rootArguments
  pure (calls ++ D.publicOutputs ++ assertions)

/-! ## The runs of a program

A program's composite runs are the composite entries of its log, read with how far the circuit
has been built before and after each: its calls, its assertions and each region's invocations,
with calls placed as the replay placed them. -/

/-- How far a circuit has been built: its calls, its assertions and each region's invocations. -/
structure Extent where
  /-- The number of chip calls made. -/
  calls             : Nat
  /-- The number of values asserted to be zero. -/
  assertions        : Nat
  /-- The number of invocations of each region made. -/
  regionInvocations : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- The invocations of `region` by extent `e`. -/
def Extent.invocations (e : Extent) (region : Nat) : Nat := e.regionInvocations.getD region 0

/-- One run of a composite chip: its name, and the circuit's extent before and after it. -/
structure Scope where
  /-- The composite chip's name. -/
  name   : String
  /-- The circuit's extent before the run. -/
  before : Extent
  /-- The circuit's extent after the run. -/
  after  : Extent
  deriving DecidableEq, Repr, Inhabited

/-- The runs read so far, in the order they end, with each one's direct callees by index; and how
far the circuit has been built. -/
structure Runs where
  /-- The runs read so far, in the order they end. -/
  scopes  : Array Scope := #[]
  /-- Each run's direct callees, by index into `scopes`. -/
  callees : Array (List Nat) := #[]
  /-- How far the circuit has been built. -/
  extent  : Extent

mutual
/-- The runs of `e` that make calls or assertions, with calls placed as `homes` says. Returns the
indices of those `e` makes directly: itself, if it is one, or else those of its entries. A run that
makes neither adds no copy constraints, and nor do the runs inside it, so none of them is read. -/
def Entry.readRuns (homes : Homes) : Entry → StateM Runs (List Nat)
  | .privateInput .. => pure []
  | .call .. => modifyGet fun r =>
    let region := (homes.getD r.extent.calls (0, 0)).1
    ([], { r with extent := ⟨r.extent.calls + 1, r.extent.assertions,
      r.extent.regionInvocations.modify region (· + 1)⟩ })
  | .assertZero _ => modifyGet fun r =>
    ([], { r with extent := ⟨r.extent.calls, r.extent.assertions + 1,
      r.extent.regionInvocations⟩ })
  | .composite name entries => do
    let before := (← get).extent
    let mine ← Entry.readRunsAll homes entries
    modifyGet fun r =>
      if r.extent.calls = before.calls ∧ r.extent.assertions = before.assertions then ([], r)
      else ([r.scopes.size], { r with scopes := r.scopes.push ⟨name, before, r.extent⟩,
                                      callees := r.callees.push mine })

/-- `Entry.readRuns`, over a list. -/
def Entry.readRunsAll (homes : Homes) : List Entry → StateM Runs (List Nat)
  | [] => pure []
  | e :: es => do
    let mine ← e.readRuns homes
    let rest ← Entry.readRunsAll homes es
    pure (mine ++ rest)
end

/-- The runs of `log`, in the order they end, with calls placed as `homes` says among
`regions` regions: the root, `circuit`, spanning every call and assertion, is last. With each
run's direct callees. -/
def logRuns (log : List Entry) (homes : Homes) (regions : Nat) :
    Array Scope × Array (List Nat) :=
  let start : Extent := ⟨0, 0, Array.replicate regions 0⟩
  let (mine, r) := (Entry.readRunsAll homes log).run { extent := start }
  (r.scopes.push ⟨"circuit", start, r.extent⟩, r.callees.push mine)

/-! ## Describing a circuit

Innermost runs first: each run is described with every constant written in place, after its
callees; runs of one name and shape share a definition, in which the constants that differ between
them become arguments. -/

/-- The index of argument `a`, adding it if it is new. -/
def argumentIndex (a : Argument) : StateM (Array Argument) Nat := modifyGet fun args =>
  match args.findIdx? (· == a) with
  | some index => (index, args)
  | none => (args.size, args.push a)

/-- How run `scope` reads committed vector `v`: as its own if the run made the invocation, and as
an argument otherwise. -/
def abstractVector (scope : Scope) (v : InvocationVector) : StateM (Array Argument) Reference :=
  let low := scope.before.invocations v.region
  if low ≤ v.invocation ∧ v.invocation < scope.after.invocations v.region then
    pure (.own v.region (v.invocation - low) v.committed)
  else .argument <$> argumentIndex (.vector v)

/-- How run `scope` reads argument `a` of a run it calls. -/
def abstractArgument (scope : Scope) : Argument → StateM (Array Argument) Reference
  | .vector v => abstractVector scope v
  | .publicValue id => .argument <$> argumentIndex (.publicValue id)
  | .constant value => pure (.constant value)

/-- Copy constraint `c` of run `scope`, with its constant in place. -/
def abstractConstraint (scope : Scope) (c : CopyConstraint) :
    StateM (Array Argument) DefinitionConstraint := do
  let committed ← c.committed.mapM fun p => do
    pure { p with source := ← abstractVector scope p.source }
  let publics ← c.publics.mapM fun p => do
    pure { p with source := ← argumentIndex (.publicValue p.source) }
  pure ⟨committed, publics, .constant c.constant⟩

/-- A run already described: its scope, its definition and its arguments. -/
structure DescribedRun where
  /-- The run's scope. -/
  scope      : Scope
  /-- The index of the run's definition. -/
  definition : Nat
  /-- The run's arguments, which the definition's argument references read. -/
  arguments  : Array Argument

/-- The steps of run `scope`, one per call it makes, or one per assertion, as `count` counts them
in an extent: at a position in a callee's run, definition call `index` of that callee where its
run starts and nothing after; elsewhere, `own` with the position's constraints. -/
def runSteps (scope : Scope) (callees : List DescribedRun) (count : Extent → Nat)
    (constraints : Nat → List CopyConstraint) : StateM (Array Argument) (List Step) :=
  (List.range (count scope.after - count scope.before)).filterMapM fun k => do
    let position := count scope.before + k
    match callees.zipIdx.find? fun (c, _) =>
        count c.scope.before ≤ position ∧ position < count c.scope.after with
    | some (c, index) =>
      pure (if count c.scope.before = position then some (.definitionCall index) else none)
    | none => some <$> .own <$> (constraints position).mapM (abstractConstraint scope)

/-- Run `scope` of circuit `s`, whose direct callees `callees` are described: its definition with
every constant in place, and its arguments. -/
def describeRun (s : CircuitBuilder) (scope : Scope) (callees : List DescribedRun) :
    Definition × Array Argument :=
  let regionCount := s.regions.size
  let run : StateM (Array Argument) Definition := do
    let calls ← callees.mapM fun c => do
      let arguments ← c.arguments.mapM (abstractArgument scope)
      pure { definition := c.definition, arguments
             offsets := Array.ofFn fun r : Fin regionCount =>
               c.scope.before.invocations r - scope.before.invocations r : DefinitionCall }
    let chipCallSteps ← runSteps scope callees (·.calls) fun position =>
      match s.invocationOrder[position]? with
      | some (region, invocation) => s.callConstraints region invocation
      | none => []
    let assertionSteps ← runSteps scope callees (·.assertions) fun position =>
      match s.assertions[position]? with
      | some e => [s.assertion e]
      | none => []
    pure { name := scope.name, calls := calls.toArray, chipCallSteps, assertionSteps }
  run.run #[]

/-- `r` with its constant, if it is one, replaced by `f` of it. -/
def Reference.mapConstant {m : Type → Type} [Monad m] (f : Nat → m Reference) :
    Reference → m Reference
  | .constant value => f value
  | r => pure r

/-- `d` with each constant written in place replaced by `f` of it, in a fixed order. -/
def Definition.mapConstants {m : Type → Type} [Monad m] (f : Nat → m Reference)
    (d : Definition) : m Definition := do
  let step : Step → m Step
    | .own constraints => Step.own <$> constraints.mapM fun c => do
      pure { c with constant := ← c.constant.mapConstant f }
    | .definitionCall index => pure (.definitionCall index)
  let calls ← d.calls.mapM fun c => do
    pure { c with arguments := ← c.arguments.mapM (·.mapConstant f) }
  pure { d with calls, chipCallSteps := ← d.chipCallSteps.mapM step,
                   assertionSteps := ← d.assertionSteps.mapM step }

/-- The constants written in `d`, in order, and `d` with each of them zero. -/
def Definition.constants (d : Definition) : Definition × Array Nat :=
  (d.mapConstants (m := StateM (Array Nat)) fun value => do
    modify (·.push value); pure (.constant 0)).run #[]

/-- `d`, from a run with arguments `args`, with each constant at a position `varies` marks
replaced by a new argument, appended to `args`. -/
def Definition.parameterize (d : Definition) (args : Array Argument) (varies : Nat → Bool) :
    Definition × Array Argument :=
  let (d', (_, args')) := (d.mapConstants (m := StateM (Nat × Array Argument)) fun value =>
    modifyGet fun (position, args) =>
      if varies position then (.argument args.size, (position + 1, args.push (.constant value)))
      else (.constant value, (position + 1, args))).run (0, args)
  (d', args')

/-- The height of each run: zero with no callees, else one more than its highest callee's. -/
def heights (callees : Array (List Nat)) : Array Nat :=
  callees.foldl (fun heights cs =>
    heights.push ((cs.map fun j => heights[j]! + 1).foldl max 0)) #[]

/-- The description of circuit `s`, assembled from `log` with calls placed as `homes` says,
before checking its expansion. -/
def describeRuns (log : List Entry) (homes : Homes) (s : CircuitBuilder) :
    Except String Description := do
  let (scopes, callees) := logRuns log homes s.regions.size
  let height := heights callees
  let mut definitions : Array Definition := #[]
  let mut described : Array (Option DescribedRun) := Array.replicate scopes.size none
  -- Lowest runs first, so a run's callees are described before it.
  for level in List.range ((height.foldl max 0) + 1) do
    let runs := (List.range scopes.size).filter fun i => height[i]! == level
    -- Each run with its constants in place.
    let mut written : List (Nat × Definition × Array Argument) := []
    for i in runs do
      let described' ← callees[i]!.mapM fun j => match described[j]! with
        | some c => pure c
        | none => throw "internal: a run's callee was not described before it"
      written := written ++ [(i, describeRun s scopes[i]! described')]
    -- Runs of one name and shape, with every constant zero, share a definition; within it, a
    -- constant becomes an argument where it differs between the runs. A shape names its
    -- callees' definitions, so runs of one shape have one height.
    let shaped := written.map fun (i, d, args) => (i, d, args, d.constants)
    let shapes := shaped.foldl (fun shapes (_, _, _, shape, _) =>
      if shapes.contains shape then shapes else shapes ++ [shape]) []
    for shape in shapes do
      let group := shaped.filter fun (_, _, _, other, _) => other == shape
      let firstConstants := (group.head?.map fun (_, _, _, _, values) => values).getD #[]
      let varies := fun position => group.any fun (_, _, _, _, values) =>
        values[position]? != firstConstants[position]?
      let index := definitions.size
      for (i, d, args, _) in group do
        let (parameterized, arguments) := d.parameterize args varies
        if definitions.size == index then definitions := definitions.push parameterized
        described := described.set! i (some ⟨scopes[i]!, index, arguments⟩)
  let some (some root) := described.back? | throw "internal: the circuit's run was not described"
  pure ⟨definitions, root.definition, root.arguments,
    s.publicOutputs.toList.flatMap fun (id, e) => s.publicOutputConstraints id e⟩

/-- The description of the circuit program `program` assembles, whose public values are
`publics` of its result, if its expansion is the circuit's copy constraints. -/
def describe {α : Type} (program : CircuitM α) (publics : α → List Term) :
    Except String Description :=
  describeRuns (program {}).2.2 (assembled program publics).2 (assembled program publics).1 >>=
    fun D =>
    if D.expand = some (assemble program publics).copyConstraints then .ok D
    else .error "the description does not expand to the circuit's copy constraints"

end Arithmetization
