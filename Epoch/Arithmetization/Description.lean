import Epoch.Arithmetization.Circuit

/-!
# Nested descriptions

A circuit's copy constraints, described once per composite chip rather than once per run.

Each run of a composite chip adds copy constraints: one per input of each chip call its body
makes, and one per public output. Runs of the same composite add the same constraints up to what
they read: their own chip invocations, at positions that move from run to run, and values from
outside the run, which the composite's caller passed in. A description holds each composite's
constraints once, as a definition, which reads its own invocations relative to its run and every
value from outside as an argument: a committed vector or public value from outside the run, and a
constant that differs from run to run. A constant that every run shares stays in the definition.
A definition calls the definitions of the composites its body runs, giving where each callee's
run starts relative to its own, and the callee's arguments in its own terms. The root is the last
run to end, which spans the circuit; its arguments are the public values and constants it reads.

A description means its expansion: the flat list of copy constraints its root's run adds.
`describe` returns a description only if that expansion is exactly the circuit's copy
constraints, which it checks, so a description means what the circuit means
(`expand_of_describe`), and everything proved about the circuit holds of it. Runs of one
composite that differ in shape, as when a private input lives in one run's call but reaches the
next by a copy constraint, get one definition per shape, and so do runs of one name nested in
each other. `describe` also requires the root, the last run to end, to span the circuit, so a
circuit with no composite, or whose root adds no copy constraints, has no description; soundness
does not rest on this, since a description that broke it would not expand to the circuit.
-/

namespace Arithmetization

/-! ## Descriptions -/

/-- What a definition reads: invocation `invocation` of `region` among those its run makes,
counting from the run's first; argument `index` of its run; or the constant `value`. -/
inductive Reference where
  | own (region invocation committed : Nat)
  | argument (index : Nat)
  | constant (value : Nat)
  deriving DecidableEq, Repr

/-- A value from outside a run, which an argument of the run stands for. -/
inductive Argument where
  | vector (v : InvocationVector)
  | publicValue (id : Nat)
  | constant (value : Nat)
  deriving DecidableEq, Repr

/-- A copy constraint of a definition: its committed placements read references, its public
placements read arguments by index, and its constant is a reference. -/
structure DefinitionConstraint where
  committed : List (Placement Reference)
  publics   : List (Placement Nat)
  constant  : Reference
  deriving DecidableEq, Repr

/-- A call a definition makes: the definition called; for each region, where the callee's run
starts, relative to where the caller's starts; and the callee's arguments, in the caller's
terms. -/
structure DefinitionCall where
  definition : Nat
  offsets    : Array Nat
  arguments  : Array Reference
  deriving DecidableEq, Repr

/-- One step of a run's copy constraints: those of one chip invocation or public output of the
run's own, or those of definition call `index` of the run. -/
inductive Step where
  | own (constraints : List DefinitionConstraint)
  | definitionCall (index : Nat)
  deriving DecidableEq, Repr

/-- A composite chip's copy constraints: the calls its body makes of other composites'
definitions, then the steps of its chip calls in call order and of its public outputs in order. -/
structure Definition where
  name        : String
  calls       : Array DefinitionCall
  chipCallSteps     : List Step
  publicOutputSteps : List Step
  deriving DecidableEq, Repr, Inhabited

/-- A circuit's copy constraints: its composites' definitions, the root's definition, and the
root's arguments. -/
structure Description where
  definitions   : Array Definition
  root          : Nat
  rootArguments : Array Argument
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
those of its chip calls, and those of its public outputs. Calls may nest `fuel` deep. -/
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
      ← expandSteps (·.2) definition.publicOutputSteps)

/-- The copy constraints `D` describes: those of the root's run, from the circuit's start, in the
order a circuit's are (`CircuitBuilder.finish`): from chip calls, then from public outputs. -/
def Description.expand (D : Description) : Option (List CopyConstraint) := do
  let (calls, outputs) ← D.expandRun D.definitions.size D.root #[] D.rootArguments
  pure (calls ++ outputs)

/-! ## Describing a circuit

Innermost runs first: each run is described with every constant written in place, after its
callees; runs of one name and shape share a definition, in which the constants that differ between
them become arguments. -/

/-- The invocations of `region` by extent `e`, zero for a region added after it. -/
def Extent.invocations (e : Extent) (region : Nat) : Nat := e.regionInvocations.getD region 0

/-- The run adds no copy constraints: it makes no calls and no public outputs. -/
def Scope.isEmpty (s : Scope) : Bool :=
  s.before.calls == s.after.calls && s.before.publicOutputs == s.after.publicOutputs

/-- Run `inner` lies within run `outer`: its calls and public outputs are among `outer`'s. Of
two runs that add copy constraints, one lies within the other or they share none. -/
def Scope.within (inner outer : Scope) : Bool :=
  outer.before.calls ≤ inner.before.calls && inner.after.calls ≤ outer.after.calls &&
    outer.before.publicOutputs ≤ inner.before.publicOutputs &&
    inner.after.publicOutputs ≤ outer.after.publicOutputs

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
  scope      : Scope
  definition : Nat
  arguments  : Array Argument

/-- The steps of run `scope` over positions `[low, high)`: at a position in a callee's run,
definition call `index` of that callee where its run starts and nothing after; elsewhere, `own`
with the position's constraints. `span` gives a run's positions. -/
def runSteps (scope : Scope) (callees : List DescribedRun) (span : Scope → Nat × Nat)
    (low high : Nat) (constraints : Nat → List CopyConstraint) :
    StateM (Array Argument) (List Step) :=
  (List.range (high - low)).filterMapM fun k => do
    let position := low + k
    match callees.zipIdx.find? fun (c, _) =>
        (span c.scope).1 ≤ position ∧ position < (span c.scope).2 with
    | some (c, index) =>
      pure (if (span c.scope).1 = position then some (.definitionCall index) else none)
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
    let chipCallSteps ← runSteps scope callees (fun r => (r.before.calls, r.after.calls))
      scope.before.calls scope.after.calls fun position =>
        match s.invocationOrder[position]? with
        | some (region, invocation) => s.callConstraints region invocation
        | none => []
    let publicOutputSteps ← runSteps scope callees
      (fun r => (r.before.publicOutputs, r.after.publicOutputs))
      scope.before.publicOutputs scope.after.publicOutputs fun position =>
        match s.publicOutputs[position]? with
        | some (id, e) => [s.equate e (.publicValue id) e.width]
        | none => []
    pure { name := scope.name, calls := calls.toArray, chipCallSteps, publicOutputSteps }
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
                   publicOutputSteps := ← d.publicOutputSteps.mapM step }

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

/-- The direct callees of each run, by position: runs end in post-order, so a run's direct
callees are the runs before it, within it, and not yet claimed by a run in between. -/
def directCallees (scopes : Array Scope) : Array (List Nat) := Id.run do
  let mut callees : Array (List Nat) := #[]
  let mut unclaimed : List Nat := []
  for scope in scopes do
    let mine := unclaimed.takeWhile fun j => scopes[j]!.within scope
    unclaimed := callees.size :: unclaimed.drop mine.length
    callees := callees.push mine.reverse
  callees

/-- The height of each run: zero with no callees, else one more than its highest callee's. -/
def heights (callees : Array (List Nat)) : Array Nat :=
  callees.foldl (fun heights cs =>
    heights.push ((cs.map fun j => heights[j]! + 1).foldl max 0)) #[]

/-- The description of circuit `s` from its runs, before checking its expansion. -/
def describeRuns (s : CircuitBuilder) : Except String Description := do
  -- Runs that add no copy constraints describe nothing; the rest nest.
  let scopes := s.scopes.filter (!·.isEmpty)
  let callees := directCallees scopes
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
  let some (some root) := described.back? | throw "the circuit has no composite chip"
  if !(root.scope.before.calls == 0 && root.scope.after.calls == s.invocationOrder.size &&
      root.scope.before.publicOutputs == 0 &&
      root.scope.after.publicOutputs == s.publicOutputs.size) then
    throw "the last composite chip to end does not span the circuit"
  pure ⟨definitions, root.definition, root.arguments⟩

/-- The description of circuit `s`, if its expansion is `s`'s copy constraints. -/
def describe (s : CircuitBuilder) : Except String Description :=
  describeRuns s >>= fun D =>
    if D.expand = some s.finish.copyConstraints then .ok D
    else .error "the description does not expand to the circuit's copy constraints"

end Arithmetization
