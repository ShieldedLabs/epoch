import Epoch.Arithmetization.Circuit

/-!
# Circuit programs as logs

A circuit program writes a log: each private input it takes, each chip it calls, each value it
asserts is zero, and each composite chip it runs, as a tree. Its values are terms over variables,
each a committed vector of a call, a private input or a public value, so what a value means does
not depend on what the program does after it: an environment, which gives each variable its bits,
gives each value its bits, and the log means that every entry holds in it.

Where calls and private inputs live is lowering's business: `assemble` replays the log through
the circuit builder, which places each call in its chip's region and each private input in the
first call input that takes it whole, and publishes the values the program returns as public.
-/

namespace Arithmetization

/-- A variable: committed vector `id` of call `call`, private input `id`, or public value `id`.
A public value is one of the values the circuit makes public (`assemble`'s `publics`), by its
position among them, so a program reads a public input as the public value it is. -/
inductive Var where
  | call (call id : Nat)
  | privateInput (id : Nat)
  | publicValue (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A value of up to 64 bits over variables. -/
abbrev Term := Linear Var

/-- A value of `w` bits. -/
structure Value (w : Nat) where
  term     : Term
  width_eq : term.width = w

/-- The constant `value`, reduced to `w` bits. -/
def Value.constant (w value : Nat) : Value w := ⟨⟨w, [], value % 2 ^ w⟩, rfl⟩

/-- All `w` bits of variable `v`. -/
def Value.whole (w : Nat) (v : Var) : Value w := ⟨.whole w v, rfl⟩

instance (w : Nat) : Inhabited (Value w) := ⟨Value.constant w 0⟩

/-- Public value `id`, of `w` bits: a public input, when the circuit makes it public as itself
at position `id`. -/
def publicValue (w id : Nat) : Value w := Value.whole w (.publicValue id)

/-- Placement `p` restricted to rows `low` to `low + width - 1`, moved down to start at row 0,
or none if it places nothing there. -/
def Placement.slice {S : Type} (p : Placement S) (low width : Nat) : Option (Placement S) :=
  let start := max p.destinationLow low
  let stop := min (p.destinationLow + p.length) (low + width)
  if start < stop then
    some ⟨p.source, p.sourceLow + (start - p.destinationLow), start - low, stop - start⟩
  else none

/-- Bits `low` to `low + width - 1` of `v`. -/
def Value.slice {w : Nat} (v : Value w) (low width : Nat) : Value width :=
  ⟨⟨width, v.term.terms.filterMap (·.slice low width), (v.term.constant / 2 ^ low) % 2 ^ width⟩,
    rfl⟩

/-- The bitwise XOR of two values: the XOR of their placements and constants. -/
def Value.xor {w : Nat} (a b : Value w) : Value w :=
  ⟨⟨w, a.term.terms ++ b.term.terms, a.term.constant ^^^ b.term.constant⟩, rfl⟩

/-- Bit 0 of `bit` at each of `w` rows: one one-bit placement per row for each placement of
bit 0. -/
def Value.broadcast (bit : Value 1) (w : Nat) : Value w :=
  ⟨⟨w, bit.term.terms.flatMap (fun p =>
      if p.destinationLow = 0 ∧ 0 < p.length then
        (List.range w).map fun row => ⟨p.source, p.sourceLow, row, 1⟩
      else []),
    if bit.term.constant.testBit 0 then 2 ^ w - 1 else 0⟩, rfl⟩

/-- Values for segments: for each, one value of its width per committed vector. -/
def Values : List Segment → Type
  | [] => Unit
  | g :: gs => Vector (Value g.width) g.count × Values gs

/-- The values' terms, in order. -/
def Values.terms : {segments : List Segment} → Values segments → List Term
  | [], () => []
  | _ :: _, (xs, rest) => xs.toList.map (·.term) ++ rest.terms

/-- The vectors of segments in call `call`, as values. -/
def Values.of : (segments : List Segment) → (call : Nat) → Values segments
  | [], _ => ()
  | g :: gs, call =>
    (Vector.ofFn fun k => Value.whole g.width (.call call g.ids[k]), Values.of gs call)

/-- An environment: the bits of each variable. -/
abbrev Env := Var → Bits

/-- The `w`-bit word a value holds. -/
abbrev wordOf {w : Nat} (env : Env) (v : Value w) : BitVec w := toWord w (v.term.eval env)

/-- The words of a vector of values. -/
abbrev wordsOf {w n : Nat} (env : Env) (v : Vector (Value w) n) : Vector (BitVec w) n :=
  Vector.ofFn fun k => wordOf env v[k]

/-- What computes a private input that a program's chips check but nothing gives: bits `low` on of
what hint `op` computes from `arguments`, each a number in limbs, least significant first. A limb
is a value of the program made before the input. Only witness generation reads it. -/
structure HintSource where
  op : HintOp
  arguments : List (List Term)
  low : Nat

/-- An entry of a log. -/
inductive Entry where
  /-- Private input `id`, of `width` bits, which `source` computes if there is one. A private
  input is free whatever its source: the source says how an honest prover fills it. -/
  | privateInput (id width : Nat) (source : Option HintSource := none)
  /-- Call `call`, of chip `chip`, with `inputs`. -/
  | call (chip : TypedChip) (call : Nat) (inputs : Values chip.interface.inputs)
  /-- An assertion that `value` is zero. -/
  | assertZero (value : Term)
  /-- A run of composite chip `name`, which wrote `entries`. -/
  | composite (name : String) (entries : List Entry)

/-- How many calls and private inputs a program has made. -/
structure Counters where
  calls         : Nat := 0
  privateInputs : Nat := 0

/-- A circuit program: from the counters, its result, the counters after it, and its log. -/
def CircuitM (α : Type) : Type := Counters → α × Counters × List Entry

instance : Monad CircuitM where
  pure a := fun c => (a, c, [])
  bind m f := fun c =>
    let r := m c
    let q := f r.1 r.2.1
    (q.1, q.2.1, r.2.2 ++ q.2.2)

/-- A private input of `w` bits. -/
def privateInput (w : Nat) : CircuitM (Value w) := fun c =>
  (Value.whole w (.privateInput c.privateInputs), { c with privateInputs := c.privateInputs + 1 },
    [.privateInput c.privateInputs w])

/-- A private input of `w` bits that a hint computes: bits `low` on of what `op` computes from
`arguments`. To the program it is a private input like any other, which chips must check. -/
def hintedInput (w : Nat) (op : HintOp) (arguments : List (List Term)) (low : Nat) :
    CircuitM (Value w) := fun c =>
  (Value.whole w (.privateInput c.privateInputs), { c with privateInputs := c.privateInputs + 1 },
    [.privateInput c.privateInputs w (some ⟨op, arguments, low⟩)])

/-- `n` private inputs of `w` bits. -/
def privateInputs (n w : Nat) : CircuitM (Vector (Value w) n) :=
  Vector.ofFnM fun _ => privateInput w

/-- A call of chip `T` with `inputs`. Returns its outputs. -/
def callTyped (T : TypedChip) (inputs : Values T.interface.inputs) :
    CircuitM (Values T.interface.outputs) := fun c =>
  (Values.of T.interface.outputs c.calls, { c with calls := c.calls + 1 },
    [.call T c.calls inputs])

/-- Asserts that `value` is zero. -/
def assertValueZero {w : Nat} (value : Value w) : CircuitM Unit := fun c =>
  ((), c, [.assertZero value.term])

/-- Runs `body` as composite chip `name`. -/
def composite {α : Type} (name : String) (body : CircuitM α) : CircuitM α := fun c =>
  let r := body c
  (r.1, r.2.1, [.composite name r.2.2])

/-! ## Assembling a circuit -/

/-- Where each call so far lives: its region and invocation. -/
abbrev Homes := Array (Nat × Nat)

/-- A variable as an origin of the circuit builder, with calls placed as `homes` says. -/
def Homes.origin (homes : Homes) : Var → Origin
  | Var.call k id =>
    let home := homes.getD k (0, 0)
    .invocation ⟨home.1, home.2, id⟩
  | Var.privateInput id => .privateInput id
  | Var.publicValue id => .publicValue id

/-- `t` reads only calls before `calls` and private inputs before `privateInputs`. A public
value is there from the start; that it exists, the circuit checks (`CircuitBuilder.Fits`). -/
def Term.Reads (calls privateInputs : Nat) (t : Term) : Bool :=
  t.terms.all fun p => match p.source with
    | Var.call k _ => k < calls
    | Var.privateInput id => id < privateInputs
    | Var.publicValue _ => true

mutual
/-- The counters after `e`, from `c`, if it numbers its calls and private inputs as they come
and reads only those before it, and asserts only values of at most 64 bits. -/
def Entry.numbered (c : Counters) : Entry → Option Counters
  | .privateInput id _ _ =>
    if id = c.privateInputs then some { c with privateInputs := id + 1 } else none
  | .call _ k inputs =>
    if k = c.calls ∧ inputs.terms.all (·.Reads c.calls c.privateInputs) then
      some { c with calls := k + 1 }
    else none
  | .assertZero value =>
    if value.width ≤ 64 ∧ value.Reads c.calls c.privateInputs then some c else none
  | .composite _ entries => Entry.numberedAll c entries

/-- `Entry.numbered`, over a list. -/
def Entry.numberedAll (c : Counters) : List Entry → Option Counters
  | [] => some c
  | e :: es => (e.numbered c).bind fun c' => Entry.numberedAll c' es
end

mutual
/-- The terms entry `e` reads: its calls' inputs and its assertions. -/
def Entry.terms : Entry → List Term
  | .privateInput .. => []
  | .call _ _ inputs => inputs.terms
  | .assertZero value => [value]
  | .composite _ entries => Entry.termsAll entries

/-- `Entry.terms`, over a list. -/
def Entry.termsAll : List Entry → List Term
  | [] => []
  | e :: es => e.terms ++ Entry.termsAll es
end

/-- `t` reads only public values that are public inputs: each made public as itself, at its
position among `publics`. -/
def Term.ReadsPublicInputs (publics : List Term) (t : Term) : Bool :=
  t.terms.all fun p => match p.source with
    | Var.publicValue j => match publics[j]? with
      | some u => u == Linear.whole u.width (.publicValue j)
      | none => false
    | _ => true

/-- The call of `T`, with `inputs`, placed in its region. Returns its region and invocation. -/
def replayCall (T : TypedChip) (inputs : List LinearExpression) : AssemblyM
    (Nat × Nat) := do
  let region ← regionOf T
  let invocation := ((← get).regions.getD region default).invocations
  let _ ← Internal.callRegion region inputs
  return (region, invocation)

mutual
/-- `e`'s calls and private inputs, made in the circuit builder, after calls placed as `homes`
says. Returns where every call so far lives. -/
def Entry.replay (homes : Homes) : Entry → AssemblyM Homes
  | .privateInput _ width _ => do
    let _ ← Internal.privateInput width
    pure homes
  | .call T _ inputs => do
    let home ← replayCall T (inputs.terms.map (·.map homes.origin))
    pure (homes.push home)
  | .assertZero value => do
    Internal.assertValueZero (value.map homes.origin)
    pure homes
  | .composite _ entries => Entry.replayAll homes entries

/-- `Entry.replay`, over a list. -/
def Entry.replayAll (homes : Homes) : List Entry → AssemblyM Homes
  | [] => pure homes
  | e :: es => e.replay homes >>= fun homes => Entry.replayAll homes es
end

/-- Makes each of `publics` public, in order, with calls placed as `homes` says. -/
def publishAll (homes : Homes) : List Term → AssemblyM Unit
  | [] => pure ()
  | t :: ts => do
    Internal.publish (t.map homes.origin)
    publishAll homes ts

/-- The log replayed, then the public values made public. Returns where each call lives. -/
def replayProgram (log : List Entry) (publics : List Term) : AssemblyM Homes :=
  Entry.replayAll #[] log >>= fun homes => publishAll homes publics >>= fun _ => pure homes

/-- The circuit builder's circuit for program `program`, whose public values are `publics` of
its result, in order, and where each call lives. -/
def assembled {α : Type} (program : CircuitM α) (publics : α → List Term) :
    CircuitBuilder × Homes :=
  let r := program {}
  let q := (replayProgram r.2.2 (publics r.1)).run {}
  (q.2, q.1)

/-- The bits of each variable in circuit `F` under assignment `a`, with calls placed as `H`
says. -/
def envOf (F : CircuitBuilder) (a : Assignment) (H : Homes) : Env := fun v => F.val a (H.origin v)

/-- What is wrong with program `program`'s log, beside what the circuit finds: a call or
private input out of order, a value read before it is made, a public value wider than 64 bits or
read before it is made, and a value that reads a public value other than a public input. -/
def logErrors {α : Type} (program : CircuitM α) (publics : α → List Term) : List String :=
  let r := program {}
  match Entry.numberedAll {} r.2.2 with
  | none => ["the log numbers a call or private input out of order, or reads one before it"]
  | some c =>
    if (publics r.1).all fun t => t.width ≤ 64 && t.Reads c.calls c.privateInputs then
      if (Entry.termsAll r.2.2 ++ publics r.1).all (·.ReadsPublicInputs (publics r.1)) then []
      else ["a value reads a public value that is not a public input"]
    else ["a public value is wider than 64 bits, or reads what does not exist"]

/-- The circuit of program `program`, whose public values are `publics` of its result. Beside
the circuit's errors, its log's, and, for a circuit with no other error, a copy constraint that
reads past a vector's width (`Circuit.PlacementsFit`), which completeness needs. The circuit's fit
checks should rule that out, but that is not proved, so it is checked here. -/
def assemble {α : Type} (program : CircuitM α) (publics : α → List Term) : Circuit :=
  let c := (assembled program publics).1.finish
  { c with errors := logErrors program publics ++
      ((if c.errors.isEmpty && !c.PlacementsFit then
          ["a copy constraint reads past a vector's width"] else []) ++ c.errors) }

/-- `assemble`, running the program once: `assembled` and `logErrors` each run it, and a program
is a function, which runs anew at each use. Compiled code runs this in place of `assemble`
(`assemble_eq_assembleOnce`). -/
def assembleOnce {α : Type} (program : CircuitM α) (publics : α → List Term) : Circuit :=
  let r := program {}
  let c := ((replayProgram r.2.2 (publics r.1)).run {}).2.finish
  let logErrors :=
    match Entry.numberedAll {} r.2.2 with
    | none => ["the log numbers a call or private input out of order, or reads one before it"]
    | some n =>
      if (publics r.1).all fun t => t.width ≤ 64 && t.Reads n.calls n.privateInputs then
        if (Entry.termsAll r.2.2 ++ publics r.1).all (·.ReadsPublicInputs (publics r.1)) then []
        else ["a value reads a public value that is not a public input"]
      else ["a public value is wider than 64 bits, or reads what does not exist"]
  { c with errors := logErrors ++
      ((if c.errors.isEmpty && !c.PlacementsFit then
          ["a copy constraint reads past a vector's width"] else []) ++ c.errors) }

@[csimp] theorem assemble_eq_assembleOnce : @assemble = @assembleOnce := by
  funext α program publics
  rfl

/-- The bits of each variable, in the circuit `program` assembles, under assignment `e`. -/
def assembledVal {α : Type} (program : CircuitM α) (publics : α → List Term) (e : Assignment) :
    Env :=
  envOf (assembled program publics).1 e (assembled program publics).2

end Arithmetization
