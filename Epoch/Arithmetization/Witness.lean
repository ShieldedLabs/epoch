import Epoch.Arithmetization.Lowering

/-!
# Witness generation

A witness for a statement, from the values of its private inputs: each invocation's committed
vectors, computed by its chip's witness sources in the order the invocations were made, and
then placed in the witness words where the layout puts them, as `vectorBits` reads them back.

Generation works on machine words, one `UInt64` per vector, and nothing here is proved. A
generated witness is checked against the chip system (`R1CS.System.check`), and soundness holds
for every witness, so generation affects only whether a statement can be proved.
-/

namespace Arithmetization.Witness

/-- The low `w` bits set. -/
def mask (w : Nat) : UInt64 :=
  if 64 ≤ w then 0xFFFFFFFFFFFFFFFF else (1 <<< w.toUInt64) - 1

/-- `x` shifted up by `n`, zero from 64 places on. -/
def shiftUp (x : UInt64) (n : Nat) : UInt64 := if n < 64 then x <<< n.toUInt64 else 0

/-- `x` shifted down by `n`, zero from 64 places on. -/
def shiftDown (x : UInt64) (n : Nat) : UInt64 := if n < 64 then x >>> n.toUInt64 else 0

/-- The value of an operation of width `w`, other than reading a committed vector, from the
values of the expressions before it. -/
def evalOp (w : Nat) (values : Array UInt64) : Op → UInt64
  | .committed _ => 0
  | .constant c => c.toUInt64 &&& mask w
  | .xor a b => values[a]! ^^^ values[b]!
  | .rotateRight x n =>
    let n := if w = 0 then 0 else n % w
    (shiftDown values[x]! n ||| shiftUp values[x]! (w - n)) &&& mask w
  | .shiftLeft x n => shiftUp values[x]! n &&& mask w
  | .broadcast x => if values[x]! &&& 1 = 1 then mask w else 0
  | .slice x low => shiftDown values[x]! low &&& mask w

/-- The committed vectors of one invocation of `chip`, input `id` holding `input id`: the
expressions are evaluated in order, and each committed vector is computed from its source when
its expression is reached. -/
def chip (c : Chip) (input : Nat → UInt64) : Except String (Array UInt64) := do
  let sources := c.witnessSources.toArray
  let mut values : Array UInt64 := #[]
  let mut committed : Array UInt64 := Array.replicate c.committedWidths.length 0
  for e in c.expressions do
    let w := e.width
    let value ← match e.op with
      | .committed id =>
        match sources[id]? with
        | some .input => pure (input id &&& mask w)
        | some (.and x y) => pure (values[x]! &&& values[y]!)
        | some (.sum x y none) => pure ((values[x]! + values[y]!) &&& mask w)
        | some (.sum x y (some m)) => pure (((values[x]! + values[y]!) &&& mask w) ^^^ values[m]!)
        | some (.expression x) => pure values[x]!
        | none => throw s!"committed vector {id} has no witness source"
      | op => pure (evalOp w values op)
    if let .committed id := e.op then committed := committed.set! id value
    values := values.push value
  return committed

/-- The value of linear expression `e`, from the bits of its origins. -/
def linear (origin : Origin → Except String UInt64) (e : LinearExpression) :
    Except String UInt64 := do
  let mut value := e.constant.toUInt64
  for p in e.terms do
    let source ← origin p.source
    value := value ^^^ shiftUp (shiftDown source p.sourceLow &&& mask p.length) p.destinationLow
  return value &&& mask e.width

/-- A witness for the statement `s` builds, lowered to `C`, with private input `id` holding
`privates id`: the witness words, and the public values. -/
def generate (s : StatementBuilder) (C : R1CS.ChipSystem) (privates : Nat → UInt64) :
    Except String (Array UInt64 × Array UInt64) := do
  -- Each invocation's committed vectors, by region and invocation.
  let mut vectors : Array (Array (Array UInt64)) :=
    s.regions.map fun r => Array.replicate r.invocations #[]
  for (r, inv) in s.invocationOrder do
    let region := s.regions[r]!
    let numInputs := region.chip.inputs.length
    let current := vectors
    let origin : Origin → Except String UInt64
      | .invocation v =>
        match (current[v.region]?.bind (·[v.invocation]?)).bind (·[v.committed]?) with
        | some x => pure x
        | none => throw s!"invocation vector {v.region}/{v.invocation}/{v.committed} is read \
            before it is computed"
      | .privateInput id => pure (privates id)
      | .publicValue id => throw s!"public value {id} is read by a call"
    let mut inputs : Array (Nat × UInt64) := #[]
    for (named, k) in region.chip.inputs.zipIdx do
      let value ← match region.inputSources[inv * numInputs + k]? with
        | some (.privateInput id) => pure (privates id)
        | some (.expression e) => linear origin e
        | none => throw s!"invocation {r}/{inv} has no source for input {named.name}"
      inputs := inputs.push (named.id, value)
    let committed ← chip region.chip fun id =>
      ((inputs.find? (·.1 == id)).map (·.2)).getD 0
    vectors := vectors.modify r fun invs => invs.set! inv committed
  -- The public values.
  let final := vectors
  let origin : Origin → Except String UInt64
    | .invocation v => pure (((final[v.region]?.bind (·[v.invocation]?)).bind
        (·[v.committed]?)).getD 0)
    | .privateInput id => pure (privates id)
    | .publicValue id => throw s!"public value {id} is read by a public value"
  let mut publics : Array UInt64 := Array.replicate s.publicWidths.size 0
  for (id, e) in s.publicOutputs do
    publics := publics.set! id (← linear origin e)
  -- The words, each vector at its columns in its invocation's words.
  let mut words : Array UInt64 := Array.replicate (2 ^ C.wordLog) 0
  for h : r in [0:C.regions.size] do
    let placed := C.regions[r]'(Membership.get_elem_helper h rfl)
    let c := (s.regions[r]!).chip
    for inv in [0:placed.invocations] do
      let base := placed.wordBase + inv * placed.chip.numWords
      let committed := (vectors[r]!)[inv]!
      for (width, id) in c.committedWidths.zipIdx do
        let value := committed[id]!
        for bit in [0:width] do
          if shiftDown value bit &&& 1 = 1 then
            let column := c.column id + bit
            let word := base + column / 64
            words := words.set! word (words[word]! ||| shiftUp 1 (column % 64))
  return (words, publics)

end Arithmetization.Witness
