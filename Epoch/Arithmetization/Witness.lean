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

/-- The value at position `x` of `values`, which must already be computed. -/
def read (values : Array UInt64) (x : Nat) : Except String UInt64 :=
  match values[x]? with
  | some v => pure v
  | none => throw s!"expression {x} is read before it is computed"

/-- The committed vectors of one invocation of `chip`, input `id` holding `input id`: the
expressions are evaluated in order, and each committed vector is computed from its source when
its expression is reached. -/
def chip (c : Chip) (input : Nat → Except String UInt64) : Except String (Array UInt64) := do
  let sources := c.witnessSources.toArray
  let mut values : Array UInt64 := #[]
  let mut committed : Array UInt64 := Array.replicate c.committedWidths.length 0
  for e in c.expressions do
    let w := e.width
    if 64 < w then throw s!"an expression has width {w}, more than a word"
    let value ← match e.op with
      | .committed id =>
        match sources[id]? with
        | some .input => do pure ((← input id) &&& mask w)
        | some (.and x y) => do pure ((← read values x) &&& (← read values y))
        | some (.sum x y mask?) => do
          let sum := ((← read values x) + (← read values y)) &&& mask w
          match mask? with
          | some m => pure (sum ^^^ (← read values m))
          | none => pure sum
        | some (.expression x) => read values x
        | none => throw s!"committed vector {id} has no witness source"
      | .xor a b => do let _ ← read values a; let _ ← read values b; pure (evalOp w values e.op)
      | .rotateRight x _ | .shiftLeft x _ | .broadcast x => do
        let _ ← read values x; pure (evalOp w values e.op)
      | .constant _ => pure (evalOp w values e.op)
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

/-- Invocation vector `v` among the computed `vectors`. -/
def vector (vectors : Array (Array (Array UInt64))) (v : InvocationVector) :
    Except String UInt64 :=
  match (vectors[v.region]?.bind (·[v.invocation]?)).bind (·[v.committed]?) with
  | some x => pure x
  | none => throw s!"invocation vector {v.region}/{v.invocation}/{v.committed} is read before \
      it is computed"

/-- A witness for the statement `s` builds, lowered to `C`, with private input `id` holding
`privates id`: the witness words, and the public values. `C` lists the regions of `s`, in the
same order, as lowering gives it. -/
def generate (s : StatementBuilder) (C : R1CS.ChipSystem) (privates : Nat → Option UInt64) :
    Except String (Array UInt64 × Array UInt64) := do
  if C.regions.size != s.regions.size then throw "the system has other regions than the statement"
  let private? (id : Nat) : Except String UInt64 :=
    match privates id with
    | some x => pure x
    | none => throw s!"private input {id} has no value"
  -- Each invocation's committed vectors, by region and invocation.
  let mut vectors : Array (Array (Array UInt64)) :=
    s.regions.map fun r => Array.replicate r.invocations #[]
  for (r, inv) in s.invocationOrder do
    let region := s.regions[r]!
    let numInputs := region.chip.inputs.length
    let current := vectors
    let origin : Origin → Except String UInt64
      | .invocation v => vector current v
      | .privateInput id => private? id
      | .publicValue id => throw s!"public value {id} is read by a call"
    let mut inputs : Array (Nat × UInt64) := #[]
    for (named, k) in region.chip.inputs.zipIdx do
      let value ← match region.inputSources[inv * numInputs + k]? with
        | some (.privateInput id) => private? id
        | some (.expression e) => linear origin e
        | none => throw s!"invocation {r}/{inv} has no source for input {named.name}"
      inputs := inputs.push (named.id, value)
    let committed ← chip region.chip fun id =>
      match inputs.find? (·.1 == id) with
      | some (_, x) => pure x
      | none => throw s!"committed vector {id} is an input with no value"
    vectors := vectors.modify r fun invs => invs.set! inv committed
  -- The public values.
  let final := vectors
  let origin : Origin → Except String UInt64
    | .invocation v => vector final v
    | .privateInput id => private? id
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
      for (width, id) in c.committedWidths.zipIdx do
        let value ← vector vectors ⟨r, inv, id⟩
        for bit in [0:width] do
          if shiftDown value bit &&& 1 = 1 then
            let column := c.column id + bit
            let word := base + column / 64
            words := words.set! word (words[word]! ||| shiftUp 1 (column % 64))
  return (words, publics)

end Arithmetization.Witness
