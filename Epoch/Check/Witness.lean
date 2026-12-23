import Epoch.Arithmetization.Encoding
import Std.Data.HashMap

/-!
# Computing a witness, compiled

The honest witness of a log, computed in the order the log was written: each committed vector
from its source, each stored value from what it stores, each call's inputs from its arguments.
This is a compiled program for the export tool; it is not what completeness is proved of
(`Entry.fillAll`), which the tests and the check programs' small cases run and compare it with
(`agreedWords`).
-/

namespace Check.Witness

open Arithmetization

/-- The values computed so far, by frame and committed vector, and the private inputs left. -/
structure State where
  /-- Each committed vector's value. -/
  values   : Std.HashMap (Nat × Nat) Nat := {}
  /-- The private inputs not yet taken. -/
  privates : List Nat
  /-- Whether a private input was asked for when none was left. -/
  short    : Bool := false

/-- Takes the next private input; zero, with `short` set, if none is left. -/
def State.take (s : State) : Nat × State :=
  match s.privates with
  | value :: rest => (value, { s with privates := rest })
  | [] => (0, { s with short := true })

/-- The state a circuit's generation starts from: its own first vectors hold the public words. -/
def State.start (publics : Array Nat) (privates : List Nat) : State :=
  { values := publics.zipIdx.foldl (fun m (word, j) => m.insert (0, j) word) {}, privates }

/-- The value of `t`, read in a program at frame `base`. -/
def eval (s : State) (base : Nat) (t : Term) : Nat :=
  t.terms.foldl (fun acc p =>
    let source := match p.source with
      | .vec frame id => s.values.getD (base + frame, id) 0
    acc ^^^ (((source >>> p.sourceLow) % 2 ^ p.length) <<< p.destinationLow)) t.constant

/-- Gives each input of the chip called at frame `frame` that is its own argument the next
private input. -/
def bindOwnInputs (base frame : Nat) (s : State) : Nat → List Nat → List Term → State
  | first, width :: widths, arg :: args =>
    let s :=
      if isOwnInput arg frame first width then
        let (value, s) := s.take
        { s with values := s.values.insert (base + frame, first) (value % 2 ^ width) }
      else s
    bindOwnInputs base frame s (first + 1) widths args
  | _, _, _ => s

/-- What each other input of the chip called at frame `frame` is bound to: what its argument in
`args` holds in `s`, the values before the call, as `Entry.fill` does. They are computed before
any is bound, so that the values are not read while they are written, which would copy them
at every call. -/
def inputValues (base frame : Nat) (s : State) : Nat → List Nat → List Term → List (Nat × Nat)
  | first, width :: widths, arg :: args =>
    let rest := inputValues base frame s (first + 1) widths args
    if isOwnInput arg frame first width then rest
    else (first, eval s base arg % 2 ^ width) :: rest
  | _, _, _ => []

/-- Whether an argument of the chip called at frame `frame` that is not its own input reads one
of the chip's inputs. -/
def argsReadInputs (frame : Nat) : Nat → List Nat → List Term → Bool
  | first, width :: widths, arg :: args =>
    (!isOwnInput arg frame first width &&
      arg.terms.any fun p => match p.source with
        | .vec f _ => f == frame) || argsReadInputs frame (first + 1) widths args
  | _, _, _ => false

mutual
/-- Whether a call in entry `e` has an argument, not its own input, that reads one of its
chip's inputs. Witness generation reads every such argument in the values before the call
(`Entry.fill`), where the chip's inputs are not yet bound, so it does not support such a call. -/
def entryReadsInputs : Entry → Bool
  | .call _ inputs _ body frame args => argsReadInputs frame 0 inputs args || readsInputs body
  | _ => false

/-- `entryReadsInputs`, of any entry of a log. -/
def readsInputs : List Entry → Bool
  | [] => false
  | e :: es => entryReadsInputs e || readsInputs es
end

mutual
/-- Computes what entry `e` commits, in a program at frame `base`. -/
def entry (base : Nat) (s : State) : Entry → State
  | .commit id width source =>
    let value (t : Term) := eval s base t % 2 ^ width
    let set (v : Nat) (s : State) := { s with values := s.values.insert (base, id) (v % 2 ^ width) }
    match source with
    | .free => let (value, s) := s.take; set value s
    | .and x y => set (value x &&& value y) s
    | .sum x y mask => set ((value x + value y) ^^^ (mask.map value).getD 0) s
    | .value x => set (value x) s
    | .mux bit x y => set (if eval s base bit % 2 == 1 then value y else value x) s
  | .store id width value =>
    { s with values := s.values.insert (base, id) (eval s base value % 2 ^ width) }
  | .call _ inputs _ body frame args =>
    let bound := inputValues base frame s 0 inputs args
    let s := bindOwnInputs base frame s 0 inputs args
    entries (base + frame)
      (bound.foldl (fun s (id, v) => { s with values := s.values.insert (base + frame, id) v }) s)
      body
  | _ => s

/-- `entry`, over a list. -/
def entries (base : Nat) (s : State) : List Entry → State
  | [] => s
  | e :: es => entries base (entry base s e) es
end

/-- `words`, with bit `i` of committed vector `id` of frame `frame` set where `bits i` is. -/
def setVector (T : Tables) (C : R1CS.ChipSystem) (words : Array UInt64) (frame id : Nat)
    (bits : Nat → Bool) : Array UInt64 := Id.run do
  let some (column, width) := T.vector? frame id | return words
  let some reg := C.regions[T.region.getD frame 0]? | return words
  let first := 64 * (reg.wordBase + T.invocation.getD frame 0 * reg.chip.numWords) + column
  let mut words := words
  for i in [0:width] do
    if bits i then
      let bit := first + i
      words := words.modify (bit / 64) (· ||| (1 <<< (bit % 64).toUInt64))
  return words

/-- The witness words of system `C` of `circuit`, by the exporter's generator, from the public
words and the private inputs in the order the program takes them; `none` if the private inputs
are not exactly those the circuit takes, or a call's argument reads its chip's inputs. -/
def words (circuit : Circuit) (C : R1CS.ChipSystem) (publics : Array Nat) (privates : List Nat) :
    Option (Array UInt64) := do
  if readsInputs circuit.log then none
  let s := entries 0 (State.start publics privates) circuit.log
  if s.short || !s.privates.isEmpty then none
  let T := circuit.tables
  let mut words : Array UInt64 := Array.replicate (2 ^ C.wordLog) 0
  for ((frame, id), value) in s.values.toList do
    words := setVector T C words frame id value.testBit
  return words

/-- The witness words of system `C` of `circuit`, by the generator completeness is proved of
(`Entry.fillAll`), from the public input and the private inputs `ps`; `none` if private inputs
are left over. Only the layout in words is this program's own. -/
def filledWords (circuit : Circuit) (C : R1CS.ChipSystem) (pub : R1CS.PublicInput C.publicWords)
    (ps : List Bits) : Option (Array UInt64) := do
  let filled := Entry.fillAll (startEnv pub) ps circuit.log
  if !filled.2.isEmpty then none
  let T := circuit.tables
  let mut words : Array UInt64 := Array.replicate (2 ^ C.wordLog) 0
  for frame in [0:T.region.size] do
    for id in [0:T.vectors frame] do
      words := setVector T C words frame id (filled.1 (.vec frame id))
  return words

/-- The witness words by the generator completeness is proved of, checked to be those of the
exporter's generator on the same inputs, given as numbers in `privates`. With `whole`, also
checked to be the witness the theorems name, `Circuit.generate`, word by word: that is slow, so
for small circuits only. -/
def agreedWords (circuit : Circuit) (C : R1CS.ChipSystem) (pub : R1CS.PublicInput C.publicWords)
    (ps : List Bits) (privates : List Nat) (whole : Bool := false) :
    Except String (Array UInt64) := do
  if readsInputs circuit.log then
    throw "a call's argument reads its chip's inputs, which witness generation does not support"
  let some filled := filledWords circuit C pub ps
    | throw "private inputs are left over"
  let publics := (List.ofFn fun j => (pub j).toNat).toArray
  let some exported := words circuit C publics privates
    | throw "the private inputs are not those the exporter's generator takes"
  if filled != exported then throw "the two witness generators disagree"
  if whole then
    let W := circuit.generate C pub ps
    for h : i in [0:2 ^ C.wordLog] do
      if (W ⟨i, h.2.1⟩).toNat != (filled.getD i 0).toNat then
        throw s!"word {i} is not that of the witness the theorem names"
  return filled

end Check.Witness
