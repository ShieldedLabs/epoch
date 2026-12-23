import Epoch.Check.Cases
import Epoch.Check.Transaction
import Epoch.Check.Witness
import Epoch.Arithmetization.Exported
import Epoch.Examples.ValueBalance
import Epoch.Proofs.R1CS

/-!
# Export a compiled circuit

`lake exe export-circuit merkle DIR N` compiles the Merkle path example of depth `N` and writes,
with an honest witness (`DIR/merkle.wit`), two files:

- `DIR/merkle.vk`, its verifying key: the constraints and nothing else. `VK.readSystem` says
  what it means, and `lake exe check-vk` checks that it is the circuit's.
- `DIR/merkle.pk`, what the prover needs beyond it: the witness program, the tree of calls and
  the chips' names. No theorem is about it, and soundness rests on it until the reference
  reads the two files: their verifier takes one file packed from both, and a crafted one can
  change the constraints packed. `reference-constraints` and the packed file's committed
  digest are what catch that (`Epoch/TRUST.md`, step 4).

The fields are those of the flat `IWK1` kernel format of ShieldedLabs/epoch-joinsplit, encoded as
there, so that its kernels can be run on a circuit this builder emits. `export-circuit chains
DIR` writes the chains example, `balance DIR N` the value balance, and
`transaction-without-spend-authority DIR N` the transaction of `N` Actions, 2, 4, 8 or 16, which
has no signature: it says so each time. `writeCircuit` writes any
circuit; the circuits measured against the reference, which have no theorem, are outside
the library (`Bench/Circuits.lean`, `lake exe export-bench`).

`tools/reference-witness` runs their witness generator on what is written and compares its
witness with ours, and `tools/reference-prove` proves and verifies it with their prover. How a chip system maps to their kernel:
- Words. Their word 0 holds the constant one at bit 0 and their public words follow it. Our
  witness follows from word `offset`, a multiple of our largest invocation, so every region keeps
  its alignment.
- Chips. One chip definition and one group per region.
- Witness. Each chip's program in their steps, its calls and the tree of invocations, so that
  their generator computes our witness from the public words and `DIR/NAME.priv`, the private
  inputs as the bytes it takes. The public words are the circuit's own first vectors, as their
  generator has them: it copies them over the start of the root's frame. What their steps
  cannot say is reported.
- Rows. Our gate `g` is their packet `g`; a lane's form is the pins of its references,
  `64 * word + bit + 1`, with pin 0 (the unit) first when its constant is set.
- Copies. Each check is one port: its constant is the port's mask, and its bits are grouped into
  runs of consecutive bits of one word at consecutive lanes.
-/

open Arithmetization R1CS

namespace Check.Export

/-! ## Bytes -/

/-- Appends byte `v`. -/
def putU8 (b : ByteArray) (v : Nat) : ByteArray := b.push v.toUInt8

/-- Appends `v` as 4 little-endian bytes. -/
def putU32 (b : ByteArray) (v : Nat) : ByteArray :=
  b |>.push (v % 256).toUInt8 |>.push (v / 2 ^ 8 % 256).toUInt8
    |>.push (v / 2 ^ 16 % 256).toUInt8 |>.push (v / 2 ^ 24 % 256).toUInt8

/-- Appends `v` as 8 little-endian bytes. -/
def putU64 (b : ByteArray) (v : Nat) : ByteArray := putU32 (putU32 b (v % 2 ^ 32)) (v / 2 ^ 32)

/-- Appends `s`, with its length first. -/
def putString (b : ByteArray) (s : String) : ByteArray := putU32 b s.utf8ByteSize ++ s.toUTF8

/-- Appends `xs`, with their number first. -/
def putU32s (b : ByteArray) (xs : Array Nat) : ByteArray := xs.foldl putU32 (putU32 b xs.size)

/-! ## The kernel -/

/-- `cols` sorted, with each value that occurs twice dropped twice: a set under XOR. -/
def cancelPairs (cols : Array Nat) : Array Nat :=
  (cols.qsort (· < ·)).foldl (fun out v => if out.back? == some v then out.pop else out.push v) #[]

/-- The pins of lane `k` of `op`: the unit first if its constant is set, then one per
reference. -/
def lanePins {n : Nat} (op : LocalOperand n) (k : Lane) : Array Nat :=
  let refs := cancelPairs ((op.lanes k).map fun r => 64 * r.word.val + r.bit.val + 1)
  if op.const.getLsbD k.val then #[0] ++ refs else refs

/-- One side of `chip` as their matrix: row offsets, then pins. -/
def putSide (b : ByteArray) (chip : R1CS.Chip) (side : Side) : ByteArray := Id.run do
  let mut offsets : Array Nat := #[0]
  let mut pins : Array Nat := #[]
  for g in List.finRange chip.numGates do
    let op := chip.operand side g
    for k in List.finRange 64 do
      pins := pins ++ lanePins op k
      offsets := offsets.push pins.size
  return putU32s (putU32s b offsets) pins

/-- The runs of a port: bits `(lane, word, bit)`, pairs cancelled, grouped into runs of
consecutive bits of one word at consecutive lanes, as (word, source bit, lane, length). -/
def runsOf (bits : Array (Nat × Nat × Nat)) : Array (Nat × Nat × Nat × Nat) := Id.run do
  let key := fun (t : Nat × Nat × Nat) => (t.2.1 * 128 + (t.1 + 64 - t.2.2)) * 64 + t.2.2
  let mut runs : Array (Nat × Nat × Nat × Nat) := #[]
  for k in cancelPairs (bits.map key) do
    let bit := k % 64
    let word := k / 64 / 128
    let lane := k / 64 % 128 + bit - 64
    match runs.back? with
    | some (w, s, l, n) =>
      if w == word && s + n == bit && l + n == lane then runs := runs.pop.push (w, s, l, n + 1)
      else runs := runs.push (word, bit, lane, 1)
    | none => runs := runs.push (word, bit, lane, 1)
  return runs

/-! ## The witness program

Each chip's program in their steps, so that their generator computes our witness. A pin is a
column of the chip plus one; pin 0 is the unit. -/

/-- Appends bus `bus`: its forms, each a list of pins, with their number first. -/
def putBus (b : ByteArray) (bus : Array (Array Nat)) : ByteArray :=
  bus.foldl putU32s (putU32 b bus.size)

/-- The pins of bit `row` of `t`, a term of the chip's own frame: the unit first if the bit's
constant is set, then its columns. -/
def formOf (l : ChipLayout) (t : Term) (row : Nat) : Array Nat :=
  let f := l.form t row
  (if f.const then #[0] else #[]) ++ (f.cols.map (· + 1)).toArray

/-- The forms of the `w` bits of `t`. -/
def busOf (l : ChipLayout) (t : Term) (w : Nat) : Array (Array Nat) :=
  (Array.range w).map (formOf l t)

/-- What a call gives one bit of its chip's inputs. -/
inductive Arg where
  /-- The XOR of pins of the caller. -/
  | bound (form : Array Nat)
  /-- Bit `bit` of the call's private bytes, slot `slot` of the caller. -/
  | priv (slot bit : Nat)
  /-- Column `bit` of the chip called at site `site` of the caller, an earlier call. -/
  | child (site bit : Nat)
  deriving BEq, Inhabited

/-- Appends the arguments of a call as their spans: runs of zeros, of ones, of consecutive
pins, of private bits and of a sibling's columns, and single forms. -/
def putSpans (b : ByteArray) (args : Array Arg) : ByteArray := Id.run do
  let mut spans : Array ByteArray := #[]
  let mut i := 0
  for _ in [0:args.size] do
    if i < args.size then
      let run (next : Nat → Arg) : Nat := Id.run do
        let mut len := 1
        for _ in [i + 1:args.size] do
          if args[i + len]? == some (next len) then len := len + 1
        return len
      match args[i]! with
      | .bound #[] =>
        let len := run fun _ => .bound #[]
        spans := spans.push (putU32 (putU8 .empty 0) len); i := i + len
      | .bound #[0] =>
        let len := run fun _ => .bound #[0]
        spans := spans.push (putU32 (putU8 .empty 1) len); i := i + len
      | .bound #[p] =>
        let len := run fun k => .bound #[p + k]
        spans := spans.push (putU32 (putU32 (putU8 .empty 2) p) len); i := i + len
      | .priv slot bit =>
        let len := run fun k => .priv slot (bit + k)
        spans := spans.push (putU32 (putU32 (putU32 (putU8 .empty 3) slot) bit) len); i := i + len
      | .child site bit =>
        let len := run fun k => .child site (bit + k)
        spans := spans.push (putU32 (putU32 (putU32 (putU8 .empty 4) site) bit) len); i := i + len
      | .bound form => spans := spans.push (putU32s (putU8 .empty 5) form); i := i + 1
  return spans.foldl (· ++ ·) (putU32 b spans.size)

/-- A chip's program, as it is built. -/
structure Program where
  /-- The call sites written. -/
  calls : Array ByteArray := #[]
  /-- Each call site's frame, relative to the caller's, and its chip. -/
  sites : Array (Nat × Nat) := #[]
  /-- The call site of each frame: its index in `sites`. -/
  siteOf : Std.HashMap Nat Nat := {}
  /-- The steps written. -/
  steps : ByteArray := .empty
  /-- The number of steps. -/
  count : Nat := 0
  /-- The number of private slots: one for each call that takes private bytes. -/
  slots : Nat := 0
  /-- What their steps cannot say. -/
  errors : Array String := #[]

/-- The frames other than the chip's own that `t` reads. -/
def framesRead (t : Term) : List Nat :=
  (t.terms.filterMap fun q => match q.source with
    | .vec 0 _ => none
    | .vec f _ => some f).eraseDups

/-- Bit `i` of `v` as a form over the pins of the chip called at frame `f`, whose layout is
`callee`, if `v` reads no other frame there: the unit first if the bit's constant is set. -/
def childForm (callee : ChipLayout) (f : Nat) (v : Term) (i : Nat) : Option (Array Nat) := do
  let mut pins := if v.constant.testBit i then #[0] else #[]
  for q in v.terms do
    if q.destinationLow ≤ i ∧ i < q.destinationLow + q.length then
      match q.source with
      | .vec g id =>
        if g != f then none
        if let some col := callee.column? id (q.sourceLow + (i - q.destinationLow)) then
          pins := pins.push (col + 1)
  return pins

/-- What a call returns to its caller: the caller's pin it writes from, and the forms, over the
called chip's pins, of the bits it writes there. -/
structure Return where
  /-- The frame of the call, relative to the caller's. -/
  frame : Nat
  /-- The chip called. -/
  callee : Nat
  /-- The caller's first pin written. -/
  pin : Nat
  /-- Each bit written, as a form over the called chip's pins. -/
  forms : Array (Array Nat)
  deriving Inhabited

/-- What the calls of a chip, whose layout is `l` and log `body`, return to it. The reference's
generator moves a value from a called chip to its caller in one way: when the call ends, it
copies the first bits of the chip's output to consecutive pins of the caller. So each vector
the caller stores from a call (`Entry.store`, as `own` writes) must read that call's frame
alone, and those of one call must be next to each other in the caller's columns. -/
def returnsOf (T : Tables) (l : ChipLayout) (body : List Entry) :
    Array Return × Array String := Id.run do
  let sites := body.filterMap fun
    | .call name inputs _ callee frame _ =>
      some (frame, T.chips.findIdx (·.same ⟨name, inputs, callee⟩))
    | _ => none
  let mut errors : Array String := #[]
  let mut stored : Array (Nat × Nat × Nat × Term) := #[]
  for e in body do
    if let .store id w v := e then
      if !v.IsOwn then
        match framesRead v with
        | [f] =>
          if !v.terms.all (fun q => match q.source with | .vec 0 _ => false | _ => true) then
            errors := errors.push s!"store {id} reads a call's frame and its own: store the \
              call's value alone (`own`), then combine"
          else if sites.any (·.1 == f) then
            stored := stored.push (f, (l.columns.getD id (0, 0)).1, w, v)
          else errors := errors.push s!"store {id} reads frame {f}, which is not a call of this \
            chip: the chip called must return the value from its own frame (`own`)"
        | _ => errors := errors.push s!"store {id} reads more than one call's frame: store each \
          call's value alone (`own`), then combine"
  let mut returns : Array Return := #[]
  for (frame, callee) in sites do
    let mine := (stored.filter (·.1 == frame)).qsort (·.2.1 < ·.2.1)
    if let some (_, first, _, _) := mine[0]? then
      let lc := T.layouts.getD callee {}
      let mut forms : Array (Array Nat) := #[]
      for (_, col, w, v) in mine do
        if col != first + forms.size then
          errors := errors.push s!"the vectors stored from the call at frame {frame} are not \
            next to each other in the caller's columns"
        for i in [0:w] do forms := forms.push ((childForm lc frame v i).getD #[])
      returns := returns.push { frame, callee, pin := first + 1, forms }
  return (returns, errors)

/-- For each chip, the bits its calls return: its output begins with them. Every call of a chip
that returns anything returns the first bits of the same output. -/
def chipReturns (T : Tables) : Array (Array (Array Nat)) × Array String := Id.run do
  let mut out : Array (Array (Array Nat)) := Array.replicate T.chips.size #[]
  let mut errors : Array String := #[]
  for (chip, i) in T.chips.zipIdx do
    for r in (returnsOf T (T.layouts.getD i {}) chip.body).1 do
      let have' := out.getD r.callee #[]
      if r.forms.extract 0 have'.size == have'.extract 0 r.forms.size then
        if have'.size < r.forms.size then out := out.set! r.callee r.forms
      else errors := errors.push s!"calls of {(T.chips.getD r.callee default).name} return \
        different values to their callers: their generator returns one, from the first bit"
  return (out, errors)

/-- What a call gives bit `i` of an input whose argument is `arg`. `returned` is the number of
bits each chip returns, which its output begins with, before its columns. -/
def argBit (T : Tables) (returned : Array Nat) (l : ChipLayout) (p : Program) (arg : Term)
    (i : Nat) : Except String Arg := do
  let hits := arg.terms.filter fun q => q.destinationLow ≤ i ∧ i < q.destinationLow + q.length
  if hits.all (fun q => match q.source with | .vec 0 _ => true | _ => false) then
    return .bound (formOf l arg i)
  match hits with
  | [q] =>
    if arg.constant.testBit i then
      throw "an earlier call's bit with a constant: store the call's value (`own`) first"
    match q.source with
    | .vec f id =>
      let some site := p.siteOf[f]?
        | throw s!"it reads frame {f}, which is not an earlier call of this chip: the chip \
            called must return the value from its own frame (`own`)"
      let chip := p.sites[site]!.2
      let callee := T.layouts.getD chip {}
      let some col := callee.column? id (q.sourceLow + (i - q.destinationLow))
        | return .bound #[]
      return .child site (returned.getD chip 0 + col)
  | _ => throw "it mixes frames: store each call's value (`own`) first"

/-- The pin after the last a call writes: after its chip's inputs, whose layout is `l`, and the
zeros that take its private bits to whole bytes. -/
def callEnd (l : ChipLayout) (inputs : List Nat) (frame : Nat) (args : List Term) : Nat :=
  let taken := (inputs.zip args).zipIdx.foldl (fun n ((w, a), j) =>
    if isOwnInput a frame j w then n + w else n) 0
  let last := inputs.zipIdx.foldl (fun m (w, j) => max m ((l.columns.getD j (0, 0)).1 + w)) 0
  last + ((taken + 7) / 8 * 8 - taken)

/-- For each chip, the pin after the last any call of it writes. Their generator asks that
every call of a chip write the same number of pins, so a call that writes fewer skips the
rest. -/
def callEnds (T : Tables) : Array Nat :=
  T.chips.foldl (fun ends caller => caller.body.foldl (fun ends e => match e with
    | .call name inputs _ body frame args =>
      let callee := T.chips.findIdx (·.same ⟨name, inputs, body⟩)
      ends.modify callee (max (callEnd (T.layouts.getD callee {}) inputs frame args))
    | _ => ends) ends) (Array.replicate T.chips.size 0)

/-- Adds entry `e` of a chip whose layout is `l` to its program; `ends` is `callEnds`,
`returned` the number of bits each chip returns, and `returns` what this chip's calls return
to it (`returnsOf`). -/
def addEntry (T : Tables) (ends returned : Array Nat) (returns : Array Return) (l : ChipLayout)
    (p : Program) (e : Entry) : Program := Id.run do
  let pin (id : Nat) := (l.columns.getD id (0, 0)).1 + 1
  let own (ts : List Term) := ts.all (·.IsOwn)
  let add (steps : ByteArray) (n : Nat := 1) : Program := { p with steps, count := p.count + n }
  let fail (what : String) : Program := { p with errors := p.errors.push what }
  match e with
  | .commit id w .free => return add (putU8 (putU32 (putU32 (putU8 p.steps 0) (pin id)) w) 0)
  | .commit id w (.and x y) =>
    if !own [x, y] then return fail "an AND reads another frame"
    let mut s := p.steps
    for i in [0:w] do
      s := putU32s (putU32s (putU32 (putU8 s 1) (pin id + i)) (formOf l x i)) (formOf l y i)
    return add s w
  | .commit id w (.sum x y mask) =>
    if !own ([x, y] ++ mask.toList) then return fail "a sum reads another frame"
    let s := putBus (putBus (putU32 (putU8 p.steps 4) (pin id)) (busOf l x w)) (busOf l y w)
    return add (match mask with
      | some m => putBus s (busOf l m w)
      | none => putU32 s 0)
  | .commit id w (.value x) =>
    if !own [x] then return fail "a value reads another frame"
    return add (putBus (putU32 (putU8 p.steps 3) (pin id)) (busOf l x w))
  | .commit id w (.mux bit x y) =>
    if !own [bit, x, y] then return fail "a choice reads another frame"
    let s := putU32s (putU32 (putU8 p.steps 2) (pin id)) (formOf l bit 0)
    return add (putBus (putBus s (busOf l x w)) (busOf l y w))
  | .store id w v =>
    -- A vector stored from a call is written when the call returns (`returnsOf`).
    if !v.IsOwn then return p
    return add (putBus (putU32 (putU8 p.steps 3) (pin id)) (busOf l v w))
  | .call name inputs _ body frame args =>
    let callee := T.chips.findIdx (·.same ⟨name, inputs, body⟩)
    let lc := T.layouts.getD callee {}
    let mut bits : Array Arg := #[]
    let mut taken := 0
    let mut errors := p.errors
    for ((w, arg), j) in (inputs.zip args).zipIdx do
      -- Columns between inputs, which alignment leaves, are skipped.
      bits := bits ++ Array.replicate ((lc.columns.getD j (0, 0)).1 - bits.size) (.bound #[])
      if isOwnInput arg frame j w then
        bits := bits ++ (Array.range w).map fun i => Arg.priv p.slots (taken + i)
        taken := taken + w
      else
        for i in [0:w] do
          match argBit T returned l p arg i with
          | .ok a => bits := bits.push a
          | .error m =>
            errors := errors.push s!"call of {name}, input {j}: {m}"
            bits := bits.push (.bound #[])
    -- A slot is taken in whole bytes: zeros to the next byte are written past the inputs.
    bits := bits ++ (Array.range ((taken + 7) / 8 * 8 - taken)).map fun i =>
      Arg.priv p.slots (taken + i)
    bits := bits ++ Array.replicate (ends.getD callee 0 - bits.size) (.bound #[])
    let (retPin, retBits) := match returns.find? (·.frame == frame) with
      | some r => (r.pin, r.forms.size)
      | none => (0, 0)
    let site := putU32 (putSpans (putU32 (putU32 (putU32 .empty callee) retPin) retBits) bits) 0
    return { p with
      calls := p.calls.push site, sites := p.sites.push (frame, callee),
      siteOf := p.siteOf.insert frame p.sites.size,
      slots := if taken == 0 then p.slots else p.slots + 1, errors,
      steps := putU32 (putU8 p.steps 9) p.calls.size, count := p.count + 1 }
  | _ => return p

/-- The first `w` bits of `v`, in whole bytes. -/
def bitBytes (w v : Nat) : ByteArray :=
  (List.range ((w + 7) / 8)).foldl (fun b k => b.push (v % 2 ^ w / 2 ^ (8 * k) % 256).toUInt8)
    .empty

/-- The private bits a call takes for its chip's inputs: each input that is its own argument
takes the next private input. -/
def callBits (frame : Nat) :
    Nat → List Nat → List Term → List Nat → Nat × Nat → (Nat × Nat) × List Nat
  | j, w :: ws, arg :: args, ps, (bits, value) =>
    if isOwnInput arg frame j w then
      callBits frame (j + 1) ws args ps.tail (bits + w, value + ps.headD 0 % 2 ^ w * 2 ^ bits)
    else callBits frame (j + 1) ws args ps (bits, value)
  | _, _, _, ps, acc => (acc, ps)

mutual
/-- The private bytes entry `e` takes, in the order their generator takes them, after `b`;
and the private inputs left. -/
def entryStream : Entry → List Nat × ByteArray → List Nat × ByteArray
  | .commit _ w .free, (ps, b) => (ps.tail, b ++ bitBytes w (ps.headD 0))
  | .call _ inputs _ body frame args, (ps, b) =>
    let ((bits, value), ps) := callBits frame 0 inputs args ps (0, 0)
    stream body (ps, b ++ bitBytes bits value)
  | _, s => s

/-- `entryStream`, over a log. -/
def stream : List Entry → List Nat × ByteArray → List Nat × ByteArray
  | [], s => s
  | e :: es, s => stream es (entryStream e s)
end

/-- The words a call of region `i` of `C` uses, laid out as `l`, and the base-2 logarithm of the
words from one call to the next. The reference's generator copies the public words over the start
of the root's frame, where the circuit has them: they are the root's inputs. With a word of
padding the frame is that much longer. -/
def frameSize (reg : Region) (l : ChipLayout) (i publicWords : Nat) : Nat × Nat :=
  let used := max (if i == 0 then max 1 publicWords else 1) ((l.usedColumns + 63) / 64)
  (used, if i == 0 then max reg.chip.wordLog (ceilLog2 used) else reg.chip.wordLog)

/-- The verifying key of the circuit whose system is `C` and whose chips are laid out as
`layouts`, with `publicWords` public words and our witness at word `offset`, and the number of
runs. `VK.readSystem` says what it means. -/
def verifyingKey (C : ChipSystem) (layouts : Array ChipLayout)
    (publicWords offset wordLog copyLog : Nat) : ByteArray × Nat := Id.run do
  let mut b := "EVK1".toUTF8
  for v in [1 + publicWords, wordLog, C.gateLog, copyLog, C.regions.size] do b := putU32 b v
  for (reg, i) in C.regions.zipIdx do
    let (used, strideLog) := frameSize reg (layouts.getD i {}) i publicWords
    for v in [used, strideLog, reg.chip.gateLog] do b := putU32 b v
    for side in [Side.a, .b, .c] do b := putSide b reg.chip side
  b := putU32 b C.regions.size
  for (reg, i) in C.regions.zipIdx do
    for v in [i, reg.invocations, offset + reg.wordBase, reg.gateBase] do b := putU32 b v
  b := putU32 b C.ioChecks.size
  let mut runCount := 0
  for check in C.ioChecks do
    let mut bits : Array (Nat × Nat × Nat) := #[]
    let mut mask := check.pub.const
    for k in List.finRange 64 do
      for r in check.pub.lanes k do bits := bits.push (k.val, 1 + r.word.val, r.bit.val)
    for ref in check.chipPorts do
      let reg := C.regions[ref.region]
      let op := reg.chip.io ref.port
      let base := offset + reg.wordBase + ref.inv.val * reg.chip.numWords
      mask := mask ^^^ op.const
      for k in List.finRange 64 do
        for r in op.lanes k do bits := bits.push (k.val, base + r.word.val, r.bit.val)
    let (whole, runs) := (runsOf bits).partition fun (_, source, lane, length) =>
      source == 0 && lane == 0 && length == 64
    runCount := runCount + runs.size
    b := putU32s (putU64 b mask.toNat) (whole.map (·.1))
    b := putU32 b runs.size
    for (word, source, lane, length) in runs do
      b := putU8 (putU8 (putU8 (putU8 (putU32 b word) source) lane) length) 0
  return (b, runCount)

/-- What the prover needs of `circuit` beyond its verifying key, and what the reference's
witness steps cannot say of it. After `EPK1`: for each chip its name,
its bits of input, the bits it commits, its private slots, and its witness program, with the
program's length first; the region of each chip; and the tree of invocations. No theorem is
about it, and a wrong one can make a false statement verify once packed with the key: see the
module's doc. -/
def proverFile (circuit : Circuit) (C : ChipSystem) (publicWords : Nat) :
    ByteArray × Array String := Id.run do
  let T := circuit.tables
  let layouts := T.layouts
  let ends := callEnds T
  let (outputs, returnErrors) := chipReturns T
  let returned := outputs.map (·.size)
  let mut errors : Array String := returnErrors
  let mut b := putU32 "EPK1".toUTF8 C.regions.size
  for (reg, i) in C.regions.zipIdx do
    let l := layouts.getD i {}
    let chip := T.chips.getD i default
    let root := i == 0
    let (used, _) := frameSize reg l i publicWords
    let (returns, storeErrors) := returnsOf T l chip.body
    let p := chip.body.foldl (addEntry T ends returned returns l) {}
    errors := errors ++ (storeErrors ++ p.errors).map (s!"{chip.name}: " ++ ·)
    b := putString b reg.chip.name
    for v in [if root then 64 * publicWords else ends.getD i 0, 64 * used, p.slots] do
      b := putU32 b v
    -- A chip's output is what its calls return, then its whole frame, so that a later call's
    -- argument can read any of it.
    let output := if root then putU32 .empty 0
      else putBus .empty (outputs.getD i #[] ++ (Array.range l.usedColumns).map fun c => #[c + 1])
    let calls := p.calls.foldl (· ++ ·) (putU32 output p.calls.size)
    let program := putU32 calls p.count ++ p.steps
    b := putU32 b program.size ++ program
  b := putU32s b (Array.range C.regions.size)
  -- The tree of invocations: node `f` is frame `f`, and its children are its calls' frames.
  b := putU32 b T.frames.size
  for (chip, f) in T.frames.zipIdx do
    b := putU32 (putU32 b (T.region.getD f 0)) (T.invocation.getD f 0)
    b := putU32s b (chip.body.filterMap fun
      | .call _ _ _ _ frame _ => some (f + frame)
      | _ => none).toArray
  return (b, errors)

/-- Their witness: the unit, the public words, then ours from word `offset`. -/
def witnessBytes (publics : Array Nat) (words : Array UInt64) (offset wordLog : Nat) :
    ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (8 * 2 ^ wordLog)
  b := putU64 b 1
  for w in publics do b := putU64 b w
  for _ in [1 + publics.size:offset] do b := putU64 b 0
  for w in words do b := putU64 b w.toNat
  for _ in [offset + words.size:2 ^ wordLog] do b := putU64 b 0
  return b

/-! ## Writing a circuit -/

/-- The base-2 logarithm of the number of copy checks, as their kernels take them: at least 7. -/
def portLog (C : ChipSystem) : Nat := max 7 (ceilLog2 C.ioChecks.size)

/-- What their prover cannot take of `C`, where the export is for it (`forProver`): a circuit
with more copy checks than gates' rows, in powers of two. -/
def packetErrors (C : ChipSystem) (forProver : Bool) : Array String :=
  if forProver && C.gateLog < portLog C then
    #[s!"2^{portLog C} copy checks and 2^{C.gateLog} packets: their prover takes no more \
      checks than packets"]
  else #[]

/-- Compiles `circuit`, computes its witness from `publics` and `privates`, checks that it
satisfies the compiled system, and writes its verifying key as `DIR/NAME.vk`, what the prover
needs beyond it as `DIR/NAME.pk`, the witness as `DIR/NAME.wit` and the private inputs as
`DIR/NAME.priv`. It writes nothing if the witness does not satisfy the system. Where
`EPOCH_EXPORT_FOR_PROVER` is set, the export is as their prover takes it, and not only their
witness generator and kernels: a witness domain of at least `2 ^ 21` words, and a public prefix
of whole pairs of words (`exportPad`). -/
def writeCircuit (dir : System.FilePath) (name : String) (circuit : Circuit)
    (publics : Array Nat) (privates : List Nat) : IO UInt32 := do
  -- Their prover commits a domain of `2 ^ 21` words, and takes a public prefix of whole pairs.
  let forProver := (← IO.getEnv "EPOCH_EXPORT_FOR_PROVER").isSome
  let start ← IO.monoNanosNow
  let since := do return ((← IO.monoNanosNow) - start) / 1000000
  let some C := circuit.compile | IO.eprintln "the circuit does not compile"; return 1
  let layouts := circuit.tables.layouts
  IO.println s!"compiled: {C.regions.size} regions, {C.ioChecks.size} checks ({← since} ms)"
  for (reg, i) in C.regions.zipIdx do
    let l := layouts.getD i {}
    IO.println s!"region {reg.chip.name}: invocations={reg.invocations} columns={l.usedColumns} \
      rows={l.rows.size} words={reg.chip.numWords} gates={reg.chip.numGates} ports={reg.chip.numIO}"
  let some words := Check.Witness.words circuit C publics privates
    | IO.eprintln "the private inputs are not those the circuit takes"; return 1
  -- The witness ends where the last region does: the system's own domain is padded to a power
  -- of two, which the offset would otherwise double. The layout is that of the system the
  -- export theorem is about (`Circuit.exported`, `exportedSystem_lifts`).
  let used := words.extract 0 (wordsUsed C)
  IO.println s!"witness: {used.size} words ({← since} ms)"
  -- Nothing is written of a witness that does not satisfy the system, as `System.check`
  -- decides.
  let pub : R1CS.PublicInput C.publicWords := fun j => BitVec.ofNat 64 (publics.getD j.val 0)
  let wordsBV := words.map (·.toBitVec)
  let W : R1CS.Witness C.wordLog := fun i => wordsBV.getD i.val 0
  if !C.toSystem.check pub W then
    IO.eprintln "the witness does not satisfy the circuit on these public words"
    return 1
  IO.println s!"witness satisfies the system ({← since} ms)"
  let words := used
  let publicWords := C.publicWords + exportPad C forProver
  let offset := exportOffset C forProver
  let wordLog := exportWordLog C forProver
  IO.println s!"words used={words.size} spare in domain={2 ^ wordLog - offset - words.size}"
  let (key, runs) := verifyingKey C layouts publicWords offset wordLog (portLog C)
  let (prover, errors) := proverFile circuit C publicWords
  let errors := errors ++ packetErrors C forProver
  for e in errors do IO.eprintln s!"the reference cannot take this: {e}"
  let (left, priv) := stream circuit.log (privates, .empty)
  if !left.isEmpty then IO.eprintln s!"{left.length} private inputs are left over"
  if !errors.isEmpty || !left.isEmpty then return 1
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / s!"{name}.vk") key
  IO.FS.writeBinFile (dir / s!"{name}.pk") prover
  IO.FS.writeBinFile (dir / s!"{name}.priv") priv
  IO.FS.writeBinFile (dir / s!"{name}.wit") (witnessBytes publics words offset wordLog)
  IO.println s!"public_words={1 + publicWords} offset={offset} word_log={wordLog} \
    packet_log={C.gateLog} port_log={portLog C} ports={C.ioChecks.size} runs={runs} \
    key_bytes={key.size} prover_bytes={prover.size} ({← since} ms)"
  return 0

/-- Writes the Merkle path circuit of depth `n` and a witness of it to `dir`. -/
def runMerkle (dir : System.FilePath) (n : Nat) : IO UInt32 :=
  let (_, publics, privates) := Check.merkleCase n
  writeCircuit dir "merkle" (Examples.MerklePath.circuit n) publics privates

/-- Writes the chains example and a witness of it. -/
def runChains (dir : System.FilePath) : IO UInt32 := do
  let some (x, w) := Check.chainsCase 0 | do
    IO.eprintln "no counter gives digits of the sum wanted"
    return 1
  let publics := (Array.ofFn fun j : Fin 8 => (Examples.Chains.encodePublic x j).toNat)
  writeCircuit dir "chains" Examples.Chains.circuit publics (Examples.Chains.inputNumbers x w)

/-- Writes the value balance of `n` actions, and a witness of it for values that balance: new
values of nothing, and spent ones that add up to a positive balance. -/
def runBalance (dir : System.FilePath) (n : Nat) : IO UInt32 :=
  let olds := (List.range n).map fun i => 3 * i + 1
  let x : Examples.ValueBalance.Statement :=
    { balance := .ofNat 64 (olds.foldl (· + ·) 0), enableSpends := true, enableOutputs := false }
  let publics := Array.ofFn fun j : Fin 2 => (Examples.ValueBalance.encodePublic x j).toNat
  writeCircuit dir "balance" (Examples.ValueBalance.circuit n) publics
    (olds.flatMap fun old => [old, 0])

/-- The name of the transaction's circuit, in commands and of its files: it says what is not
checked, so that no one takes the files for the whole transaction's. -/
def transactionName : String := "transaction-without-spend-authority"

/-- Writes the transaction's circuit for `N` Actions, and a witness of it from a test vector,
with a warning that it checks no signature. -/
def runTransaction (dir : String) (N : Nat) : IO UInt32 := do
  let some (x, w) := if N ∈ Check.Transaction.allowed then Check.Transaction.testCase N else none
    | IO.eprintln s!"{N} Actions: the specification allows 2, 4, 8 or 16"; return 2
  IO.eprintln "WARNING: this circuit checks NO SIGNATURE. A proof of it does not show that a \
    spend is authorized."
  let words := Vector.ofFn (TransactionWithoutSpendAuthority.encodePublic x)
  writeCircuit dir transactionName (TransactionWithoutSpendAuthority.circuit N)
    (words.toArray.map (·.toNat)) (Check.Transaction.inputNumbers w)

/-- `export-circuit merkle DIR N`, `balance DIR N`, `chains DIR`, or
`transaction-without-spend-authority DIR N`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | ["merkle", dir, n] => Check.Export.runMerkle dir n.toNat!
  | ["balance", dir, n] => Check.Export.runBalance dir n.toNat!
  | ["chains", dir] => Check.Export.runChains dir
  | ["transaction-without-spend-authority", dir, n] => Check.Export.runTransaction dir n.toNat!
  | _ => do
    IO.eprintln "usage: export-circuit merkle DIR N | balance DIR N | chains DIR | \
      transaction-without-spend-authority DIR N"
    return 2

end Check.Export
