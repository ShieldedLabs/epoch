import Epoch.Circuits.RecoveryJoinSplit
import Epoch.Spec.Orchard
import Epoch.Spec.RecoveryJoinSplit
import Epoch.Check.Bytes
import Epoch.Check.Circuit
import Std.Data.HashMap
import Std.Data.HashSet
import Epoch.Arithmetization.Lowering
import Epoch.Check.WitnessProgram

/-!
# Assemble and lower the Recovery JoinSplit for Orchard's parameters

`lake exe export-joinsplit PART` assembles part `PART` of `Circuits.RecoveryJoinSplit.program`
over the tables of Orchard's parameters (`RecoveryJoinSplit.Orchard.parameters`) and lowers it,
reporting its regions, copy constraints and sizes: `fixed` (one fixed-base multiplication, by
the spend authorization generator), `ivk` (the incoming viewing key's hash), `keys`, `pair` (the
keys and one pair of notes) or `all` (the program).

The tables. `Tables.ofParameters` defines each entry by doubling and adding from the
parameters' points, and a table chip reads each entry once per bit. `tables` is the same record
with every entry a table chip can read (window `w < 32`, position `j < 109`, `m < 1024`) taken
from an array, and every other the definition itself. Each array is computed by the
definitions' own recursions, each level once: window `w`'s entries `d` by
`Point.multiple (d + 1) = (Point.multiple d).add P` from the point `positionPoint` gives, which is
`P` doubled by `positionPoint (j + 1) = (positionPoint j).add (positionPoint j)`; position `j`'s
entries by the same doubling of position `j - 1`'s points; and the start tables as `startEntry`
adds the two. So `tables` is `Tables.ofParameters parameters` entry for entry, as Lean's compiler
computes them; a sample of entries is also compared with the definitions called directly.

It also decides, by computation, the parameter hypotheses of
`Circuits.RecoveryJoinSplit.program_sound_ofParameters`: `OnCurve` (each of the six points and
the 1024 generators is a point of the curve; generators from 1024 on are the point at infinity)
and `SinsemillaDefined` (each generator is not the point at infinity, and from `qIvk` and from
`qNote` both additions of every first digit are defined).

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization Pallas Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.JoinSplit
  Gadgets.TableAddition Gadgets.FixedBase

namespace Check.JoinSplitWitness

open Check.Bytes

/-- Orchard's parameters. -/
def parameters : RecoveryJoinSplit.Parameters := RecoveryJoinSplit.Orchard.parameters

/-! ## The tables, each level computed once -/

/-- `P` doubled `n` times, each time as `positionPoint` doubles. -/
def doubled (P : Point) : Nat → Point
  | 0 => P
  | n + 1 => let Q := doubled P n; Q.add Q

/-- The 32 window tables of `G`: window `w` has at `d < 1024` `pointEntry` of `[d] G_w`, with
`G_w` = `G` doubled `8 w` times. -/
def windowArrays (G : Point) : Array (Array Nat) := Id.run do
  let mut base := G
  let mut tables := #[]
  for _ in [0:32] do
    let mut sum : Point := .identity
    let mut entries := Array.emptyWithCapacity 1024
    for _ in [0:1024] do
      entries := entries.push (pointEntry sum)
      sum := sum.add base
    tables := tables.push entries
    for _ in [0:8] do base := base.add base
  return tables

/-- The points of the position tables `j < count` over the generators `S`: table `j` holds each
generator doubled `j` times. -/
def positionPoints (S : Nat → Point) (count : Nat) : Array (Array Point) := Id.run do
  let mut level := (Array.range 1024).map S
  let mut tables := #[]
  for _ in [0:count] do
    tables := tables.push level
    level := level.map fun P => P.add P
  return tables

/-- The start table of a hash of `n` digits from `Q`, from the position tables' points. -/
def startArray (positions : Array (Array Point)) (Q : Point) (n : Nat) : Array Nat :=
  let Qn := doubled Q n
  (positions[n - 1]!).map fun P => pointEntry (Qn.add P)

/-- An array's entry, or `fallback`'s past its end. -/
def lookup (entries : Array Nat) (fallback : Nat → Nat) (m : Nat) : Nat :=
  match entries[m]? with
  | some e => e
  | none => fallback m

structure Arrays where
  spend       : Array (Array Nat)
  nullifier   : Array (Array Nat)
  ivkBlinder  : Array (Array Nat)
  noteBlinder : Array (Array Nat)
  positions   : Array (Array Nat)
  ivkStart    : Array Nat
  noteStart   : Array Nat

def arrays (p : RecoveryJoinSplit.Parameters) : Arrays :=
  let points := positionPoints p.sinsemilla 109
  { spend := windowArrays p.spendGenerator
    nullifier := windowArrays p.nullifierGenerator
    ivkBlinder := windowArrays p.ivkBlinder
    noteBlinder := windowArrays p.noteBlinder
    positions := points.map (·.map pointEntry)
    ivkStart := startArray points p.qIvk 51
    noteStart := startArray points p.qNote 109 }

/-- `windowTables name G`, with entries from `tables`. -/
def windowTablesFrom (tables : Array (Array Nat)) (name : String) (G : Point) :
    Nat → String × (Nat → Nat) :=
  fun w => (name ++ " window " ++ toString w,
    lookup (tables.getD w #[]) (windowEntry G w))

/-- `Tables.ofParameters p`, with entries from `a`. -/
def tables (p : RecoveryJoinSplit.Parameters) (a : Arrays) : Tables :=
  let positions := fun j => (s!"sinsemilla position {j}",
    lookup (a.positions.getD j #[]) (Gadgets.Sinsemilla.positionEntry p.sinsemilla j))
  { spend := windowTablesFrom a.spend "spend authorization" p.spendGenerator
    nullifier := windowTablesFrom a.nullifier "nullifier" p.nullifierGenerator
    ivkBlinder := windowTablesFrom a.ivkBlinder "incoming viewing key blinder" p.ivkBlinder
    noteBlinder := windowTablesFrom a.noteBlinder "note commitment blinder" p.noteBlinder
    ivkHash := Gadgets.Sinsemilla.incomingViewingKeyHash
      ("sinsemilla incoming viewing key start",
        lookup a.ivkStart (Gadgets.Sinsemilla.startEntry p.sinsemilla p.qIvk 51)) positions
    noteHash := fun fields rho psi => Gadgets.Sinsemilla.noteCommitmentHash
      ("sinsemilla note commitment start",
        lookup a.noteStart (Gadgets.Sinsemilla.startEntry p.sinsemilla p.qNote 109)) positions
      (partsMessage fields) rho psi }

/-- Entries compared with the definitions called directly: `(what, array's, definition's)`.
Only near the start: `positionPoint` doubles by computing the point twice, so the definitions
called directly take time exponential in the number of doublings. -/
def samples (p : RecoveryJoinSplit.Parameters) (a : Arrays) : List (String × Nat × Nat) :=
  [(0, 0), (0, 1), (0, 255), (0, 1023), (1, 3), (1, 200)].map (fun (w, d) =>
    (s!"spend window {w} entry {d}", a.spend[w]![d]!, windowEntry p.spendGenerator w d)) ++
  [(0, 0), (1, 1023), (5, 512), (7, 77)].map (fun (j, m) =>
    (s!"position {j} entry {m}", a.positions[j]![m]!,
      Gadgets.Sinsemilla.positionEntry p.sinsemilla j m))

/-! ## The parameter hypotheses -/

/-- `Point.onCurve`, decided: the point at infinity is on the curve, and an affine point is
where `y^2 = x^3 + 5`. -/
def onCurve : Point → Bool
  | .identity => true
  | .affine x y => y * y == x * x * x + field 5

/-- `OnCurve`'s and `SinsemillaDefined`'s facts that fail, by name; none if both hold. -/
def hypothesisFailures (p : RecoveryJoinSplit.Parameters) : List String := Id.run do
  let mut failures := []
  for (name, P) in [("spendGenerator", p.spendGenerator),
      ("nullifierGenerator", p.nullifierGenerator), ("ivkBlinder", p.ivkBlinder),
      ("noteBlinder", p.noteBlinder), ("qIvk", p.qIvk), ("qNote", p.qNote)] do
    unless onCurve P do failures := failures ++ [s!"{name} is not on the curve"]
  for m in [0:1024] do
    let S := p.sinsemilla m
    unless onCurve S do failures := failures ++ [s!"generator {m} is not on the curve"]
    if S == .identity then failures := failures ++ [s!"generator {m} is at infinity"]
    for (name, Q) in [("qIvk", p.qIvk), ("qNote", p.qNote)] do
      unless RecoveryJoinSplit.Sequential.distinctX Q S &&
          RecoveryJoinSplit.Sequential.distinctX (Q.add S) Q do
        failures := failures ++ [s!"{name}'s first digit {m} is not defined"]
  if p.sinsemilla 1024 != .identity then failures := failures ++ ["generator 1024 is not infinity"]
  return failures

/-! ## The parts -/

open Circuits.RecoveryJoinSplit

/-- The keys of a private spending key and one pair of notes. -/
def keysAndPair (T : Tables) : CircuitM PairHandles := do
  let k ← keys T (← privateInputs 4 64)
  let h ← pair T k
  -- As `program`'s balance does, a call takes the two notes' values whole: here the spent
  -- note's equals the new note's, with the second pair's and the net value zero.
  let zero := Value.constant 64 0
  Gadgets.Balance.assertBalance h.spent.value zero h.made.value zero zero
  return h

/-- A private field value that a call takes as its input, as a value the program computes
is: a private input read only as a table's digits or a hash's message is in no call's inputs,
and a circuit with one does not lower. -/
def privateField : CircuitM FieldValue := do
  let x ← privateFieldValue
  Gadgets.FieldChecks.assertCanonical x
  return x

/-- The anchor's terms, which make public values 0 to 7 the public inputs they are. -/
def anchorPublics : List Term := anchor.toList.map (·.term)

/-- Part `name` of the program's log. -/
def partLog (T : Tables) : String → List Entry
  | "fixed" => ((do fixedMultiply T.spend (← privateField)) {}).2.2
  | "ivk" => ((do T.ivkHash (← privateField) (← privateField)) {}).2.2
  | "keys" => ((do keys T (← privateInputs 4 64)) {}).2.2
  | "pair" => (keysAndPair T {}).2.2
  | "all" => (program T {}).2.2
  | _ => []

/-- Part `name` of the program, assembled. -/
def part (T : Tables) : String → Option Circuit
  | "fixed" => some (assemble (do fixedMultiply T.spend (← privateField)) fun _ => [])
  | "ivk" => some (assemble (do T.ivkHash (← privateField) (← privateField)) fun _ => [])
  | "keys" => some (assemble (do keys T (← privateInputs 4 64)) fun _ => [])
  | "pair" => some (assemble (keysAndPair T) fun _ => anchorPublics)
  | "all" => some (assemble (program T) publics)
  | _ => none

/-! ## Which private inputs no call takes whole -/

/-- The log's entries, composites flattened, with the composites they are in. -/
partial def flatEntries (path : List String) : List Entry → List (List String × Entry)
  | [] => []
  | .composite name entries :: rest => flatEntries (name :: path) entries ++ flatEntries path rest
  | e :: rest => (path, e) :: flatEntries path rest

/-- The private input a term is, whole: one placement of all of it from bit 0, no constant. -/
def wholePrivate (widths : Std.HashMap Nat Nat) (t : Term) : Option Nat :=
  match t.terms with
  | [p] => match p.source with
    | .privateInput id =>
      if t.constant == 0 && p.sourceLow == 0 && p.destinationLow == 0 &&
          widths[id]? == some t.width && p.length == t.width then some id else none
    | _ => none
  | _ => none

/-- The private inputs no call takes whole, as the circuit builder homes them (in log order, a
call input that is a private input whole homes it), each with its width, the composites it was
made in, and the chips and assertions that read it. -/
def unhomed (log : List Entry) : List (Nat × Nat × List String × List String) := Id.run do
  let entries := flatEntries [] log
  let mut widths : Std.HashMap Nat Nat := {}
  let mut made : Std.HashMap Nat (List String) := {}
  for (path, e) in entries do
    if let .privateInput id width _ := e then
      widths := widths.insert id width
      made := made.insert id path
  let mut homed : Std.HashSet Nat := {}
  let mut readers : Std.HashMap Nat (List String) := {}
  for (_, e) in entries do
    match e with
    | .call T _ inputs =>
      for t in inputs.terms do
        if let some id := wholePrivate widths t then homed := homed.insert id
        for pl in t.terms do
          if let .privateInput id := pl.source then
            readers := readers.insert id ((readers.getD id []).insert T.name)
    | .assertZero t =>
      for pl in t.terms do
        if let .privateInput id := pl.source then
          readers := readers.insert id ((readers.getD id []).insert "assertion")
    | _ => pure ()
  return (widths.toList.filter fun (id, _) => !homed.contains id).map fun (id, w) =>
    (id, w, made.getD id [], readers.getD id [])

/-- Part `name`'s program and publics, as `part` assembles it. -/
def partProgram (T : Tables) : String → Option ((p : Type) × CircuitM p × (p → List Term))
  | "fixed" => some ⟨_, do fixedMultiply T.spend (← privateField), fun _ => []⟩
  | "ivk" => some ⟨_, do T.ivkHash (← privateField) (← privateField), fun _ => []⟩
  | "keys" => some ⟨_, do keys T (← privateInputs 4 64), fun _ => []⟩
  | "pair" => some ⟨_, keysAndPair T, fun _ => anchorPublics⟩
  | "all" => some ⟨_, program T, publics⟩
  | _ => none

/-- A region's committed bits and AND rows. -/
def regionSize (r : Region) : Nat × Nat :=
  (r.chip.committedWidths.sum, (r.chip.andConstraints.map (·.width)).sum)

/-- Writes part `name` as a witness program to `dir`, with every private input zero: for timing
the witness generator, whose work does not depend on the values. -/
def runExport (name : String) (dir : System.FilePath) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let p := parameters
  let T := tables p (arrays p)
  let some ⟨_, prog, pubs⟩ := partProgram T name
    | IO.eprintln "usage: export-joinsplit PART export DIR"; return 2
  let (S, homes, log, counters) := Check.WitnessProgram.assembleLog prog pubs
  progress s!"assembled: {S.regions.size} regions, errors {S.errors.length} ({← since start} ms)"
  let some C := S.lower | IO.eprintln "the circuit does not lower"; return 1
  progress s!"lowered: word_log {C.wordLog} ({← since start} ms)"
  IO.FS.createDirAll dir
  let bytes := Check.WitnessProgram.programBytes log homes S C
  IO.FS.writeBinFile (dir / "program.bin") bytes
  let count := counters.privateInputs
  -- The private inputs no hint computes, in order: the real witness the caller supplies.
  let plain := (Check.WitnessProgram.privateEntries log).filterMap fun (id, _, h) =>
    if h.isNone then some id else none
  IO.FS.writeFile (dir / "plain.txt") (String.intercalate "\n" (plain.map toString) ++ "\n")
  progress s!"plain private inputs: {plain.length}"
  IO.FS.writeBinFile (dir / "privates.bin")
    (Check.WitnessProgram.privatesBytes (Array.replicate count 0))
  progress s!"program: {bytes.size} bytes, {count} private inputs ({← since start} ms)"
  return 0

/-! ## Checking a witness the Rust generator made -/

/-- The little-endian number of `bytes` from `pos`, `n` bytes. -/
def readNat (bytes : ByteArray) (pos n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + (bytes.get! (pos + i)).toNat * 2 ^ (8 * i)) 0

/-- A hint operation as the witness program encodes it, from `pos`; and where it ends. -/
def readHintOp (bytes : ByteArray) (pos : Nat) : Option (HintOp × Nat) :=
  let u256 := fun k => readNat bytes (pos + 4 + 32 * k) 32
  match readNat bytes pos 4 with
  | 0 => some (.productRemainder (u256 0), pos + 36)
  | 1 => some (.productQuotient (u256 0), pos + 36)
  | 2 => some (.quotient (u256 0), pos + 36)
  | 3 => some (.fold (u256 0), pos + 36)
  | 4 => some (.cyclic (u256 0), pos + 36)
  | 5 => some (.negacyclic (u256 0), pos + 36)
  | 6 => some (.sumProductsRemainder (u256 0), pos + 36)
  | 7 => some (.sumProductsQuotient (u256 0), pos + 36)
  | 8 => some (.scalarSplit (u256 0) (u256 1), pos + 68)
  | 9 => some (.multiplyPointX, pos + 4)
  | 10 => some (.multiplyPointY, pos + 4)
  | _ => none

/-- The hints the generator logged (`DIR/hints.bin`: each private input's id, operation,
arguments and value's low 512 bits) whose value is not `HintOp.eval`'s, by tag: the
count of each tag's hints and of its mismatches, and the first mismatches. -/
def checkHints (bytes : ByteArray) : Std.HashMap Nat (Nat × Nat) × List String := Id.run do
  let count := readNat bytes 0 4
  let mut pos := 4
  let mut tally : Std.HashMap Nat (Nat × Nat) := {}
  let mut first : List String := []
  for _ in [0:count] do
    let id := readNat bytes pos 4
    let tag := readNat bytes (pos + 4) 4
    let some (op, next) := readHintOp bytes (pos + 4) | return (tally, first ++ ["bad op"])
    let n := readNat bytes next 4
    let args := (List.range n).map fun k => readNat bytes (next + 4 + 64 * k) 64
    let valueAt := next + 4 + 64 * n
    let value := readNat bytes valueAt 64
    pos := valueAt + 64
    let ok := op.eval args % 2 ^ 512 == value
    let (c, bad) := tally.getD tag (0, 0)
    tally := tally.insert tag (c + 1, if ok then bad else bad + 1)
    if !ok && first.length < 5 then first := first ++ [s!"private {id} tag {tag}"]
  return (tally, first)

/-- Checks the witness the Rust generator wrote to `DIR/generated.bin` against part `name`'s
lowered system, gate by gate and I/O check by I/O check, naming the chip and invocation of each
failing gate; and the hints it logged (`DIR/hints.bin`) against `HintOp.eval`. -/
def runCheck (name : String) (dir : System.FilePath) (gates : Bool := true) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let p := parameters
  let T := tables p (arrays p)
  let some ⟨_, prog, pubs⟩ := partProgram T name
    | IO.eprintln "usage: export-joinsplit PART check DIR"; return 2
  let (S, homes, _, _) := Check.WitnessProgram.assembleLog prog pubs
  let some C := S.lower | IO.eprintln "the circuit does not lower"; return 1
  progress s!"lowered: word_log {C.wordLog}, gate_log {C.gateLog}, {C.numGates} gates, \
    {C.ioChecks.size} I/O checks ({← since start} ms)"
  let (bits, rows) := S.regions.foldl (fun (b, w) r =>
    let (rb, rw) := regionSize r; (b + rb * r.invocations, w + rw * r.invocations)) (0, 0)
  progress s!"sizes: {S.regions.size} regions, {S.copyConstraints.length} copy constraints, \
    {bits} committed bits ({(bits + 63) / 64} words), {rows} rows"
  let bytes ← IO.FS.readBinFile (dir / "generated.bin")
  let words : Array UInt64 := (Array.range (bytes.size / 8)).map fun i =>
    (readNat bytes (8 * i) 8).toUInt64
  unless words.size == 2 ^ C.wordLog do
    IO.eprintln s!"the witness has {words.size} words, not 2^{C.wordLog}"; return 1
  let W : R1CS.Witness C.wordLog := fun i => BitVec.ofNat 64 (words[i.val]!).toNat
  let pubWords : Array R1CS.Word ← do
    if ← (dir / "publics.bin").pathExists then
      let b ← IO.FS.readBinFile (dir / "publics.bin")
      pure ((Array.range (readNat b 0 4)).map fun i => BitVec.ofNat 64 (readNat b (4 + 32 * i) 32))
    else pure #[]
  let flip := (← IO.getEnv "EPOCH_FLIP_PUBLIC").bind String.toNat?
  let pubWords := match flip with
    | some j => pubWords.modify j (· ^^^ 1)
    | none => pubWords
  let flipped := if flip.isSome then s!", word {flip.get!} flipped" else ""
  progress s!"public words: {pubWords.size}{flipped}"
  let pub := Check.publicInput C pubWords
  let S' := C.toSystem
  let call := fun (r inv : Nat) => (homes.toList.zipIdx.find? (·.1 == (r, inv))).map (·.2)
  let mut gateFailures := 0
  for g in if gates then List.finRange S'.numGates else [] do
    unless R1CS.evalOperand pub W (S'.a g) &&& R1CS.evalOperand pub W (S'.b g) ==
        R1CS.evalOperand pub W (S'.c g) do
      gateFailures := gateFailures + 1
      if gateFailures ≤ 10 then
        match C.regions.toList.zipIdx.find? fun (reg, _) =>
            reg.gateBase ≤ g.val && g.val < reg.gateEnd with
        | some (reg, r) =>
          let inv := (g.val - reg.gateBase) / reg.chip.numGates
          IO.eprintln s!"gate {g.val} fails: region {r} ({(S.regions[r]!).name}), invocation \
            {inv}, call {call r inv}, gate {(g.val - reg.gateBase) % reg.chip.numGates}"
        | none => IO.eprintln s!"gate {g.val} fails, in no region"
  let mut copyFailures := 0
  for k in List.finRange S'.numCopies do
    unless R1CS.evalOperand pub W (S'.copy k) == 0 do
      copyFailures := copyFailures + 1
      if copyFailures ≤ 10 then
        let ports := (C.ioChecks[k.val]?).map fun check => check.chipPorts.toList.map fun ref =>
          let r := ref.region.val
          (S.regions[r]!.name, ref.inv.val, call r ref.inv.val, ref.port.val)
        IO.eprintln s!"I/O check {k.val} fails: ports (chip, invocation, call, port) {ports}"
  progress s!"gates failing: {gateFailures}, I/O checks failing: {copyFailures} \
    ({← since start} ms)"
  let (tally, first) := checkHints (← IO.FS.readBinFile (dir / "hints.bin"))
  for (tag, (c, bad)) in tally.toList do
    progress s!"  hint tag {tag}: {c} computed, {bad} differ from HintOp.eval"
  unless first.isEmpty do IO.eprintln s!"first differing hints: {first}"
  let bad := tally.fold (fun n _ v => n + v.2) 0
  return if gateFailures == 0 && copyFailures == 0 && bad == 0 then 0 else 1

/-! ## An honest transfer, and its statement by the specification

The specification's functions, with one change: `Point.multiple`, which adds a point to itself
`n` times and cannot be evaluated for scalars of 254 bits, is replaced by doubling and adding
with the same complete addition, which gives the same point (the group law). Everything else is
the specification's own definitions, compiled. -/

namespace Spec

open RecoveryJoinSplit

/-- `P.multiple n`, by doubling and adding with `Point.add`. -/
def multiple (P : Pallas.Point) (n : Nat) : Pallas.Point :=
  (List.range n.log2.succ).reverse.foldl (fun acc i =>
    let acc := acc.add acc
    if n.testBit i then acc.add P else acc) .identity

/-- `RecoveryJoinSplit.keys`, with `multiple`. -/
def keys (p : Parameters) (sk : Vector Byte 32) : Keys :=
  let ak := multiple p.spendGenerator (scalar (expandSeed sk 0x06))
  let nk := Pallas.field (expandSeed sk 0x07)
  let external := scalar (expandSeed sk 0x08)
  let internal := scalar (expandSeed (littleEndian 32 external) 0x83
    ((littleEndian 32 (extract ak).val).toList ++ (littleEndian 32 nk.val).toList))
  let h := sinsemillaHash p p.qIvk (bits (extract ak).val 255 ++ bits nk.val 255)
  let ivk := fun r => extract (h.add (multiple p.ivkBlinder r))
  ⟨ak, nk, ivk external, ivk internal⟩

/-- `RecoveryJoinSplit.openNote`, with `multiple`. -/
def openNote (p : Parameters) (o : Opening) (pk : Pallas.Point) (rho : Pallas.Base) :
    Pallas.Point × Pallas.Base :=
  let psi := notePsi o rho
  let rcm := scalar (expandSeed o.seed 0x0b
    (noteFields o pk ++ (littleEndian 32 rho.val).toList ++ (littleEndian 32 psi.val).toList))
  ((sinsemillaHash p p.qNote (noteBits o pk rho)).add (multiple p.noteBlinder rcm), psi)

/-- `RecoveryJoinSplit.openInput`, with `multiple`. -/
def openInput (p : Parameters) (k : Keys) (i : InputNote) : OpenedInput :=
  let opened := openNote p i.toOpening (multiple i.gd (scalar (k.ivk i).val)) i.rho
  let t := Poseidon.hash k.nk i.rho + opened.2
  ⟨extract opened.1, extract (opened.1.add (multiple p.nullifierGenerator (scalar t.val)))⟩

/-- `RecoveryJoinSplit.outputCommitment`, with `multiple`. -/
def outputCommitment (p : Parameters) (o : Output) (rho : Pallas.Base) : Pallas.Base :=
  extract (openNote p o.toOpening o.pk rho).1

/-- The statement a transfer gives, by the specification: each nullifier and new commitment as
`transferRules` says, the anchor the first spent note's root, a net value and a signature hash. -/
def statement (p : Parameters) (t : Transfer) (net : BitVec 64) (sigHash : Digest) : Statement :=
  let k := keys p t.spendingKey
  let opened := fun j => openInput p k (t.inputs j).toInputNote
  { anchor := membershipRoot (opened 0).cmx (t.inputs 0).rho (t.inputs 0).position
      (t.inputs 0).siblings
    nullifier := fun j => (opened j).nf
    commitmentX := fun j => outputCommitment p (t.outputs j) (opened j).nf
    net := net
    sigHash := sigHash }

end Spec

/-- Pseudo-random numbers below `2^bits`, from a seed. -/
def randoms (seed count bits : Nat) : List Nat := Id.run do
  let mut x := seed
  let mut out := []
  for _ in [0:count] do
    let mut n := 0
    for k in [0:(bits + 63) / 64] do
      x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      n := n + (x / 2 ^ 11) * 2 ^ (53 * k)
    out := out ++ [n % 2 ^ bits]
  return out

open RecoveryJoinSplit in
/-- An honest transfer: the first spent note has value 1000 and is in the tree under the anchor
of a random path; the second is of value zero and internal, so its path is not checked; the new
notes have values 600 and 400, so the net value is zero. Points are small multiples of the
generator. -/
def honestTransfer : Transfer :=
  let G : Pallas.Point := .affine (Pallas.field (Pallas.baseModulus - 1)) (Pallas.field 2)
  let mult := fun n => Spec.multiple G n
  let bytes32 := fun seed => littleEndian 32 ((randoms seed 1 256).headD 0)
  let digest := fun seed => bytes32 seed
  let input : Nat → Nat → Bool → Input := fun j value internal =>
    { gd := mult (2 + j), seed := bytes32 (100 + j), value := BitVec.ofNat 64 value,
      internal := internal, rho := Pallas.field ((randoms (200 + j) 1 254).headD 0),
      position := BitVec.ofNat 32 ((randoms (300 + j) 1 32).headD 0),
      siblings := fun i => digest (1000 * (j + 1) + i.val) }
  let output : Nat → Nat → Output := fun j value =>
    { gd := mult (10 + j), seed := bytes32 (400 + j), value := BitVec.ofNat 64 value,
      pk := mult (20 + j) }
  { spendingKey := bytes32 7
    inputs := fun j => if j = 0 then input 0 1000 false else input 1 0 true
    outputs := fun j => if j = 0 then output 0 600 else output 1 400 }

/-- The four limbs of a 255-bit value, least significant first. -/
def limbsOf (x : Nat) : List Nat :=
  [x % 2 ^ 64, x / 2 ^ 64 % 2 ^ 64, x / 2 ^ 128 % 2 ^ 64, x / 2 ^ 192]

/-- A point's coordinates as numbers, zero at infinity. -/
def coordinates : Pallas.Point → Nat × Nat
  | .identity => (0, 0)
  | .affine x y => (x.val, y.val)

open RecoveryJoinSplit in
/-- The transfer's plain private inputs in the program's order: the spending key's four words,
then per pair the spent note (`gd`, seed, value, internal, `rho`, position bits, siblings' words)
and the new note (`gd`, `pk`, seed, value). -/
def plainValues (t : Transfer) : List Nat :=
  let words64 := fun (b : Vector Byte 32) => (List.range 4).map fun i =>
    ofLittleEndian ((b.toList.drop (8 * i)).take 8)
  let words32 := fun (b : Vector Byte 32) => (List.range 8).map fun i =>
    ofLittleEndian ((b.toList.drop (4 * i)).take 4)
  let point := fun P => let (x, y) := coordinates P; limbsOf x ++ limbsOf y
  let spent := fun (i : Input) =>
    point i.gd ++ words64 i.seed ++ [i.value.toNat, if i.internal then 1 else 0] ++
      limbsOf i.rho.val ++ (List.range 32).map (fun k => if i.position.getLsbD k then 1 else 0) ++
      (List.finRange 32).flatMap (fun k => words32 (i.siblings k))
  let made := fun (o : Output) => point o.gd ++ point o.pk ++ words64 o.seed ++ [o.value.toNat]
  words64 t.spendingKey ++ spent (t.inputs 0) ++ made (t.outputs 0) ++ spent (t.inputs 1) ++
    made (t.outputs 1)

open RecoveryJoinSplit in
/-- The statement's public values in the program's order: the anchor's eight 32-bit words, the
nullifiers' and commitments' limbs, the net value, the signature hash's words. -/
def publicValues (s : Statement) : List Nat :=
  let words32 := fun (b : Vector Byte 32) => (List.range 8).map fun i =>
    ofLittleEndian ((b.toList.drop (4 * i)).take 4)
  words32 s.anchor ++ limbsOf (s.nullifier 0).val ++ limbsOf (s.nullifier 1).val ++
    limbsOf (s.commitmentX 0).val ++ limbsOf (s.commitmentX 1).val ++ [s.net.toNat] ++
    words32 s.sigHash

/-- Writes the honest transfer's plain private inputs into `DIR/privates.bin` (at the ids of
`DIR/plain.txt`) and its statement's public values into `DIR/publics.bin`, by the
specification. -/
def runPrepare (dir : System.FilePath) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let p := parameters
  let t := honestTransfer
  let sigHash := RecoveryJoinSplit.littleEndian 32 ((randoms 9 1 256).headD 0)
  let s := Spec.statement p t 0 sigHash
  let pubs := publicValues s
  progress s!"statement by the specification: nullifiers {(s.nullifier 0).val} \
    {(s.nullifier 1).val}, commitments {(s.commitmentX 0).val} {(s.commitmentX 1).val} \
    ({← since start} ms)"
  let ids := ((← IO.FS.readFile (dir / "plain.txt")).splitOn "\n").filterMap String.toNat?
  let values := plainValues t
  unless ids.length == values.length do
    IO.eprintln s!"{ids.length} plain private inputs, {values.length} values"; return 1
  let bytes ← IO.FS.readBinFile (dir / "privates.bin")
  let count := readNat bytes 0 4
  let mut privates := (Array.range count).map fun i => readNat bytes (4 + 32 * i) 32
  for (id, v) in ids.zip values do privates := privates.set! id v
  IO.FS.writeBinFile (dir / "privates.bin") (Check.WitnessProgram.privatesBytes privates)
  IO.FS.writeBinFile (dir / "publics.bin") (Check.WitnessProgram.privatesBytes pubs.toArray)
  IO.FS.writeFile (dir / "publics.txt") (String.intercalate "\n" (pubs.map toString) ++ "\n")
  progress s!"wrote {ids.length} plain private inputs and {pubs.length} public values \
    ({← since start} ms)"
  return 0

def run (name : String) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let p := parameters
  let failures := hypothesisFailures p
  progress s!"hypotheses: {if failures.isEmpty then "OnCurve and SinsemillaDefined hold"
    else s!"{failures.length} fail, first {failures.take 5}"} ({← since start} ms)"
  let a := arrays p
  progress s!"tables: {a.spend.size + a.nullifier.size + a.ivkBlinder.size +
    a.noteBlinder.size} window, {a.positions.size} position, 2 start ({← since start} ms)"
  for (what, ours, theirs) in samples p a do
    unless ours == theirs do
      IO.eprintln s!"{what}: the array differs from the definition"
      return 1
  progress s!"samples: {(samples p a).length} entries equal the definitions' ({← since start} ms)"
  let some S := part (tables p a) name
    | IO.eprintln "usage: export-joinsplit fixed|ivk|keys|pair|all"; return 2
  progress s!"assembled: {S.regions.size} regions, {S.copyConstraints.length} copy constraints, \
    errors {S.errors.length}, privatesHomed {S.privatesHomed} ({← since start} ms)"
  unless S.errors.isEmpty do IO.eprintln s!"errors: {S.errors.take 5}"
  unless S.privatesHomed do
    let missing := unhomed (partLog (tables p a) name)
    IO.eprintln s!"{missing.length} private inputs no call takes whole, first ten:"
    for (id, w, path, readers) in missing.take 10 do
      IO.eprintln s!"  private {id} ({w} bits), made in {path}, read by {readers}"
  let mut bits := 0
  let mut rows := 0
  for r in S.regions do
    let (b, w) := regionSize r
    bits := bits + b * r.invocations
    rows := rows + w * r.invocations
    progress s!"  {r.name}: {r.invocations} × ({b} bits, {w} rows)"
  progress s!"total: {bits} committed bits ({(bits + 63) / 64} words), {rows} rows"
  match S.lower with
  | none => IO.eprintln s!"the circuit does not lower ({← since start} ms)"; return 1
  | some C =>
    progress s!"lowered: {C.regions.size} regions, {C.ioChecks.size} I/O checks, word_log \
      {C.wordLog}, gate_log {C.gateLog} ({← since start} ms)"
  return 0

end Check.JoinSplitWitness

def main (args : List String) : IO UInt32 :=
  match args with
  | [name] => Check.JoinSplitWitness.run name
  | [name, "export", dir] => Check.JoinSplitWitness.runExport name dir
  | [name, "check", dir] => Check.JoinSplitWitness.runCheck name dir
  | [name, "checkio", dir] => Check.JoinSplitWitness.runCheck name dir false
  | ["prepare", dir] => Check.JoinSplitWitness.runPrepare dir
  | _ => do IO.eprintln "usage: export-joinsplit fixed|ivk|keys|pair|all"; return 2
