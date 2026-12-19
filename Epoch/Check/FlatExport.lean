import Epoch.Check.HashCircuit
import Epoch.Check.Witness
import Epoch.Check.Bytes
import Epoch.Check.Circuit

/-!
# Export a lowered circuit in ShieldedLabs/epoch-joinsplit's flat kernel format

`lake exe export-flat DIR HASHES` writes the hash circuit of `Check.HashCircuit`, lowered, and
an honest witness of it in the flat `IWK1` kernel format of ShieldedLabs/epoch-joinsplit
(`lean/Circuit/Export.lean` and `src/r1cs/circuit/kernel.rs`), so that its inner prover can be
run on our circuit: `DIR/flat.iwk` (the kernel) and `DIR/flat.wit` (all `2 ^ word_log` witness
words, 64-bit little-endian). `lake exe export-flat DIR HASHES check` also decides with
`System.check` that the witness satisfies our lowered system before writing.

How our chip system maps to theirs:
- Words. Their word 0 holds the constant one at bit 0 and their public words follow it; ours
  has public words apart. Word 0 is the unit, words `1` to `P` are our `P` public words, and our
  witness follows from word `offset`, the first multiple of our largest invocation at or above
  `1 + P`, so every region keeps its alignment. `public_words` is `1 + P`.
- Chips. One chip definition and one group per region, in order: `used_words` is the words its
  committed vectors take, `word_stride_log` and `packet_log` our `wordLog` and `gateLog`.
  `input_bits` and `priv_slots` are zero, `local_bits` is `64 * used_words`; the output bus,
  call sites, steps and call tree are empty: its inner prover reads none of them.
- Rows. Our gate `g` is their packet `g`, and its lane `k` their row `64 * g + k`. A lane's form
  is a set of (word, bit) references and a constant bit; their row is the pins of those
  references, `64 * word + bit + 1`, with pin 0 (the unit) first when the constant is set, sorted
  and with pairs cancelled.
- Copies. Each I/O check is one port: the constant is the port's mask, and every bit a chip port
  or the public operand places at a lane is grouped into runs (one word, consecutive bits to
  consecutive lanes). A public bit of word `j` is a run on word `1 + j`. Whole words stay runs
  (their prover gives a 64-bit run the same channel as a whole word), so `whole_ports` is zero.
  `port_log` is at least 7, as their prover requires.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization R1CS

namespace Check.FlatExport

open Check.Bytes Check.HashCircuit Check.Witness

/-! ## The kernel -/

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
  -- Sort by word, then by lane minus bit, then by bit: a run's bits are then consecutive.
  let key := fun (t : Nat × Nat × Nat) => (t.2.1 * 128 + (t.1 + 64 - t.2.2)) * 64 + t.2.2
  let keys := cancelPairs (bits.map key)
  let mut runs : Array (Nat × Nat × Nat × Nat) := #[]
  for k in keys do
    let bit := k % 64
    let diagonal := k / 64 % 128
    let word := k / 64 / 128
    let lane := diagonal + bit - 64
    match runs.back? with
    | some (w, s, l, n) =>
      if w == word && s + n == bit && l + n == lane then runs := runs.pop.push (w, s, l, n + 1)
      else runs := runs.push (word, bit, lane, 1)
    | none => runs := runs.push (word, bit, lane, 1)
  return runs

/-- The flat kernel of `C`, lowered from `S`, with our witness at word `offset` and its word and
port logs; and the number of runs. -/
def kernel (S : Circuit) (C : ChipSystem) (offset wordLog portLog : Nat) : ByteArray × Nat :=
  Id.run do
  let mut b := "IWK1".toUTF8
  for v in [1 + C.publicWords, wordLog, C.gateLog, portLog, 0, C.ioChecks.size, 0] do
    b := putU32 b v
  b := putU32 b C.regions.size
  for (reg, i) in C.regions.zipIdx do
    let used := (blocksEnd 0 (S.regions[i]!).chip.committedWidths + 63) / 64
    b := putString b reg.chip.name
    for v in [used, reg.chip.wordLog, reg.chip.gateLog, 0, 64 * used, 0] do b := putU32 b v
    for side in [Side.a, .b, .c] do b := putSide b reg.chip side
    -- Output bus, call sites and steps: none.
    for _ in [0, 1, 2] do b := putU32 b 0
  b := putU32s b (Array.range C.regions.size)
  b := putU32 b C.regions.size
  for (reg, i) in C.regions.zipIdx do
    for v in [i, reg.invocations, offset + reg.wordBase, reg.gateBase] do b := putU32 b v
  -- No call tree.
  b := putU32 b 0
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
    let runs := runsOf bits
    runCount := runCount + runs.size
    b := putU32 (putU32 (putU64 b mask.toNat) 0) runs.size
    for (word, source, lane, length) in runs do
      b := putU8 (putU8 (putU8 (putU8 (putU32 b word) source) lane) length) 0
  return (b, runCount)

/-- Their witness: the unit, the public words, then ours from word `offset`, in `2 ^ wordLog`
little-endian words. -/
def witnessBytes (publics : Array Word) (words : Array UInt64) (offset wordLog : Nat) :
    ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (8 * 2 ^ wordLog)
  b := putU64 b 1
  for w in publics do b := putU64 b w.toNat
  for _ in [1 + publics.size:offset] do b := putU64 b 0
  for w in words do b := putU64 b w.toNat
  for _ in [offset + words.size:2 ^ wordLog] do b := putU64 b 0
  return b

def run (dir : System.FilePath) (hashes : Nat) (check : Bool) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let S := assemble (circuit hashes) fun _ => []
  let some C := S.lower | IO.eprintln s!"the circuit does not lower: {S.errors}"; return 1
  progress s!"lowered: {C.regions.size} regions, {C.ioChecks.size} checks ({← since start} ms)"
  let values := privateValues hashes
  let a := assignment (circuit hashes) (fun _ => []) (fun id => (values.getD id 0).testBit)
    fun _ _ => false
  progress s!"calls: {(a.vec ⟨0, 0, 0⟩ 0)} ({← since start} ms)"
  let words := witnessWords S C a
  let publics := assembledPublicWords C a
  progress s!"witness: {words.size} words ({← since start} ms)"
  if check then
    let W : Witness C.wordLog := fun i => BitVec.ofNat 64 (words[i.val]!).toNat
    unless C.toSystem.check (Check.publicInput C publics) W do
      IO.eprintln "the witness does not satisfy our system"; return 1
    IO.println "our system accepts the witness"
  let largest := C.regions.foldl (fun m r => max m r.chip.numWords) 1
  let offset := largest * ((1 + C.publicWords + largest - 1) / largest)
  let wordLog := ceilLog2 (offset + words.size)
  let portLog := max 7 (ceilLog2 C.ioChecks.size)
  let (bytes, runs) := kernel S C offset wordLog portLog
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "flat.iwk") bytes
  IO.FS.writeBinFile (dir / "flat.wit") (witnessBytes publics words offset wordLog)
  IO.println s!"regions={C.regions.size} public_words={1 + C.publicWords} offset={offset} \
    word_log={wordLog} packet_log={C.gateLog} port_log={portLog} ports={C.ioChecks.size} \
    runs={runs} kernel_bytes={bytes.size} ({← since start} ms)"
  return 0

end Check.FlatExport

def main (args : List String) : IO UInt32 :=
  match args with
  | [dir, hashes] => Check.FlatExport.run dir hashes.toNat! false
  | [dir, hashes, "check"] => Check.FlatExport.run dir hashes.toNat! true
  | _ => do IO.eprintln "usage: export-flat DIR HASHES [check]"; return 2
