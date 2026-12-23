import Epoch.Check.VK
import Epoch.Check.Export
import Epoch.Examples.Chains
import Epoch.Examples.MerklePath
import Epoch.Examples.ValueBalance

/-!
# Check: the exported verifying keys

`lake exe check-vk [fields] CIRCUIT FILE`, where `CIRCUIT` is `merkle N`, `balance N`,
`chains` or `transaction-without-spend-authority N`, reads the bytes of `FILE` back and runs `VK.check` on them, whose theorem
(`VK.check_decodes`) then says the file is a system satisfied exactly as the circuit's is. With `EPOCH_EXPORT_FOR_PROVER` set, the file is an export made with it.

With `fields`, it also changes the file one field at a time, each number up by one and down by
one, and requires the check to refuse the file. Of a long list it changes the first, middle and
last. A few changes leave the system what it was, and may be accepted; they are listed when they
are: more or fewer checks of nothing, a word more in a call that nothing reads, another distance
between the calls of a chip called once, and another place or number of calls for a chip whose
rows are all empty.

It takes only the exporter's bytes for the circuit, and compares them before `VK.check` reads
anything: a system has other encodings that the check accepts, and whose meaning the theorem
covers as well, but one encoding is what a digest of the key names, and a file of another size
is refused without being read. `balance N` is taken only for `0 < N < 2 ^ 63`, where its theorem
is, and the transaction only for 2, 4, 8 and 16 Actions, which the specification allows. The layout checked is the prover's, `forProver`, where `EPOCH_EXPORT_FOR_PROVER` is set, as
for `export-circuit`.

`lake exe check-vk list FILE OUT` writes to `OUT` the constraints read from `FILE`, which
`tools/reference-witness` compares with those the reference verifier's loader holds.
-/

namespace Check.VKFile

open Arithmetization VK

/-- A number in a file. -/
structure Field where
  /-- What it is. -/
  name   : String
  /-- Its first byte. -/
  offset : Nat
  /-- Its bytes: one or four. -/
  width  : Nat
  /-- Whether a change may leave the system the same, and be accepted. -/
  free   : Bool

/-- Reads a file as `VK.readFile` does, noting its fields. -/
abbrev Walk := StateT (Array Field) Reader

/-- Reads a number of four bytes, noting it as `name`. -/
def note (name : String) (free := false) : Walk Nat := do
  modify (·.push { name, offset := ← (get : Reader Nat), width := 4, free })
  u32

/-- Reads a byte, noting it as `name`. -/
def noteByte (name : String) : Walk Unit := do
  modify (·.push { name, offset := ← (get : Reader Nat), width := 1, free := false })
  discard u8

/-- Passes over `n` bytes. -/
def skip (n : Nat) : Walk Unit := do set ((← (get : Reader Nat)) + n)

/-- Whether place `i` of a list of `n` is its first, middle or last. -/
def sampled (i n : Nat) : Bool := i == 0 || i == n / 2 || i + 1 == n

/-- Reads a list of numbers, noting its length and, of its numbers, the first, middle and
last. Returns its length. -/
def noteList (name : String) : Walk Nat := do
  let n ← note s!"{name}: length"
  for i in [0:n] do
    if sampled i n then discard (note s!"{name} {i} of {n}") else skip 4
  return n

/-- Reads a chip, noting its fields, and returns whether its rows are all empty. -/
def noteChip (chip : Nat) : Walk Bool := do
  let of (field : String) := s!"chip {chip}: {field}"
  discard (note (of "words used") (free := true))
  discard (note (of "log2 of the stride"))
  discard (note (of "log2 of the gates"))
  let mut pins := 0
  for side in ["a", "b", "c"] do
    discard (noteList (of s!"side {side}, offset"))
    pins := pins + (← noteList (of s!"side {side}, pin"))
  return pins == 0

/-- Reads copy check `i`, noting its fields. -/
def noteCheck (i : Nat) : Walk Unit := do
  let of (field : String) := s!"copy check {i}: {field}"
  discard (note (of "constant, low half"))
  discard (note (of "constant, high half"))
  discard (noteList (of "whole word"))
  for run in [0:← note (of "runs")] do
    discard (note (of s!"run {run}, word"))
    for field in ["source", "lane", "length", "zero"] do noteByte (of s!"run {run}, {field}")

/-- Reads a file, noting its fields. -/
def noteFile : Walk Unit := do
  for field in ["magic number", "words of the public input", "log2 of the words",
      "log2 of the gates"] do
    discard (note field)
  discard (note "log2 of the copy checks" (free := true))
  let mut empty := #[]
  for i in [0:← note "chips"] do empty := empty.push (← noteChip i)
  for i in [0:← note "regions"] do
    let chip ← note s!"region {i}: chip"
    let free := empty.getD chip false
    let calls ← note s!"region {i}: calls" free
    discard (note s!"region {i}: first word" free)
    discard (note s!"region {i}: first gate" free)
    if calls == 1 then
      let stride := s!"chip {chip}: log2 of the stride"
      modify (·.map fun f => if f.name == stride then { f with free := true } else f)
  let checks ← note "copy checks"
  for i in [0:checks] do
    if sampled i checks then noteCheck i
    else skip 8; skip (4 * (← u32)); skip (8 * (← u32))

/-- `bytes` with the field changed by `change`, if its number stays in range. -/
def Field.set (field : Field) (bytes : ByteArray) (change : Nat → Option Nat) :
    Option ByteArray := do
  let places := List.range field.width
  let old := places.foldl (fun n k => n + (bytes[field.offset + k]!).toNat * 2 ^ (8 * k)) 0
  let new ← change old
  guard (new < 2 ^ (8 * field.width))
  return places.foldl (fun b k => b.set! (field.offset + k) (new / 2 ^ (8 * k)).toUInt8) bytes

/-- Changes `bytes`, which are the key of `circuit`, one field at a time, and says whether each
was refused as it must be. -/
def checkFields (circuit : Circuit) (forProver : Bool) (bytes : ByteArray) : IO Bool := do
  let some ((_, fields), _) := noteFile #[] bytes 0
    | IO.eprintln "the file's fields could not be read"; return false
  let mut ok := true
  let mut refused := 0
  let mut passed := 0
  let tasks := fields.map fun field =>
    (field, [("up", fun n => some (n + 1)),
        ("down", fun n => if n = 0 then none else some (n - 1))].map fun (how, change) =>
      (how, Task.spawn fun _ => (field.set bytes change).map (check circuit forProver)))
  for (field, changes) in tasks do
    for (how, task) in changes do
      if let some accepted := task.get then
        if accepted && field.free then
          IO.println s!"the same system: {field.name}, {how} by one"
        else if accepted then
          ok := false
          IO.eprintln s!"{field.name}, {how} by one: accepted"
        if accepted then passed := passed + 1 else refused := refused + 1
  for (what, changed) in [("a byte more", bytes.push 0),
      ("a byte less", bytes.extract 0 (bytes.size - 1))] do
    if check circuit forProver changed then
      ok := false
      IO.eprintln s!"{what}: accepted"
  IO.println s!"{fields.size} fields: {refused} changes refused, {passed} accepted"
  return ok

/-- Appends a number as `width` bytes, the lowest first. -/
def push (width : Nat) (bytes : ByteArray) (n : Nat) : ByteArray :=
  (List.range width).foldl (fun b k => b.push (n / 2 ^ (8 * k)).toUInt8) bytes

/-- A pin's number in the format. -/
def pinNumber {used : Nat} : Pin used → Nat
  | .unit => 0
  | .bit word bit => 64 * word.val + bit.val + 1

/-- The bits a copy check reads, each as one number of its lane, word and bit, in order, without
the pairs that cancel. -/
def bitsRead {wordLog : Nat} (check : VK.Check wordLog) : Array Nat := Id.run do
  let mut all := #[]
  for run in check.runs do
    for i in [0:run.length] do
      all := all.push ((run.lane + i) * 2 ^ 38 + run.word.val * 64 + run.source + i)
  let mut out := #[]
  for n in all.qsort (· < ·) do
    out := if out.back? == some n then out.pop else out.push n
  return out

/-- The constraints of a file, as bytes: its sizes, then each region with its chip's rows, then
each copy check's constant and the bits it reads. Numbers are of 4 bytes, and a check's of 8. -/
def listing (file : File) : ByteArray := Id.run do
  let mut out := [file.publicWords, file.wordLog, file.gateLog, file.copyLog,
    file.regions.size].foldl (push 4) .empty
  for r in file.regions do
    out := [r.chip.strideLog, r.chip.gateLog, r.calls, r.wordBase, r.gateBase].foldl (push 4) out
    for rows in [r.chip.a, r.chip.b, r.chip.c] do
      for row in rows do
        out := row.foldl (fun b p => push 4 b (pinNumber p)) (push 4 out row.size)
  out := push 4 out file.checks.size
  for c in file.checks do
    let read := bitsRead c
    out := read.foldl (push 8) (push 4 (push 8 out c.const.toNat) read.size)
  return out

/-- Writes the constraints read from `file` to `out`. -/
def list (file out : String) : IO UInt32 := do
  let some (read, _) := readFile (← IO.FS.readBinFile file) 0
    | IO.eprintln s!"{file}: not a verifying key"; return 1
  IO.FS.writeBinFile out (listing read)
  return 0

/-- The bytes the exporter writes as the verifying key of `circuit`, as `writeCircuit` does. -/
def canonical (circuit : Circuit) (forProver : Bool) : Option ByteArray := do
  let C ← circuit.compile
  let portLog := max 7 (ceilLog2 C.ioChecks.size)
  let (key, _) := Check.Export.verifyingKey C circuit.tables.layouts
    (C.publicWords + exportPad C forProver) (exportOffset C forProver) (exportWordLog C forProver)
    portLog
  return key

/-- Runs the check. -/
def main (args : List String) : IO UInt32 := do
  if let ["list", file, out] := args then return ← list file out
  let (fields, args) := match args with
    | "fields" :: rest => (true, rest)
    | _ => (false, args)
  let found : Option (Circuit × String) := match args with
    | ["merkle", n, file] => n.toNat?.map fun n => (Examples.MerklePath.circuit n, file)
    | ["balance", n, file] => n.toNat?.bind fun n =>
        if 0 < n && n < 2 ^ 63 then some (Examples.ValueBalance.circuit n, file) else none
    | ["chains", file] => some (Examples.Chains.circuit, file)
    | ["transaction-without-spend-authority", n, file] => n.toNat?.bind fun n =>
        if n ∈ Check.Transaction.allowed then
          some (TransactionWithoutSpendAuthority.circuit n, file) else none
    | _ => none
  let some (circuit, file) := found | do
    IO.eprintln "usage: check-vk [fields] merkle N FILE | balance N FILE (0 < N < 2^63) | \
      chains FILE | transaction-without-spend-authority N FILE (N = 2, 4, 8, 16)\n  or: check-vk list FILE OUT"
    return 2
  let forProver := (← IO.getEnv "EPOCH_EXPORT_FOR_PROVER").isSome
  let start ← IO.monoMsNow
  let some expected := canonical circuit forProver
    | IO.eprintln "the circuit does not compile"; return 1
  let size := (← System.FilePath.metadata file).byteSize
  if size != expected.size.toUInt64 then
    IO.println s!"{file}: {size} bytes, not the {expected.size} of the circuit's verifying key"
    return 1
  let bytes ← IO.FS.readBinFile file
  if bytes.data != expected.data then
    IO.println s!"{file}: not the exporter's encoding of the circuit's verifying key"
    return 1
  let ok := check circuit forProver bytes
  IO.println s!"{file}: {bytes.size} bytes, the circuit's verifying key: {ok}"
  IO.println s!"({(← IO.monoMsNow) - start} ms)"
  if !ok then return 1
  if fields then
    if !(← checkFields circuit forProver bytes) then return 1
  return 0

end Check.VKFile
