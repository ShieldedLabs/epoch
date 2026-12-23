/-!
# Pack a circuit's two files into the reference's one

**To be deleted.** ShieldedLabs/epoch-joinsplit loads a circuit from one file, in its `IWK1`
format, that interleaves what its verifier checks with what its prover computes. The exporter
writes the two apart (`Epoch/Check/Export.lean`). Until the reference's loader reads those,
`lake exe pack-iwk1 DIR/NAME ...` makes `DIR/NAME.iwk` of `DIR/NAME.vk` and `DIR/NAME.pk`, by
copying their bytes in the order it expects.

Nothing may import this but `Main/Pack.lean`. When the loader reads the two files, delete both,
`pack-iwk1` in `lakefile.toml`, the digests of packed files in
`tools/reference-prove/transaction-without-spend-authority.keys` and `signatures.packed.key`, and
the lines of the workflow and of `tools` that name them.

No theorem is about a packed file. That it has the constraints of the verifying key is tested:
`tools/reference-witness` compares what the reference loads from it with what Lean reads from the
key.
-/

namespace Check.Pack

/-- Reads from bytes, at a position it moves, or fails. -/
abbrev Cut := ReaderT ByteArray (StateT Nat Option)

/-- The next `n` bytes. -/
def take (n : Nat) : Cut ByteArray := fun b i =>
  if i + n ≤ b.size then some (b.extract i (i + n), i + n) else none

/-- A number of 4 bytes, and the bytes. -/
def number : Cut (Nat × ByteArray) := do
  let b ← take 4
  return (b.data.foldr (fun byte n => byte.toNat + 256 * n) 0, b)

/-- A number, then that many times `size` bytes. -/
def items (size : Nat) : Cut ByteArray := do
  let (n, b) ← number
  return b ++ (← take (n * size))

/-- What is left. -/
def rest : Cut ByteArray := do take ((← read).size - (← get))

/-- Takes `magic` off the front. -/
def expect (magic : String) : Cut Unit := do
  if (← take magic.utf8ByteSize).data != magic.toUTF8.data then failure

/-- What a verifying key holds: its four sizes; each chip's sizes, and its three sides; the
regions; and the number of copy checks, and the checks with it. -/
def cutKey : Cut (ByteArray × Array (ByteArray × ByteArray) × ByteArray × ByteArray × ByteArray) := do
  expect "EVK1"
  let sizes ← take 16
  let mut chips := #[]
  for _ in [0:(← number).1] do
    let chip ← take 12
    let mut sides := .empty
    for _ in [0:6] do sides := sides ++ (← items 4)
    chips := chips.push (chip, sides)
  let regions ← items 16
  let count := (← read).extract (← get) ((← get) + 4)
  return (sizes, chips, regions, count, ← rest)

/-- What a prover's file holds: each chip's name, its sizes and its witness program; the region
of each chip; and the tree of calls. -/
def cutProver : Cut (Array (ByteArray × ByteArray × ByteArray) × ByteArray × ByteArray) := do
  expect "EPK1"
  let mut chips := #[]
  for _ in [0:(← number).1] do
    chips := chips.push (← items 1, ← take 12, ← take (← number).1)
  return (chips, ← items 4, ← rest)

/-- The `IWK1` file of a verifying key and a prover's file. Of its three counts of copies, the
second is their number, and the others are of kinds the exporter does not write. -/
def pack (key prover : ByteArray) : Option ByteArray := do
  let ((sizes, chips, regions, count, checks), _) ← cutKey key 0
  let ((programs, order, tree), _) ← cutProver prover 0
  guard (chips.size == programs.size)
  let none' := ByteArray.mk #[0, 0, 0, 0]
  let mut b := "IWK1".toUTF8 ++ sizes ++ none' ++ count ++ none' ++ order.extract 0 4
  for ((chip, sides), (name, bits, program)) in chips.zip programs do
    b := b ++ name ++ chip ++ bits ++ sides ++ program
  return b ++ order ++ regions ++ tree ++ checks

/-- `pack-iwk1 DIR/NAME ...`. -/
def main (stems : List String) : IO UInt32 := do
  for stem in stems do
    let some packed := pack (← IO.FS.readBinFile s!"{stem}.vk") (← IO.FS.readBinFile s!"{stem}.pk")
      | IO.eprintln s!"{stem}: not a verifying key and a prover's file"; return 1
    IO.FS.writeBinFile s!"{stem}.iwk" packed
  return 0

end Check.Pack
