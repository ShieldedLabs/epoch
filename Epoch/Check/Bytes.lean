/-!
# Writing binary files, and timing

Little-endian writers for the export programs, and their progress lines.
-/

namespace Check.Bytes

/-! ## Bytes -/

def putU8 (b : ByteArray) (v : Nat) : ByteArray := b.push v.toUInt8

def putU32 (b : ByteArray) (v : Nat) : ByteArray :=
  b |>.push (v % 256).toUInt8 |>.push (v / 2 ^ 8 % 256).toUInt8
    |>.push (v / 2 ^ 16 % 256).toUInt8 |>.push (v / 2 ^ 24 % 256).toUInt8

def putU64 (b : ByteArray) (v : Nat) : ByteArray := putU32 (putU32 b (v % 2 ^ 32)) (v / 2 ^ 32)

def putString (b : ByteArray) (s : String) : ByteArray := putU32 b s.utf8ByteSize ++ s.toUTF8

def putU32s (b : ByteArray) (xs : Array Nat) : ByteArray := xs.foldl putU32 (putU32 b xs.size)

/-- `xs` sorted, with each value that occurs twice dropped twice: a set under XOR. -/
def cancelPairs (xs : Array Nat) : Array Nat := Id.run do
  let sorted := xs.qsort (· < ·)
  let mut out : Array Nat := #[]
  for v in sorted do
    if out.back? == some v then out := out.pop else out := out.push v
  return out


/-- Milliseconds since `start`. -/
def since (start : Nat) : IO Nat := do return ((← IO.monoNanosNow) - start) / 1000000

/-- Print `line` and flush, so that progress shows in a file. -/
def progress (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

end Check.Bytes
