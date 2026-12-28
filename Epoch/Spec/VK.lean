import Epoch.Spec.R1CS

/-!
# What a verifying key's bytes mean

A verifying key is the constraints a verifier checks, and nothing else: every byte is in the
system or is checked, and none is skipped. `readSystem` says what system the bytes are, so that a
theorem can be about them. Whatever is out of place is refused: no reference is dropped, and
nothing missing has a default.

The constraints are encoded as in the `IWK1` format of ShieldedLabs/epoch-joinsplit, and this is
written from its loader and evaluator, to return the system its verifier evaluates on them, up to
where the regions are, for a public input that begins with the unit, whose value is one. That it
does is for a person to judge, and is tested by `tools/reference-witness`, which compares the
constraints their loader holds with those read here.

Their verifier moves every region to a place of its choosing, and may put other things in the
words between one call's and the next's that no call uses. That renames the words of the
witness, and so changes nothing of what is accepted, as long as every word read is public or
used by one call of one region. The four checks marked (R) say so. Their code does not make all
of them, so none is to be removed.

The fields, in order. Numbers are 4 bytes, little-endian, unless said otherwise.

| Field | Here |
|---|---|
| `EVK1` | checked |
| words of the public input: the unit, the public words, padding | in the system; at least one |
| log2 of the vector's words, of the gates, of the copy checks | in the system; at most 32 |
| the number of chips, then each chip: | |
| - the words a call uses | checked: at least one, and (R) every word a row reads is among them |
| - log2 of the words from one call to the next | in the system; checked to hold the words used |
| - log2 of a call's gates | in the system; at most 32 |
| - sides `a`, `b`, `c`: row offsets, then pins | in the system; offsets checked to divide the pins among the rows, and a row's pins to increase strictly |
| the number of regions, then each region: | |
| - its chip | in the system; checked to be there |
| - its calls | in the system; at least one |
| - its first word | in the system; checked to be even, (R) past the public input, and to leave its calls inside the vector and (R) apart from other regions' |
| - its first gate | in the system; checked to be a multiple of a call's gates, and to leave its calls inside the gates and apart from other regions' |
| the number of copy checks, then each check: | at most the copy checks there are |
| - its constant, 8 bytes | in the system |
| - whole words | in the system; checked (R) to be public, or a word some call uses |
| - runs: word, then source bit, lane, length, and zero, a byte each | in the system; the word checked as a whole word is, the run to be at least one bit and inside its word and the check, and the last byte to be zero |
| nothing more | checked |

Pin 0 is the unit, and pin `64 w + b + 1` is bit `b` of a call's word `w`.
-/

namespace VK

open R1CS

/-! ## The constraints a file holds -/

/-- What a row reads: the unit, or a bit of a word its call uses. -/
inductive Pin (used : Nat) where
  /-- The unit, whose value is one. -/
  | unit
  /-- Bit `bit` of the call's word `word`. -/
  | bit (word : Fin used) (bit : Lane)

/-- One side of a chip's gates: the pins of each row, 64 rows to a gate. A row's value is the XOR
of its pins. -/
abbrev Rows (used gateLog : Nat) := Vector (Array (Pin used)) (2 ^ gateLog * 64)

/-- A chip: the rows of one call of it. -/
structure Chip where
  /-- The words a call uses. -/
  used      : Nat
  /-- The base-2 logarithm of the words from one call to the next. -/
  strideLog : Nat
  /-- A call's words are apart from the next's. -/
  fits      : used ≤ 2 ^ strideLog
  /-- The base-2 logarithm of a call's gates. -/
  gateLog   : Nat
  /-- The left operands. -/
  a         : Rows used gateLog
  /-- The right operands. -/
  b         : Rows used gateLog
  /-- The outputs. -/
  c         : Rows used gateLog

/-- Consecutive calls of one chip, in a vector of `2 ^ wordLog` words. -/
structure Region (wordLog : Nat) where
  /-- The chip called. -/
  chip     : Chip
  /-- The number of calls. -/
  calls    : Nat
  /-- The first call's first word. -/
  wordBase : Nat
  /-- The first call's first gate. -/
  gateBase : Nat
  /-- The calls are inside the vector. -/
  inside   : wordBase + calls * 2 ^ chip.strideLog ≤ 2 ^ wordLog

/-- Consecutive bits of one word, at consecutive lanes of a copy check. -/
structure Run (wordLog : Nat) where
  /-- The word of the vector read. -/
  word   : Fin (2 ^ wordLog)
  /-- The first bit read. -/
  source : Nat
  /-- The lane the first bit goes to. -/
  lane   : Nat
  /-- The number of bits. -/
  length : Nat
  /-- The bits are inside the word. -/
  inWord : source + length ≤ 64

/-- A copy check: its runs and its constant XOR to zero. -/
structure Check (wordLog : Nat) where
  /-- The constant. -/
  const : Word
  /-- The bits read. -/
  runs  : Array (Run wordLog)

/-- The constraints a file holds, over a vector of `2 ^ wordLog` words that begins with the
public input. -/
structure File where
  /-- The words of the public input: the unit, the public words and the padding. -/
  publicWords : Nat
  /-- The base-2 logarithm of the vector's words. -/
  wordLog     : Nat
  /-- The base-2 logarithm of the number of gates. -/
  gateLog     : Nat
  /-- The base-2 logarithm of the number of copy checks. -/
  copyLog     : Nat
  /-- The regions. A gate in none of them is zero. -/
  regions     : Array (Region wordLog)
  /-- The copy checks. One past the last is zero. -/
  checks      : Array (Check wordLog)

/-! ## The system they are -/

/-- Bit `bit` of word `word` of the vector, whose first words are the public input. -/
def File.bit (f : File) (word : Fin (2 ^ f.wordLog)) (bit : Lane) :
    BitRef f.publicWords (2 ^ f.wordLog) :=
  if h : word.val < f.publicWords then ⟨.pub ⟨word.val, h⟩, bit⟩ else ⟨.wit word, bit⟩

/-- Word `word` of call `call` of region `r`, in the vector. -/
def Region.word {wordLog : Nat} (r : Region wordLog) (call : Fin r.calls)
    (word : Fin r.chip.used) : Fin (2 ^ wordLog) :=
  ⟨r.wordBase + call.val * 2 ^ r.chip.strideLog + word.val, by
    have next := Nat.mul_le_mul_right (2 ^ r.chip.strideLog) call.isLt
    rw [Nat.succ_mul] at next
    have := word.isLt
    have := r.chip.fits
    have := r.inside
    omega⟩

/-- What a pin of call `call` of region `r` reads in the vector. The unit is bit 0 of word 0. -/
def File.pin (f : File) (r : Region f.wordLog) (call : Fin r.calls) :
    Pin r.chip.used → BitRef f.publicWords (2 ^ f.wordLog)
  | .unit => f.bit ⟨0, Nat.two_pow_pos _⟩ 0
  | .bit word bit => f.bit (r.word call word) bit

/-- Gate `gate` of the system, on the side `side` of the chips, if region `r` has it. -/
def File.gateIn (f : File) (side : (c : Chip) → Rows c.used c.gateLog) (gate : Nat)
    (r : Region f.wordLog) : Option (Operand f.publicWords (2 ^ f.wordLog)) :=
  let gates := 2 ^ r.chip.gateLog
  if h : r.gateBase ≤ gate ∧ (gate - r.gateBase) / gates < r.calls then
    let own : Fin gates := ⟨(gate - r.gateBase) % gates, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    some { lanes := fun k => ((side r.chip)[own.val * 64 + k.val]).map (f.pin r ⟨_, h.right⟩) }
  else none

/-- Gate `gate` of the system, on the side `side` of the chips. -/
def File.gate (f : File) (side : (c : Chip) → Rows c.used c.gateLog) (gate : Nat) :
    Operand f.publicWords (2 ^ f.wordLog) :=
  (f.regions.findSome? (f.gateIn side gate)).getD Operand.zero

/-- What a run puts in lane `k` of its check, if anything. -/
def File.runAt (f : File) (k : Lane) (r : Run f.wordLog) :
    Option (BitRef f.publicWords (2 ^ f.wordLog)) :=
  if h : r.lane ≤ k.val ∧ k.val < r.lane + r.length then
    some (f.bit r.word ⟨r.source + (k.val - r.lane), by have := r.inWord; omega⟩)
  else none

/-- Copy check `p` of the system. -/
def File.copy (f : File) (p : Nat) : Operand f.publicWords (2 ^ f.wordLog) :=
  match f.checks[p]? with
  | some c => { lanes := fun k => c.runs.filterMap (f.runAt k), const := c.const }
  | none => Operand.zero

/-- The system a file holds. -/
def File.system (f : File) : System where
  publicWords := f.publicWords
  wordLog := f.wordLog
  gateLog := f.gateLog
  copyLog := f.copyLog
  a := fun g => f.gate Chip.a g.val
  b := fun g => f.gate Chip.b g.val
  c := fun g => f.gate Chip.c g.val
  copy := fun p => f.copy p.val

/-! ## Reading them -/

/-- Reads from bytes, at a position it moves, or refuses. -/
abbrev Reader := ReaderT ByteArray (StateT Nat Option)

/-- Refuses the file. -/
def refuse {α : Type} : Reader α := fun _ _ => none

/-- Refuses the file unless `c`. -/
def need (c : Bool) : Reader Unit := if c then pure () else refuse

/-- One byte. -/
def u8 : Reader Nat := fun b i => if h : i < b.size then some (b[i].toNat, i + 1) else none

/-- Four bytes, the lowest first. -/
def u32 : Reader Nat := return (← u8) + 2 ^ 8 * (← u8) + 2 ^ 16 * (← u8) + 2 ^ 24 * (← u8)

/-- `n` of what `one` reads. -/
def many {α : Type} (n : Nat) (one : Reader α) : Reader (Array α) := do
  let mut out := #[]
  for _ in [0:n] do out := out.push (← one)
  return out

/-- A number, then that many of what `one` reads. -/
def list {α : Type} (one : Reader α) : Reader (Array α) := do many (← u32) one

/-- Pin number `p` of a chip whose calls use `used` words. -/
def readPin (used p : Nat) : Reader (Pin used) :=
  if p = 0 then return .unit
  else if h : (p - 1) / 64 < used then
    return .bit ⟨(p - 1) / 64, h⟩ ⟨(p - 1) % 64, Nat.mod_lt _ (by decide)⟩
  else refuse

/-- One side of a chip: where each row's pins start and the last's end, then the pins. -/
def readRows (used gateLog : Nat) : Reader (Rows used gateLog) := do
  let offsets ← list u32
  let pins ← list u32
  need (offsets[0]? == some 0 && offsets.back? == some pins.size)
  let mut rows := #[]
  let mut start := 0
  for stop in offsets.toList.drop 1 do
    need (start ≤ stop && stop ≤ pins.size)
    let mut row := #[]
    let mut above := 0
    for p in pins.toSubarray start stop do
      need (above ≤ p)
      row := row.push (← readPin used p)
      above := p + 1
    rows := rows.push row
    start := stop
  if h : rows.size = 2 ^ gateLog * 64 then return ⟨rows, h⟩ else refuse

/-- A chip. -/
def readChip : Reader Chip := do
  let used ← u32
  let strideLog ← u32
  let gateLog ← u32
  need (strideLog ≤ 32 && gateLog ≤ 32 && 0 < used)
  let a ← readRows used gateLog
  let b ← readRows used gateLog
  let c ← readRows used gateLog
  if fits : used ≤ 2 ^ strideLog then return { used, strideLog, fits, gateLog, a, b, c }
  else refuse

/-- The word past a region's last. -/
def Region.wordEnd {wordLog : Nat} (r : Region wordLog) : Nat :=
  r.wordBase + r.calls * 2 ^ r.chip.strideLog

/-- The gate past a region's last. -/
def Region.gateEnd {wordLog : Nat} (r : Region wordLog) : Nat :=
  r.gateBase + r.calls * 2 ^ r.chip.gateLog

/-- Two regions share no word and no gate. -/
def Region.apart {wordLog : Nat} (r s : Region wordLog) : Bool :=
  (r.wordEnd ≤ s.wordBase || s.wordEnd ≤ r.wordBase) &&
    (r.gateEnd ≤ s.gateBase || s.gateEnd ≤ r.gateBase)

/-- Whether word `word` of the vector is one that a call of the region uses. -/
def Region.uses {wordLog : Nat} (r : Region wordLog) (word : Nat) : Bool :=
  r.wordBase ≤ word && word < r.wordEnd &&
    (word - r.wordBase) % 2 ^ r.chip.strideLog < r.chip.used

/-- A region of one of `chips`, past the public input. -/
def readRegion (chips : Array Chip) (publicWords wordLog gateLog : Nat) :
    Reader (Region wordLog) := do
  let some chip := chips[← u32]? | refuse
  let calls ← u32
  let wordBase ← u32
  let gateBase ← u32
  need (0 < calls && publicWords ≤ wordBase && wordBase % 2 == 0)
  need (gateBase % 2 ^ chip.gateLog == 0 && gateBase + calls * 2 ^ chip.gateLog ≤ 2 ^ gateLog)
  if inside : wordBase + calls * 2 ^ chip.strideLog ≤ 2 ^ wordLog then
    return { chip, calls, wordBase, gateBase, inside }
  else refuse

/-- Word number `word` of the vector, which is public or one that a call uses. -/
def readWord {wordLog : Nat} (publicWords : Nat) (regions : Array (Region wordLog)) :
    Reader (Fin (2 ^ wordLog)) := do
  let word ← u32
  need (word < publicWords || regions.any (·.uses word))
  if h : word < 2 ^ wordLog then return ⟨word, h⟩ else refuse

/-- A copy check: its constant, the whole words it reads, then its runs. -/
def readCheck {wordLog : Nat} (publicWords : Nat) (regions : Array (Region wordLog)) :
    Reader (Check wordLog) := do
  let low ← u32
  let high ← u32
  let words ← list do
    return { word := ← readWord publicWords regions, source := 0, lane := 0, length := 64,
             inWord := by decide }
  let runs ← list do
    let word ← readWord publicWords regions
    let source ← u8
    let lane ← u8
    let length ← u8
    need ((← u8) == 0 && 0 < length && lane + length ≤ 64)
    if inWord : source + length ≤ 64 then return { word, source, lane, length, inWord } else refuse
  return { const := BitVec.ofNat 64 (low + 2 ^ 32 * high), runs := words ++ runs }

/-- A file. -/
def readFile : Reader File := do
  need ((← many 4 u8) == #[0x45, 0x56, 0x4B, 0x31])
  let publicWords ← u32
  let wordLog ← u32
  let gateLog ← u32
  let copyLog ← u32
  need (0 < publicWords && wordLog ≤ 32 && gateLog ≤ 32 && copyLog ≤ 32)
  let chips ← list readChip
  let regions ← list (readRegion chips publicWords wordLog gateLog)
  need (regions.toList.Pairwise fun r s => r.apart s)
  let checks ← list (readCheck publicWords regions)
  need (checks.size ≤ 2 ^ copyLog)
  need ((← read).size == (← get))
  return { publicWords, wordLog, gateLog, copyLog, regions, checks }

/-- **The system a verifying key's bytes are**, if they are one. -/
def readSystem (bytes : ByteArray) : Option System :=
  (readFile bytes 0).map fun (file, _) => file.system

end VK
