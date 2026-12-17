/-!
# 64-Bit R1CS

Spec separating **proof systems** from **circuit definitions** via R1CS.
Proofs about circuit satisfaction live in `Epoch/Proofs/R1CS.lean`.
-/

namespace R1CS

/-! ## 1. Word-Based R1CS

A statement (`PublicInput`) is held directly by the verifier, while a private `Witness`
consists of `2 ^ wordLog` 64-bit words starting at word `0`. The affine maps `a`, `b`,
`c`, and `copy` map `(pub, W)` (plus virtual 64-bit constants) to 64-bit operand words.
Gate checks require `a(pub, W) &&& b(pub, W) = c(pub, W)`, and copy checks require
`copy(pub, W) = 0`.
-/

/-- A 64-bit word: the unit of the public input, the witness and every operand. -/
abbrev Word := BitVec 64
/-- One of a word's 64 bit positions, `0` being the least significant. -/
abbrev Lane := Fin 64

/-- Public input words held directly by the verifier. -/
abbrev PublicInput (numWords : Nat) := Fin numWords → Word

/-- Private witness of `2 ^ wordLog` 64-bit words. -/
abbrev Witness (wordLog : Nat) := Fin (2 ^ wordLog) → Word

/-- Pack 64 lane booleans (`0` = LSB) into a 64-bit `Word`. -/
def pack64 (lane : Lane → Bool) : Word :=
  (BitVec.ofBoolListLE (List.ofFn lane)).cast List.length_ofFn

/-- In-bounds reference to a 64-bit word in either the public input or the private witness. -/
inductive WordRef (pubWords numWords : Nat) where
  /-- Word `word` of the public input. -/
  | pub (word : Fin pubWords)
  /-- Word `word` of the private witness. -/
  | wit (word : Fin numWords)
  deriving DecidableEq, Repr

/-- In-bounds reference to a single bit `(word, bit)` in either `pub` or `W`. -/
structure BitRef (pubWords numWords : Nat) where
  /-- The word the bit lies in. -/
  word : WordRef pubWords numWords
  /-- The bit's position within that word. -/
  bit  : Lane
  deriving DecidableEq, Repr

/-- Read `ref` from `pub` or `W`. -/
def readBit {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (ref : BitRef pubWords (2 ^ wordLog)) : Bool :=
  match ref.word with
  | .pub i => (pub i).getLsbD ref.bit.val
  | .wit w => (W w).getLsbD ref.bit.val

/-- Witness or public bit references to XOR for one output lane. -/
abbrev BitForm (pubWords numWords : Nat) := Array (BitRef pubWords numWords)

/-- One 64-bit affine operand: per-lane bit references XORed with a virtual 64-bit `const`. -/
structure Operand (pubWords numWords : Nat) where
  /-- The bit references XORed together to give each lane of the operand. -/
  lanes : Lane → BitForm pubWords numWords
  /-- The constant XORed into the operand. -/
  const : Word := 0#64

/-- The operand that is zero on every public input and witness. -/
def Operand.zero {pubWords numWords : Nat} : Operand pubWords numWords :=
  { lanes := fun _ => #[], const := 0#64 }

/-- The operand whose value is the XOR of the values of `x` and `y`. -/
def Operand.xor {pubWords numWords : Nat}
    (x y : Operand pubWords numWords) : Operand pubWords numWords :=
  { lanes := fun k => x.lanes k ++ y.lanes k, const := x.const ^^^ y.const }

/-- The XOR of the bits that `f` references in `pub` and `W`. -/
def evalBitForm {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (f : BitForm pubWords (2 ^ wordLog)) : Bool :=
  f.foldl (fun acc ref => acc ^^ readBit pub W ref) false

/-- The 64-bit value of `operand` on public input `pub` and witness `W`. -/
def evalOperand {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (operand : Operand pubWords (2 ^ wordLog)) : Word :=
  (pack64 fun k => evalBitForm pub W (operand.lanes k)) ^^^ operand.const

/-- Fixed-length vector of 64-bit affine operands. -/
abbrev OperandVector (pubWords numWords n : Nat) := Fin n → Operand pubWords numWords

/-- Dimensions of the R1CS: `publicWords` verifier-held public words, `2 ^ wordLog`
private witness words, `2 ^ gateLog` 64-bit gates, and `2 ^ copyLog` 64-bit copy checks. -/
structure Shape where
  /-- The number of public input words. -/
  publicWords : Nat
  /-- The base-2 logarithm of the number of private witness words. -/
  wordLog     : Nat
  /-- The base-2 logarithm of the number of gates. -/
  gateLog     : Nat
  /-- The base-2 logarithm of the number of copy checks. -/
  copyLog     : Nat
  deriving DecidableEq, Repr

/-- The number of private witness words. -/
abbrev Shape.numWords  (s : Shape) : Nat := 2 ^ s.wordLog
/-- The number of gates. -/
abbrev Shape.numGates  (s : Shape) : Nat := 2 ^ s.gateLog
/-- The number of copy checks. -/
abbrev Shape.numCopies (s : Shape) : Nat := 2 ^ s.copyLog

/-- Gate `i` uses operands `a i`, `b i`, and `c i`.
Copy check `i` uses operand `copy i`. -/
structure System extends Shape where
  /-- The left operand of each gate. -/
  a    : OperandVector publicWords toShape.numWords toShape.numGates
  /-- The right operand of each gate. -/
  b    : OperandVector publicWords toShape.numWords toShape.numGates
  /-- The output operand of each gate. -/
  c    : OperandVector publicWords toShape.numWords toShape.numGates
  /-- The operand each copy check requires to be zero. -/
  copy : OperandVector publicWords toShape.numWords toShape.numCopies

/-- Bitwise 64-lane multiplication constraints `a(pub, W) &&& b(pub, W) = c(pub, W)`. -/
def System.GatesHold (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) : Prop :=
  ∀ r : Fin S.numGates,
    evalOperand pub W (S.a r) &&& evalOperand pub W (S.b r) = evalOperand pub W (S.c r)

/-- Bitwise 64-lane linear/copy constraints `copy(pub, W) = 0`. -/
def System.CopiesHold (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) : Prop :=
  ∀ p : Fin S.numCopies,
    evalOperand pub W (S.copy p) = 0#64

/-- Ground-truth satisfaction of a 64-bit R1CS system on statement `pub` and witness `W`. -/
def System.Satisfies (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) : Prop :=
  S.GatesHold pub W ∧ S.CopiesHold pub W

/-! ## 2. Constructing an R1CS from Chips

A `Chip` is a reusable, encapsulated block of logic over `2 ^ wordLog` local private
witness words and `2 ^ gateLog` 64-bit gates, exposing `numIO` 64-bit affine I/O operands
(`io`) as its boundary interface. A `Region` places `invocations` contiguous,
power-of-two-aligned instances of a chip into non-overlapping slices of `W` and the gate
table. Global `IOCheck`s wire placed chip I/O ports (`ChipIORef`) to one another and to
`PublicInput` without ever reaching into a chip's private internal words.
-/

/-- One of a gate's three operands, in `a &&& b = c`. -/
inductive Side where
  /-- The left operand. -/
  | a
  /-- The right operand. -/
  | b
  /-- The output operand. -/
  | c
  deriving DecidableEq, Repr

/-- Reference to a bit inside a `numWords`-word array (a chip's local witness or `PublicInput`). -/
structure LocalBitRef (numWords : Nat) where
  /-- The word the bit lies in. -/
  word : Fin numWords
  /-- The bit's position within that word. -/
  bit  : Lane
  deriving DecidableEq, Repr

/-- One 64-bit affine operand over `numWords` words. -/
structure LocalOperand (numWords : Nat) where
  /-- The bit references XORed together to give each lane of the operand. -/
  lanes : Lane → Array (LocalBitRef numWords)
  /-- The constant XORed into the operand. -/
  const : Word := 0#64

/-- The operand that is zero on every word array. -/
def LocalOperand.zero {numWords : Nat} : LocalOperand numWords :=
  { lanes := fun _ => #[], const := 0#64 }

/-- Whole-word operand reading word `u` verbatim. -/
def LocalOperand.ofWord {numWords : Nat} (u : Fin numWords) : LocalOperand numWords :=
  { lanes := fun k => #[{ word := u, bit := k }], const := 0#64 }

/-- The 64-bit value of `op` on the word array `words`. -/
def evalLocalOperand {numWords : Nat}
    (words : Fin numWords → Word) (op : LocalOperand numWords) : Word :=
  (pack64 fun k =>
    (op.lanes k).foldl (fun acc r => acc ^^ (words r.word).getLsbD r.bit.val) false) ^^^ op.const

/-- Embed a public-input `LocalOperand` into a global `Operand`. -/
def LocalOperand.toPublic {pubWords numWords : Nat}
    (op : LocalOperand pubWords) : Operand pubWords numWords where
  const := op.const
  lanes := fun k => (op.lanes k).map fun ref => { word := .pub ref.word, bit := ref.bit }

/-- Reusable single-invocation chip of width `2 ^ wordLog` words, height `2 ^ gateLog`
gates, and `numIO` exposed 64-bit I/O operands. -/
structure Chip where
  /-- The chip's name; it has no effect on satisfaction. -/
  name    : String
  /-- The base-2 logarithm of the number of witness words in one invocation. -/
  wordLog : Nat
  /-- The base-2 logarithm of the number of gates in one invocation. -/
  gateLog : Nat
  /-- The number of I/O ports the chip exposes. -/
  numIO   : Nat
  /-- The left operand of each of the chip's gates, over one invocation's witness. -/
  a       : Fin (2 ^ gateLog) → LocalOperand (2 ^ wordLog)
  /-- The right operand of each of the chip's gates, over one invocation's witness. -/
  b       : Fin (2 ^ gateLog) → LocalOperand (2 ^ wordLog)
  /-- The output operand of each of the chip's gates, over one invocation's witness. -/
  c       : Fin (2 ^ gateLog) → LocalOperand (2 ^ wordLog)
  /-- Each port gives one payload or return word as an affine function of this invocation's
  witness, whether the chip is the caller or the callee. -/
  io      : Fin numIO         → LocalOperand (2 ^ wordLog)

/-- The number of witness words in one invocation. -/
abbrev Chip.numWords (chip : Chip) : Nat := 2 ^ chip.wordLog
/-- The number of gates in one invocation. -/
abbrev Chip.numGates (chip : Chip) : Nat := 2 ^ chip.gateLog

/-- The chip's operands on side `s`, one per gate. -/
def Chip.operand (chip : Chip) : Side → Fin chip.numGates → LocalOperand chip.numWords
  | .a => chip.a
  | .b => chip.b
  | .c => chip.c

/-- Chip-local gate satisfaction over a single invocation's local witness `w`. -/
def Chip.GatesHold (chip : Chip) (w : Witness chip.wordLog) : Prop :=
  ∀ g : Fin chip.numGates,
    evalLocalOperand w (chip.a g) &&& evalLocalOperand w (chip.b g) =
      evalLocalOperand w (chip.c g)

/-- Contiguous placement of `invocations` instances of `chip` starting at `wordBase` and `gateBase`. -/
structure Region where
  /-- The chip each invocation in the region is an instance of. -/
  chip        : Chip
  /-- The number of invocations placed in the region. -/
  invocations : Nat
  /-- The global witness address of the region's first word. -/
  wordBase    : Nat
  /-- The global index of the region's first gate. -/
  gateBase    : Nat

/-- The global witness address just past the region's last word. -/
abbrev Region.wordEnd (reg : Region) : Nat :=
  reg.wordBase + reg.invocations * reg.chip.numWords

/-- The global index just past the region's last gate. -/
abbrev Region.gateEnd (reg : Region) : Nat :=
  reg.gateBase + reg.invocations * reg.chip.numGates

/-- Power-of-two grid alignment for a placed region. -/
def Region.Aligned (reg : Region) : Prop :=
  reg.chip.numWords ∣ reg.wordBase ∧ reg.chip.numGates ∣ reg.gateBase

/-- All invocations in the region fit in the global witness. -/
def Region.FitsWitness (reg : Region) (wordLog : Nat) : Prop :=
  reg.wordEnd ≤ 2 ^ wordLog

/-- Non-overlapping half-open intervals `[aStart, aEnd)` and `[bStart, bEnd)`. -/
def DisjointIntervals (aStart aEnd bStart bEnd : Nat) : Prop :=
  aEnd ≤ bStart ∨ bEnd ≤ aStart

/-- If the whole region fits, every word of every invocation has an address below the limit. -/
private theorem wordIndex_lt {base count width limit : Nat} (i : Fin count) (u : Fin width)
    (fits : base + count * width ≤ limit) : base + i.val * width + u.val < limit := by
  have next := Nat.mul_le_mul_right width i.isLt
  rw [Nat.succ_mul] at next
  have hu := u.isLt
  omega

/-- Global address of local word `u` in invocation `i`. -/
def Region.wordIndex {wordLog : Nat} (reg : Region) (i : Fin reg.invocations)
    (fits : reg.FitsWitness wordLog) (u : Fin reg.chip.numWords) : Fin (2 ^ wordLog) :=
  ⟨reg.wordBase + i.val * reg.chip.numWords + u.val, wordIndex_lt i u fits⟩

/-- Extract the local witness of an invocation in this region. -/
def Region.sliceWitness {wordLog : Nat} (reg : Region) (W : Witness wordLog)
    (i : Fin reg.invocations) (fits : reg.FitsWitness wordLog) : Witness reg.chip.wordLog :=
  fun u => W (reg.wordIndex i fits u)

/-- Embed a chip-local operand of invocation `i` into a global `Operand`. -/
def Region.placeOperand {pubWords wordLog : Nat} (reg : Region)
    (i : Fin reg.invocations) (fits : reg.FitsWitness wordLog)
    (op : LocalOperand reg.chip.numWords) : Operand pubWords (2 ^ wordLog) where
  const := op.const
  lanes := fun k => (op.lanes k).map fun ref =>
    { word := .wit (reg.wordIndex i fits ref.word), bit := ref.bit }

/-- Global `Operand` contributed by `reg` at global gate `r` on side `s`, if `r` lies in `reg`. -/
def Region.operandAt? {pubWords wordLog : Nat} (reg : Region)
    (fits : reg.FitsWitness wordLog) (s : Side) (r : Nat) :
    Option (Operand pubWords (2 ^ wordLog)) :=
  if reg.gateBase ≤ r then
    let rel := r - reg.gateBase
    let i := rel / reg.chip.numGates
    if hi : i < reg.invocations then
      let g : Fin reg.chip.numGates := Fin.ofNat reg.chip.numGates rel
      some (reg.placeOperand ⟨i, hi⟩ fits (reg.chip.operand s g))
    else none
  else none

/-- Reference to one declared 64-bit I/O operand (`io port`) of a placed chip invocation. -/
structure ChipIORef (regions : Array Region) where
  /-- The region the invocation lies in. -/
  region : Fin regions.size
  /-- The invocation within that region. -/
  inv    : Fin regions[region].invocations
  /-- The port of that invocation's chip. -/
  port   : Fin regions[region].chip.numIO
  deriving DecidableEq, Repr

/-- The selected port words and the public operand must XOR to zero. To equate the
caller's and callee's versions of a word, select those two ports and leave `pub` zero. -/
structure IOCheck (pubWords : Nat) (regions : Array Region) where
  /-- The ports whose words the check XORs together. -/
  chipPorts : Array (ChipIORef regions)
  /-- The public operand XORed into the check. -/
  pub       : LocalOperand pubWords := LocalOperand.zero

/-- Complete chip-structured 64-bit R1CS system. -/
structure ChipSystem extends Shape where
  /-- The chip regions, placed in the witness and the gate table. -/
  regions        : Array Region
  /-- Affine checks wiring placed chip I/O ports to one another and to `PublicInput`. -/
  ioChecks       : Array (IOCheck publicWords regions)
  /-- Every region is aligned to its chip's size. -/
  regionsAligned : ∀ reg ∈ regions.toList, reg.Aligned
  /-- Every region's words lie in the witness. -/
  regionsFit     : ∀ reg ∈ regions.toList, reg.FitsWitness toShape.wordLog
  /-- Every region's gates lie in the gate table. -/
  gatesFit       : ∀ reg ∈ regions.toList, reg.gateEnd ≤ toShape.numGates
  /-- No two regions share a witness word. -/
  wordsDisjoint  : regions.toList.Pairwise fun r₁ r₂ =>
                     DisjointIntervals r₁.wordBase r₁.wordEnd r₂.wordBase r₂.wordEnd
  /-- No two regions share a gate. -/
  gatesDisjoint  : regions.toList.Pairwise fun r₁ r₂ =>
                     DisjointIntervals r₁.gateBase r₁.gateEnd r₂.gateBase r₂.gateEnd
  /-- Every I/O check has a copy check to lower into. -/
  ioChecksFit    : ioChecks.size ≤ toShape.numCopies

/-- Look up the single owning region's `Operand` at global gate `r`, or `Operand.zero` on padding gates. -/
def ChipSystem.gateOperand (C : ChipSystem) (s : Side) (r : Fin C.numGates) :
    Operand C.publicWords C.numWords :=
  (C.regions.toList.attach.findSome? fun ⟨reg, hmem⟩ =>
    reg.operandAt? (C.regionsFit reg hmem) s r.val).getD Operand.zero

/-- Lower one `IOCheck` into a flat global `Operand` for `System.copy`. -/
def ChipSystem.ioCheckOperand (C : ChipSystem)
    (check : IOCheck C.publicWords C.regions) : Operand C.publicWords C.numWords :=
  check.chipPorts.foldl
    (fun acc ref =>
      let reg := C.regions[ref.region]
      let fits := C.regionsFit reg (Array.getElem_mem_toList ref.region.isLt)
      Operand.xor acc (reg.placeOperand ref.inv fits (reg.chip.io ref.port)))
    check.pub.toPublic

/-- Lower a `ChipSystem` directly into a flat, chip-agnostic `System`. -/
def ChipSystem.toSystem (C : ChipSystem) : System where
  toShape := C.toShape
  a       := C.gateOperand .a
  b       := C.gateOperand .b
  c       := C.gateOperand .c
  copy    := fun p => (C.ioChecks[p.val]?.map C.ioCheckOperand).getD Operand.zero

/-- Satisfaction of a `ChipSystem` is satisfaction of its lowered `System`. -/
abbrev ChipSystem.Satisfies (C : ChipSystem) (pub : PublicInput C.publicWords) (W : Witness C.wordLog) : Prop :=
  C.toSystem.Satisfies pub W

/-! ## 3. Specification Reduction Boundary

A proof system for `S : System` extracts an `Option (Witness S.wordLog)` and proves it
satisfies `S` on the public input. Circuit proofs independently establish `Reduction.Sound`
-- that every satisfying R1CS witness decodes to a semantic witness meeting the application
`Spec`.
-/

/-- Bridge between an application specification over `(Stmt, SemWit)` and an R1CS `System`. -/
structure Reduction (S : System) (Stmt SemWit : Type) where
  /-- Encodes a statement as the system's public input. -/
  encodePublic  : Stmt → PublicInput S.publicWords
  /-- Encodes a statement and its semantic witness as an R1CS witness. -/
  encodeWitness : Stmt → SemWit → Witness S.wordLog
  /-- Decodes a semantic witness from an R1CS witness, if it encodes one. -/
  decodeWitness : Stmt → Witness S.wordLog → Option SemWit

/-- **Circuit Soundness (R1CS → Spec):**
Every witness `W` satisfying `S` on `encodePublic stmt` decodes to a semantic witness
meeting `Spec`. -/
def Reduction.Sound {S : System} {Stmt SemWit : Type}
    (R : Reduction S Stmt SemWit) (Spec : Stmt → SemWit → Prop) : Prop :=
  ∀ (stmt : Stmt) (W : Witness S.wordLog),
    S.Satisfies (R.encodePublic stmt) W →
    ∃ w : SemWit, R.decodeWitness stmt W = some w ∧ Spec stmt w

/-- **Circuit Completeness (Spec → R1CS):**
Every semantic witness meeting `Spec` maps via `encodeWitness` to a satisfying R1CS witness. -/
def Reduction.Complete {S : System} {Stmt SemWit : Type}
    (R : Reduction S Stmt SemWit) (Spec : Stmt → SemWit → Prop) : Prop :=
  ∀ (stmt : Stmt) (w : SemWit),
    Spec stmt w → S.Satisfies (R.encodePublic stmt) (R.encodeWitness stmt w)

end R1CS
