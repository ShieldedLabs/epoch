/-!
# 64-Bit R1CS

Spec separating **proof systems** from **circuit definitions** via R1CS.
This file contains only declarative types and definitions -- all lemmas, decidability
instances, and theorems live in `Proofs/R1CS.lean`.
-/

namespace R1CS

/-! ## 1. Word-Based R1CS

The witness is a vector of 64-bit words. The matrices A, B, C, and D act on its bits
and produce one word per operand. Gate checks require `(Az) &&& (Bz) = Cz`, and copy
checks require `Dz = 0`, where `z` is the witness.
-/

abbrev Word := BitVec 64
abbrev Lane := Fin 64
/-- The public prefix contains exactly `numWords` words. -/
abbrev PublicInput (numWords : Nat) := Fin numWords → Word

/-- A witness contains exactly `2 ^ wordLog` words. -/
abbrev Witness (wordLog : Nat) := Fin (2 ^ wordLog) → Word

/-- Pack 64 lane booleans (`0` = LSB) into a 64-bit `Word`. -/
def pack64 (lane : Lane → Bool) : Word :=
  (BitVec.ofBoolListLE (List.ofFn lane)).cast List.length_ofFn

/-- Reference to a single witness bit `(word, bit)`. -/
structure BitRef where
  word : Nat
  bit  : Lane
  deriving Inhabited, DecidableEq, Repr

/-- The global affine unit bit `(word = 0, bit = 0)`. -/
def BitRef.unit : BitRef :=
  { word := 0, bit := 0 }

/-- Read a `BitRef` from `W` (`false` if `word` is out of range). -/
def Witness.read {wordLog : Nat} (W : Witness wordLog) (ref : BitRef) : Bool :=
  if h : ref.word < 2 ^ wordLog then (W ⟨ref.word, h⟩).getLsbD ref.bit.val else false

/-- Witness bit references to XOR for one output bit. -/
abbrev BitForm := Array BitRef

/-- One 64-bit operand. Each lane lists the witness bits to XOR for that output bit. -/
abbrev Operand := Lane → BitForm

def evalBitForm {wordLog : Nat} (W : Witness wordLog) (f : BitForm) : Bool :=
  f.foldl (fun acc ref => acc ^^ W.read ref) false

def evalOperand {wordLog : Nat} (W : Witness wordLog) (operand : Operand) : Word :=
  pack64 fun k => evalBitForm W (operand k)

/-- A fixed-length vector of operands. For a matrix M, `M i k` gives row `64 * i + k`. -/
abbrev OperandVector (n : Nat) := Fin n → Operand

/-- Dimensions of the R1CS.
`publicWords` counts the leading words of the global witness that match the public input. -/
structure Shape where
  publicWords : Nat
  wordLog     : Nat
  gateLog     : Nat
  copyLog     : Nat
  deriving Inhabited, DecidableEq, Repr

abbrev Shape.numWords  (s : Shape) : Nat := 2 ^ s.wordLog
abbrev Shape.numGates  (s : Shape) : Nat := 2 ^ s.gateLog
abbrev Shape.numCopies (s : Shape) : Nat := 2 ^ s.copyLog

/-- Gate i uses operands A i, B i, and C i.
Copy check i uses operand D i. -/
structure System extends Shape where
  a : OperandVector toShape.numGates
  b : OperandVector toShape.numGates
  c : OperandVector toShape.numGates
  d : OperandVector toShape.numCopies

/-- Public-prefix agreement and affine unit bit `(0, 0) = 1`. -/
def System.PublicHolds (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) : Prop :=
  0 < S.publicWords ∧
  ∃ h : S.publicWords ≤ S.numWords,
    W.read BitRef.unit = true ∧
    ∀ i : Fin S.publicWords, W (i.castLE h) = pub i

/-- Bitwise 64-lane multiplication constraints `(Az) &&& (Bz) = Cz`. -/
def System.GatesHold (S : System) (W : Witness S.wordLog) : Prop :=
  ∀ r : Fin S.numGates,
    evalOperand W (S.a r) &&& evalOperand W (S.b r) = evalOperand W (S.c r)

/-- Bitwise 64-lane linear/copy parity constraints `Dz = 0`. -/
def System.CopiesHold (S : System) (W : Witness S.wordLog) : Prop :=
  ∀ p : Fin S.numCopies,
    evalOperand W (S.d p) = 0#64

/-- Ground-truth satisfaction of a packed 64-bit R1CS + Copy system. -/
def System.Satisfies (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) : Prop :=
  S.PublicHolds pub W ∧ S.GatesHold W ∧ S.CopiesHold W

end R1CS
