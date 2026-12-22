/-!
# 64-Bit R1CS

Spec separating **proof systems** from **circuit definitions** via R1CS: a system of gates
and copy checks over 64-bit words, what it is for a witness to satisfy one, and which public
inputs a system accepts. The top-level theorems are stated with these definitions alone.

Chip systems, which lower to these, are in `Epoch/R1CS/Chips.lean`, and proofs about
satisfaction in `Epoch/Proofs/R1CS.lean`.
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

/-! ## 2. What a System Accepts, and What Its Witnesses Hold

A proof system for `S` shows, of a public input, that the prover has a witness that satisfies
`S` on it. So what a circuit proves is fixed by which public inputs its system can be satisfied
on, and what a satisfying witness holds, whatever the system's gates are: `System.Decodes` says
both, and nothing else of the system need be read. A relation with a hash in it has a witness
for nearly every statement, so that one exists says little: what matters is that the prover's
witness holds one, at places fixed before the statement is.
-/

/-- `S` accepts `pub`: some witness satisfies it on `pub`. -/
def System.Accepts (S : System) (pub : PublicInput S.publicWords) : Prop :=
  ∃ W : Witness S.wordLog, S.Satisfies pub W

/-- Bit `p` of a witness: bit `p % 64` of word `p / 64`. -/
def Witness.bit {wordLog : Nat} (W : Witness wordLog) (p : Nat) : Bool :=
  (W (Fin.ofNat _ (p / 64))).getLsbD (p % 64)

/-- How one bit is read of a witness: the XOR of its bits at `places`, and of `flip`. -/
structure Read where
  /-- The places of the witness's bits read. -/
  places : List Nat
  /-- Whether the bit is flipped. -/
  flip : Bool

/-- The bit `r` reads of `W`. -/
def Read.of {wordLog : Nat} (r : Read) (W : Witness wordLog) : Bool :=
  r.places.foldl (fun b p => b ^^ W.bit p) r.flip

/-- **`S` is a circuit for `Spec`, whose witnesses hold a witness of `Spec`.** It has
`publicWords` public words. Every statement with a semantic witness meeting `Spec` is accepted.
A semantic witness is `bits` bits, as `toBits` writes it, and no two are written the same. And
there are fixed places, the same for every statement and witness, such that whatever satisfies
`S` on a public input, the public input encodes a statement, and the bits at those places are a
semantic witness of it meeting `Spec`, as `toBits` writes it. -/
def System.Decodes {Stmt SemWit : Type} {publicWords : Nat} (S : System)
    (encodePublic : Stmt → PublicInput publicWords) (bits : Nat) (toBits : SemWit → Nat → Bool)
    (Spec : Stmt → SemWit → Prop) : Prop :=
  ∃ h : S.publicWords = publicWords,
    (∀ (stmt : Stmt) (w : SemWit), Spec stmt w → S.Accepts (h ▸ encodePublic stmt)) ∧
    (∀ w w' : SemWit, (∀ i < bits, toBits w i = toBits w' i) → w = w') ∧
    ∃ reads : Nat → Read, (∀ i < bits, ∀ p ∈ (reads i).places, p < 64 * 2 ^ S.wordLog) ∧
      ∀ (pub : PublicInput publicWords) (W : Witness S.wordLog), S.Satisfies (h ▸ pub) W →
        ∃ (stmt : Stmt) (w : SemWit), pub = encodePublic stmt ∧ Spec stmt w ∧
          ∀ i < bits, (reads i).of W = toBits w i

/-! ## 3. A System as One Vector

A prover that commits to one vector of words holds the public input in it: the vector begins
with a word whose value is one, the unit, then the public words, then words of zero, and a
verifier gives those words itself. `System.DecodesAsPrefix` is `System.Decodes` of a system read
that way.
-/

/-- The words a verifier gives for `pub`: the unit, the public words, then `pad` words of
zero. -/
def prefixOf {publicWords : Nat} (pad : Nat) (pub : PublicInput publicWords) :
    PublicInput (1 + publicWords + pad) :=
  fun i => if i.val = 0 then 1#64
    else if h : i.val - 1 < publicWords then pub ⟨i.val - 1, h⟩ else 0#64

/-- **`S` is a circuit for `Spec`, over one vector, whose witnesses hold a witness of `Spec`:**
`System.Decodes`, with the public words between the unit and some words of zero, as a verifier
gives them. -/
def System.DecodesAsPrefix {Stmt SemWit : Type} {publicWords : Nat} (S : System)
    (encodePublic : Stmt → PublicInput publicWords) (bits : Nat) (toBits : SemWit → Nat → Bool)
    (Spec : Stmt → SemWit → Prop) : Prop :=
  ∃ (pad : Nat) (h : S.publicWords = 1 + publicWords + pad),
    (∀ (stmt : Stmt) (w : SemWit), Spec stmt w →
      S.Accepts (h ▸ prefixOf pad (encodePublic stmt))) ∧
    (∀ w w' : SemWit, (∀ i < bits, toBits w i = toBits w' i) → w = w') ∧
    ∃ reads : Nat → Read, (∀ i < bits, ∀ p ∈ (reads i).places, p < 64 * 2 ^ S.wordLog) ∧
      ∀ (pub : PublicInput publicWords) (W : Witness S.wordLog),
        S.Satisfies (h ▸ prefixOf pad pub) W →
          ∃ (stmt : Stmt) (w : SemWit), pub = encodePublic stmt ∧ Spec stmt w ∧
            ∀ i < bits, (reads i).of W = toBits w i

end R1CS
