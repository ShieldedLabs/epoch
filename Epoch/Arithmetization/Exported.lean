import Epoch.Arithmetization.Compile

/-!
# The systems a circuit names

The top-level theorems are about two systems of a circuit, and read neither's definition
(`Epoch/Spec/R1CS.lean`, section 4): what they prove of a system is which public inputs it accepts.

- `Circuit.flat`: what the executable compiler returns, lowered to gates over a public input
  and a witness.
- `Circuit.exported`: the same system as the prover is given it, over one vector of words that
  begins with the unit and the public words. `Check/Export.lean` writes it from these
  definitions, in the prover's format.

Neither takes a proof: a circuit that did not compile would name the empty system, and the
theorems would then be false of it. That every circuit compiles is proved
(`Circuit.compile_eq_compiled`).
-/

namespace Arithmetization

open R1CS

/-- The system with no public words, one witness word, one gate and one copy check, all zero. -/
def emptySystem : System where
  publicWords := 0
  wordLog := 0
  gateLog := 0
  copyLog := 0
  a := fun _ => Operand.zero
  b := fun _ => Operand.zero
  c := fun _ => Operand.zero
  copy := fun _ => Operand.zero

/-- **The system a circuit compiles to**, over a public input and a witness. -/
def Circuit.flat (circuit : Circuit) : System :=
  match circuit.compile with
  | some C => C.toSystem
  | none => emptySystem

/-! ## One vector

The prover's vector: word 0 is the unit, the public words follow it, then `pad` words of zero,
and the witness starts at word `offset`. The first `1 + publicWords + pad` words are the
verifier's, and are the public input of the system over the vector. -/

/-- A reference of a system, in the vector: public word `j` is word `1 + j`, and witness word
`u` is word `offset + u`, if the vector has it. -/
def vectorRef {publicWords numWords : Nat} (pad offset wordLog : Nat)
    (ref : BitRef publicWords numWords) :
    Option (BitRef (1 + publicWords + pad) (2 ^ wordLog)) :=
  match ref.word with
  | .pub j => some { word := .pub ⟨1 + j.val, by omega⟩, bit := ref.bit }
  | .wit u =>
    if h : offset + u.val < 2 ^ wordLog then
      some { word := .wit ⟨offset + u.val, h⟩, bit := ref.bit }
    else none

/-- An operand of a system, over the vector. With `unit`, as a gate's operand is written, a
lane whose constant is set reads the unit's bit 0 and the operand has no constant; without,
as a copy check's is, it keeps its constant. -/
def vectorOperand {publicWords numWords : Nat} (pad offset wordLog : Nat) (unit : Bool)
    (op : Operand publicWords numWords) : Operand (1 + publicWords + pad) (2 ^ wordLog) where
  lanes := fun k =>
    (op.lanes k).filterMap (vectorRef pad offset wordLog) ++
      if unit && op.const.getLsbD k.val then
        #[{ word := .pub ⟨0, by omega⟩, bit := ⟨0, by omega⟩ }]
      else #[]
  const := if unit then 0#64 else op.const

/-- `S` over a vector of `2 ^ wordLog` words, with its witness from word `offset`. -/
def vectorSystem (S : System) (pad offset wordLog : Nat) : System where
  publicWords := 1 + S.publicWords + pad
  wordLog := wordLog
  gateLog := S.gateLog
  copyLog := S.copyLog
  a := fun r => vectorOperand pad offset wordLog true (S.a r)
  b := fun r => vectorOperand pad offset wordLog true (S.b r)
  c := fun r => vectorOperand pad offset wordLog true (S.c r)
  copy := fun p => vectorOperand pad offset wordLog false (S.copy p)

/-! ## Where the exporter puts a chip system -/

/-- The words of the witness that `C` uses: where its last region ends. The exporter writes no
word after them. -/
def wordsUsed (C : ChipSystem) : Nat := C.regions.foldl (fun m r => max m r.wordEnd) 0

/-- The words of zero after the public words. The prover takes a public prefix of whole pairs
of words, so for it there is one where the unit and the public words are odd in number. -/
def exportPad (C : ChipSystem) (forProver : Bool) : Nat :=
  if forProver then (1 + C.publicWords) % 2 else 0

/-- The word of the vector the witness starts at: the first multiple of the largest
invocation's words that is past the prefix, so that every region keeps its alignment. -/
def exportOffset (C : ChipSystem) (forProver : Bool) : Nat :=
  let largest := C.regions.foldl (fun m r => max m r.chip.numWords) 1
  largest * ((1 + C.publicWords + exportPad C forProver + largest - 1) / largest)

/-- The base-2 logarithm of the vector's words. The prover commits at least `2 ^ 21`. -/
def exportWordLog (C : ChipSystem) (forProver : Bool) : Nat :=
  max (if forProver then 21 else 0) (ceilLog2 (exportOffset C forProver + wordsUsed C))

/-- A chip system as the exporter writes it, for the prover or for its kernels alone. -/
def exportedSystem (C : ChipSystem) (forProver : Bool) : System :=
  vectorSystem C.toSystem (exportPad C forProver) (exportOffset C forProver)
    (exportWordLog C forProver)

/-- **The system a circuit is exported as**, over one vector. -/
def Circuit.exported (circuit : Circuit) (forProver : Bool) : System :=
  match circuit.compile with
  | some C => exportedSystem C forProver
  | none => emptySystem

end Arithmetization
