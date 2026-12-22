import Epoch.Arithmetization.Exported
import Epoch.Spec.VK

/-!
# Checking a verifying key against its circuit

`VK.check circuit forProver bytes` reads the system the bytes are (`VK.readSystem`) and compares
it with the one the circuit is exported as (`Circuit.exported`), operand by operand. The theorem
`VK.check_decodes` says what follows when it accepts: the bytes are a system that the vectors
satisfying the exported one satisfy, and no others.

The comparison is of two flat systems, and knows nothing of chips, regions or the format, so a
new gadget, chip or layout needs no new proof here, and a new format only a new reader. It is
run compiled, on the bytes of a file, whoever wrote them: the exporter is not trusted.
-/

namespace VK

open R1CS Arithmetization

/-- A reference as a number: different for different references. -/
def key {publicWords numWords : Nat} (r : BitRef publicWords numWords) : Nat :=
  match r.word with
  | .pub j => 2 * (64 * j.val + r.bit.val)
  | .wit j => 2 * (64 * j.val + r.bit.val) + 1

/-- The numbers of a form's references. -/
def keys {publicWords numWords : Nat} (form : BitForm publicWords numWords) : List Nat :=
  form.toList.map key

/-- Whether two lists hold the same numbers, up to their order and to pairs of equals, which XOR
to zero. -/
def sameForm (x y : List Nat) : Bool := x == y || cancelPairs x == cancelPairs y

/-- Whether `holds` is true of every number below `n`. -/
def allBelow : (n : Nat) → (holds : Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, holds => holds n && allBelow n holds

/-- Whether two operands have the same constant, and the same form in each lane. -/
def sameOperand {p n q m : Nat} (x : Operand p n) (y : Operand q m) : Bool :=
  x.const == y.const && allBelow 64 fun k =>
    if h : k < 64 then sameForm (keys (x.lanes ⟨k, h⟩)) (keys (y.lanes ⟨k, h⟩)) else true

/-- Whether two sides have the same operands. -/
def sameSide {p n q m g : Nat} (x : OperandVector p n g) (y : OperandVector q m g) : Bool :=
  allBelow g fun r => if h : r < g then sameOperand (x ⟨r, h⟩) (y ⟨r, h⟩) else true

/-- Whether two systems have the same sizes and the same operands. -/
def same (S T : System) : Bool :=
  if h : S.toShape = T.toShape then
    sameSide S.a (h ▸ T.a) && sameSide S.b (h ▸ T.b) && sameSide S.c (h ▸ T.c) &&
      sameSide S.copy (h ▸ T.copy)
  else false

/-- `S` with `2 ^ copyLog` copy checks: those of `S`, then checks of nothing. -/
def padCopies (S : System) (copyLog : Nat) : System :=
  { S with
    copyLog
    copy := fun p => if h : p.val < S.numCopies then S.copy ⟨p.val, h⟩ else Operand.zero }

/-- **Whether `bytes` are the verifying key of `circuit`**, for the prover or for its kernels
alone. The format may have more copy checks than the circuit, which are of nothing. -/
def check (circuit : Circuit) (forProver : Bool) (bytes : ByteArray) : Bool :=
  match readSystem bytes with
  | some S =>
    let exported := circuit.exported forProver
    decide (exported.copyLog ≤ S.copyLog) && same S (padCopies exported S.copyLog)
  | none => false

end VK
