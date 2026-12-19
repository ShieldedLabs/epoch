import Epoch.Gadgets.PowerRound

/-!
# The full round chip

A full round of Poseidon adds the round's constants to the state, takes the fifth power of each
of the three, and applies a public matrix. The chip holds the additions and the matrix: it gives
out the three sums, whose fifth powers the caller makes with the product chip, and checks each
row of the matrix on those fifth powers, as three equations modulo the prime over one set of
residues.
-/

namespace Gadgets.FullRound

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.PowerRound

/-- The matrix: each row's three multipliers. -/
structure Matrix where
  row0 : Nat × Nat × Nat
  row1 : Nat × Nat × Nat
  row2 : Nat × Nat × Nat

/-- One width's residues of the chip's nine values: the three fifth powers, and each row's
quotient and result. -/
structure MapResidues where
  width : Nat
  s0    : Residues width
  s1    : Residues width
  s2    : Residues width
  q0    : Residues width
  r0    : Residues width
  q1    : Residues width
  r1    : Residues width
  q2    : Residues width
  r2    : Residues width

/-- The values of the matrix's three equations. -/
structure Values where
  s0   : Limbs
  s1   : Limbs
  s2   : Limbs
  q0   : Limbs
  r0   : Limbs
  q1   : Limbs
  r1   : Limbs
  q2   : Limbs
  r2   : Limbs
  /-- Bit 255 of each row's quotient. -/
  tops : Vec 3

/-- The three rows modulo one modulus, on words of the values. -/
def congruences (matrix : Matrix) (columns : Nat) (wrap : Wrap) {w : Nat}
    (s0 s1 s2 q0 r0 q1 r1 q2 r2 : Vec w) (tops : Vec 3) : BuilderM Unit := do
  let top0 ← slice tops 0 1
  let top1 ← slice tops 1 1
  let top2 ← slice tops 2 1
  linearCongruence columns wrap (otherTerms matrix.row0 q0 r0 s0 s1 s2 top0)
  linearCongruence columns wrap (otherTerms matrix.row1 q1 r1 s0 s1 s2 top1)
  linearCongruence columns wrap (otherTerms matrix.row2 q2 r2 s0 s1 s2 top2)

/-- One width's checks: each value's residues are its own, and the residues satisfy the three
rows modulo `2^j - 1` and modulo `2^j + 1`. -/
def checkWidth (matrix : Matrix) (values : Values) (r : MapResidues) : BuilderM Unit := do
  checkResidues values.s0 r.s0
  checkResidues values.s1 r.s1
  checkResidues values.s2 r.s2
  checkResidues values.q0 r.q0
  checkResidues values.r0 r.r0
  checkResidues values.q1 r.q1
  checkResidues values.r1 r.r1
  checkResidues values.q2 r.q2
  checkResidues values.r2 r.r2
  congruences matrix r.width .cyclic r.s0.cyclic r.s1.cyclic r.s2.cyclic r.q0.cyclic r.r0.cyclic
    r.q1.cyclic r.r1.cyclic r.q2.cyclic r.r2.cyclic values.tops
  congruences matrix r.width .negacyclic r.s0.negacyclic r.s1.negacyclic r.s2.negacyclic
    r.q0.negacyclic r.r0.negacyclic r.q1.negacyclic r.r1.negacyclic r.q2.negacyclic
    r.r2.negacyclic values.tops

/-- The three rows, given the values' residues for every width: the results canonical; the rows
modulo `2^59`; and each width's checks. -/
def checkMap (matrix : Matrix) (values : Values) (residues : List MapResidues) :
    BuilderM Unit := do
  canonical prime values.r0
  canonical prime values.r1
  canonical prime values.r2
  congruences matrix 59 .dropped (← low values.s0 59) (← low values.s1 59) (← low values.s2 59)
    (← low values.q0 59) (← low values.r0 59) (← low values.q1 59) (← low values.r1 59)
    (← low values.q2 59) (← low values.r2 59) values.tops
  residues.foldlM (fun _ r => checkWidth matrix values r) ()

/-- One width's residues of the values, each a hint of the value. -/
def mapResidueHints (values : Values) (j : Nat) : BuilderM MapResidues := do
  return ⟨j, ← residueHints values.s0 j, ← residueHints values.s1 j, ← residueHints values.s2 j,
    ← residueHints values.q0 j, ← residueHints values.r0 j, ← residueHints values.q1 j,
    ← residueHints values.r1 j, ← residueHints values.q2 j, ← residueHints values.r2 j⟩

/-- The chip's inputs: the state, the round's constants, the three fifth powers, each row's
quotient and result, and the quotients' top bits. -/
structure Inputs where
  w0   : Limbs
  w1   : Limbs
  w2   : Limbs
  k0   : Limbs
  k1   : Limbs
  k2   : Limbs
  values : Values

/-- The names of the chip's values in limbs, in order. -/
def valueNames : List String :=
  ["w0", "w1", "w2", "k0", "k1", "k2", "s0", "s1", "s2", "q0", "r0", "q1", "r1", "q2", "r2"]

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let w0 ← limbs "w0"
  let w1 ← limbs "w1"
  let w2 ← limbs "w2"
  let k0 ← limbs "k0"
  let k1 ← limbs "k1"
  let k2 ← limbs "k2"
  let s0 ← limbs "s0"
  let s1 ← limbs "s1"
  let s2 ← limbs "s2"
  let q0 ← limbs "q0"
  let r0 ← limbs "r0"
  let q1 ← limbs "q1"
  let r1 ← limbs "r1"
  let q2 ← limbs "q2"
  let r2 ← limbs "r2"
  let tops ← input "tops" 3
  return ⟨w0, w1, w2, k0, k1, k2, ⟨s0, s1, s2, q0, r0, q1, r1, q2, r2, tops⟩⟩

/-- The chip's checks, of its inputs: the constants are added to the state and the sums given
out, and the matrix's rows hold of the fifth powers, on the values' residues, which hints
compute. -/
def checks (matrix : Matrix) (inputs : Inputs) : BuilderM Unit := do
  let residues ← pairWidths.mapM (mapResidueHints inputs.values)
  let x0 ← addField prime inputs.w0 inputs.k0
  let x1 ← addField prime inputs.w1 inputs.k1
  let x2 ← addField prime inputs.w2 inputs.k2
  checkMap matrix inputs.values residues
  x0.output "x0"
  x1.output "x1"
  x2.output "x2"

/-- The chip's program: the inputs, then the checks. -/
def program (matrix : Matrix) : BuilderM Unit := inputs >>= checks matrix

/-- The full round chip for `matrix`. It is irreducible, so that elaboration never evaluates
it. -/
@[irreducible] def roundChip (matrix : Matrix) : Chip := build inputs (checks matrix)

theorem roundChip_eq (matrix : Matrix) : roundChip matrix = build inputs (checks matrix) := by
  unfold roundChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs, with `id` finding each by name: the values in limbs and the quotients'
top bits. -/
def inputSegmentsOf (id : String → Nat) : List Segment :=
  valueNames.flatMap (Chord.limbSegments id) ++ [⟨3, 1, #v[id "tops"]⟩]

/-- The chip's inputs. -/
def inputSegments (matrix : Matrix) : List Segment := inputSegmentsOf (roundChip matrix).input

/-- The chip's outputs: the limbs of the three sums. -/
def outputSegments (matrix : Matrix) : List Segment :=
  ["x0", "x1", "x2"].flatMap (Chord.limbSegments (roundChip matrix).output)

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨inputSegmentsOf declaredChip.input, []⟩ : Interface).InputsOf declaredChip ∧
      declaredChip.Sound = true ∧ declaredChip.committedWidths.all (· ≤ 64) = true := by
  decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks (matrix : Matrix) :
    (⟨inputSegments matrix, outputSegments matrix⟩ : Interface).InputsOf (roundChip matrix) ∧
      (roundChip matrix).Sound = true ∧
      (roundChip matrix).committedWidths.all (· ≤ 64) = true := by
  have hinput : (roundChip matrix).input = declaredChip.input := by
    rw [roundChip_eq]; exact build_input inputs (checks matrix)
  have hsegments : inputSegments matrix = inputSegmentsOf declaredChip.input := by
    unfold inputSegments
    rw [hinput]
  rw [hsegments, roundChip_eq]
  exact build_sound declaredSoundChecks

/-- The full round chip for `matrix`, named `name`, with its interface. -/
def round (name : String) (matrix : Matrix) : TypedChip where
  name := name
  chip := roundChip matrix
  interface := ⟨inputSegments matrix, outputSegments matrix⟩
  sound := soundChecks matrix

end Gadgets.FullRound
