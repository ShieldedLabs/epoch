import Epoch.Gadgets.PowerRound

/-!
# The wide reduction chip

A 512-bit number, such as a hash's digest, reduced modulo a field's modulus `m`: the base
field's prime or the scalar field's. The number is eight 64-bit words; as three numbers of at
most 192 bits, `low + 2^192 middle + 2^384 high`. With `2^192` and `2^384` reduced modulo `m`
beforehand, the remainder `r` satisfies `low + c₁ middle + c₂ high = m q + r`: one equation of
constant multiples, checked on residues like a row of a matrix.
-/

namespace Gadgets.WideReduce

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.PowerRound

/-- One width's residues of the five values: the three parts, the quotient and the remainder. -/
structure ReduceResidues where
  width  : Nat
  low    : Residues width
  middle : Residues width
  high   : Residues width
  q      : Residues width
  r      : Residues width

/-- One width's residues, as inputs. -/
def reduceResidueInputs (j : Nat) : BuilderM ReduceResidues := do
  let name := fun (value : String) => value ++ toString j
  return ⟨j, ← residueInputs (name "low") j, ← residueInputs (name "middle") j,
    ← residueInputs (name "high") j, ← residueInputs (name "q") j, ← residueInputs (name "r") j⟩

/-- The equation's terms: `m q + r - low - c₁ middle - c₂ high`. -/
def reduceTerms (m : Nat) {w : Nat} (q r low middle high : Vec w) : List Scaled :=
  [term m q, term 1 r, term (-1) low, term (-((2 ^ 192 % m : Nat) : Int)) middle,
    term (-((2 ^ 384 % m : Nat) : Int)) high]

/-- The five values of the equation. -/
structure Values where
  low    : Limbs
  middle : Limbs
  high   : Limbs
  q      : Limbs
  r      : Limbs

/-- One width's checks: each value's residues are its own, and the residues satisfy the equation
modulo `2^j - 1` and modulo `2^j + 1`. -/
def checkWidth (m : Nat) (values : Values) (res : ReduceResidues) : BuilderM Unit := do
  checkResidues values.low res.low
  checkResidues values.middle res.middle
  checkResidues values.high res.high
  checkResidues values.q res.q
  checkResidues values.r res.r
  linearCongruence res.width .cyclic
    (reduceTerms m res.q.cyclic res.r.cyclic res.low.cyclic res.middle.cyclic res.high.cyclic)
  linearCongruence res.width .negacyclic
    (reduceTerms m res.q.negacyclic res.r.negacyclic res.low.negacyclic res.middle.negacyclic
      res.high.negacyclic)

/-- The equation, given the values' residues for every width: the remainder canonical; the
equation modulo `2^59`; and each width's checks. -/
def checkReduce (m : Nat) (values : Values) (residues : List ReduceResidues) :
    BuilderM Unit := do
  canonical m values.r
  linearCongruence 59 .dropped (reduceTerms m (← low values.q 59) (← low values.r 59)
    (← low values.low 59) (← low values.middle 59) (← low values.high 59))
  residues.foldlM (fun _ res => checkWidth m values res) ()

/-- The chip's inputs: the number's eight words, the quotient and the remainder, and the
residues. -/
structure Inputs where
  word0 : Vec 64
  word1 : Vec 64
  word2 : Vec 64
  word3 : Vec 64
  word4 : Vec 64
  word5 : Vec 64
  word6 : Vec 64
  word7 : Vec 64
  q     : Limbs
  r     : Limbs
  residues : List ReduceResidues

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let word0 ← input "word0" 64
  let word1 ← input "word1" 64
  let word2 ← input "word2" 64
  let word3 ← input "word3" 64
  let word4 ← input "word4" 64
  let word5 ← input "word5" 64
  let word6 ← input "word6" 64
  let word7 ← input "word7" 64
  let q ← limbs "q"
  let r ← limbs "r"
  let residues ← pairWidths.mapM reduceResidueInputs
  return ⟨word0, word1, word2, word3, word4, word5, word6, word7, q, r, residues⟩

/-- The chip's checks, of its inputs. -/
def checks (m : Nat) (inputs : Inputs) : BuilderM Unit := do
  let zero ← constant 64 0
  let zero' ← constant 63 0
  checkReduce m ⟨⟨inputs.word0, inputs.word1, inputs.word2, zero'⟩,
    ⟨inputs.word3, inputs.word4, inputs.word5, zero'⟩, ⟨inputs.word6, inputs.word7, zero, zero'⟩,
    inputs.q, inputs.r⟩ inputs.residues

/-- The chip's program: the inputs, then the checks. -/
def program (m : Nat) : BuilderM Unit := inputs >>= checks m

/-- The wide reduction chip for the modulus `m`. It is irreducible, so that elaboration never
evaluates it. -/
@[irreducible] def reduceChip (m : Nat) : Chip := build inputs (checks m)

theorem reduceChip_eq (m : Nat) : reduceChip m = build inputs (checks m) := by
  unfold reduceChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs, with `id` finding the first by name: the eight words, the limbs of the
quotient and the remainder, and the residues, which are found by position. -/
def inputSegmentsOf (id : String → Nat) : List Segment :=
  [⟨64, 1, #v[id "word0"]⟩, ⟨64, 1, #v[id "word1"]⟩, ⟨64, 1, #v[id "word2"]⟩,
    ⟨64, 1, #v[id "word3"]⟩, ⟨64, 1, #v[id "word4"]⟩, ⟨64, 1, #v[id "word5"]⟩,
    ⟨64, 1, #v[id "word6"]⟩, ⟨64, 1, #v[id "word7"]⟩] ++
    ["q", "r"].flatMap (Chord.limbSegments id) ++
    pairWidths.zipIdx.flatMap fun (j, pair) => (List.range 5).flatMap fun value =>
      let first := 16 + 15 * pair + 3 * value
      [⟨2 * j, 1, #v[first]⟩, ⟨j, 1, #v[first + 1]⟩, ⟨j + 1, 1, #v[first + 2]⟩]

/-- The chip's inputs. -/
def inputSegments (m : Nat) : List Segment := inputSegmentsOf (reduceChip m).input

/-- What soundness rests on, of what the declaration of the inputs alone builds. -/
theorem declaredSoundChecks :
    (⟨inputSegmentsOf declaredChip.input, []⟩ : Interface).InputsOf declaredChip ∧
      declaredChip.Sound = true ∧ declaredChip.committedWidths.all (· ≤ 64) = true := by
  decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks (m : Nat) :
    (⟨inputSegments m, []⟩ : Interface).InputsOf (reduceChip m) ∧
      (reduceChip m).Sound = true ∧ (reduceChip m).committedWidths.all (· ≤ 64) = true := by
  have hinput : (reduceChip m).input = declaredChip.input := by
    rw [reduceChip_eq]; exact build_input inputs (checks m)
  have hsegments : inputSegments m = inputSegmentsOf declaredChip.input := by
    unfold inputSegments
    rw [hinput]
  rw [hsegments, reduceChip_eq]
  exact build_sound declaredSoundChecks

/-- The wide reduction chip for `m`, named `name`, with its interface. -/
def reduce (name : String) (m : Nat) : TypedChip where
  name := name
  chip := reduceChip m
  interface := ⟨inputSegments m, []⟩
  sound := soundChecks m

end Gadgets.WideReduce
