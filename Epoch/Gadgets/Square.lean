import Epoch.Gadgets.FieldSquare
import Epoch.Gadgets.FieldValue
import Epoch.Gadgets.Chord

/-!
# The field square chip

`a * a = p * q + r` and `r < p`, for the Pallas base field's prime: the product chip's check for
equal factors, with three values' residues and the square's shorter sum.
-/

namespace Gadgets.Square

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-- The chip's inputs: `a`, `q` and `r`, in limbs, then each width's residues of the three. -/
structure Inputs where
  a        : Limbs
  q        : Limbs
  r        : Limbs
  residues : List SquareResidues

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let a ← limbs "a"
  let q ← limbs "q"
  let r ← limbs "r"
  let residues ← squareResidueInputs "a" "q" "r"
  return ⟨a, q, r, residues⟩

/-- The square's checks, of the inputs. -/
def checks (x : Inputs) : BuilderM Unit := checkSquare x.a x.q x.r x.residues

/-- The chip's program: the inputs, then the square's checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The field square chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def squareChip : Chip := build inputs checks

theorem squareChip_eq : squareChip = build inputs checks := by
  unfold squareChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's first inputs: the limbs of `a`, `q` and `r`, with `id` finding each by name. -/
def limbSegmentsOf (id : String → Nat) : List Segment :=
  ["a", "q", "r"].flatMap (Chord.limbSegments id)

/-- The chip's first inputs. -/
def limbInputSegments : List Segment := limbSegmentsOf squareChip.input

/-- The chip's other inputs: for each width, the fold and two residues of each of the three,
found by position. -/
def residueInputSegments : List Segment :=
  pairWidths.zipIdx.flatMap fun (j, pair) => (List.range 3).flatMap fun value =>
    let first := 12 + 9 * pair + 3 * value
    [⟨2 * j, 1, #v[first]⟩, ⟨j, 1, #v[first + 1]⟩, ⟨j + 1, 1, #v[first + 2]⟩]

/-- What soundness rests on, of what the declaration of the inputs alone builds. -/
theorem declaredSoundChecks :
    (⟨limbSegmentsOf declaredChip.input ++ residueInputSegments, []⟩ : Interface).InputsOf
        declaredChip ∧ declaredChip.Sound = true ∧
      declaredChip.committedWidths.all (· ≤ 64) = true := by decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨limbInputSegments ++ residueInputSegments, []⟩ : Interface).InputsOf squareChip ∧
      squareChip.Sound = true ∧ squareChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : squareChip.input = declaredChip.input := by
    rw [squareChip_eq]; exact build_input inputs checks
  have hsegments : limbInputSegments = limbSegmentsOf declaredChip.input := by
    unfold limbInputSegments
    rw [hinput]
  rw [hsegments, squareChip_eq]
  exact build_sound declaredSoundChecks

/-- The field square chip, with its interface. -/
def square : TypedChip where
  name := "pallas field square"
  chip := squareChip
  interface := ⟨limbInputSegments ++ residueInputSegments, []⟩
  sound := soundChecks

/-- Asserts that `r` is `a * a` in the base field, below the prime: one call of the field
square chip, with the quotient and every residue a private input that a hint computes. -/
def assertSquare (a r : FieldValue) : CircuitM Unit := do
  let q ← hintedFieldValue (.productQuotient prime) [a, a]
  let limbs : Values limbInputSegments := (a.low, a.top, q.low, q.top, r.low, r.top, ())
  let _ ← callTyped square (joinValues limbs
    (← hintedValues residueInputSegments (residueSources ([a, q, r].map (·.hintArgument)))))

end Gadgets.Square
