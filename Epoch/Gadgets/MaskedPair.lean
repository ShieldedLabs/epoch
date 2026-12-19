import Epoch.Gadgets.FieldLimbs
import Epoch.Gadgets.Chord
import Epoch.Gadgets.ChordAddition

/-!
# The masked pair chip

`a X + c Y` for two bits `a` and `c` and two points `X` and `Y`, given the two points and their
sum: the point at infinity, held as `(0, 0)`, one of the points, or the sum.
-/

namespace Gadgets.MaskedPair

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.ChordAddition

/-- The values the chip takes, in order, by the names of their limbs' inputs. -/
def valueNames : List String :=
  ["first_x", "first_y", "second_x", "second_y", "both_x", "both_y"]

/-- `first` for the bits `(1, 0)`, `second` for `(0, 1)`, `both` for `(1, 1)`, and zero. -/
def pick (a c : Vec 1) (first second both : Limbs) : BuilderM Limbs := do
  select c (← select a both second) (← keepWhere a first)

/-- The chip's inputs: the two bits `a` and `c`, and the three points. -/
structure Inputs where
  a       : Vec 1
  c       : Vec 1
  firstX  : Limbs
  firstY  : Limbs
  secondX : Limbs
  secondY : Limbs
  bothX   : Limbs
  bothY   : Limbs

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  return ⟨← input "a" 1, ← input "c" 1, ← limbs "first_x", ← limbs "first_y", ← limbs "second_x",
    ← limbs "second_y", ← limbs "both_x", ← limbs "both_y"⟩

/-- The chip's checks, of its inputs: it gives out the point the two bits name. -/
def checks (inputs : Inputs) : BuilderM Unit := do
  let ⟨a, c, firstX, firstY, secondX, secondY, bothX, bothY⟩ := inputs
  let x ← pick a c firstX secondX bothX
  let y ← pick a c firstY secondY bothY
  x.output "x"
  y.output "y"

/-- The chip's program: the inputs, then the checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The masked pair chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def pairChip : Chip := build inputs checks

theorem pairChip_eq : pairChip = build inputs checks := by
  unfold pairChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs, with `id` finding each by name: the bits, then each value's limbs. -/
def inputSegmentsOf (id : String → Nat) : List Segment :=
  [⟨1, 1, #v[id "a"]⟩, ⟨1, 1, #v[id "c"]⟩] ++ valueNames.flatMap (Chord.limbSegments id)

/-- The chip's inputs. -/
def inputSegments : List Segment := inputSegmentsOf pairChip.input

/-- The chip's outputs: the limbs of the point's two coordinates. -/
def outputSegments : List Segment := ["x", "y"].flatMap (Chord.limbSegments pairChip.output)

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨inputSegmentsOf declaredChip.input, outputSegments⟩ : Interface).InputsOf declaredChip ∧
      declaredChip.Sound = true ∧ declaredChip.committedWidths.all (· ≤ 64) = true := by
  decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨inputSegments, outputSegments⟩ : Interface).InputsOf pairChip ∧
      pairChip.Sound = true ∧ pairChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : pairChip.input = declaredChip.input := by
    rw [pairChip_eq]; exact build_input inputs checks
  have hsegments : inputSegments = inputSegmentsOf declaredChip.input := by
    unfold inputSegments
    rw [hinput]
  rw [hsegments, pairChip_eq]
  exact build_sound declaredSoundChecks

/-- The masked pair chip, with its interface. -/
def pair : TypedChip where
  name := "pallas masked pair"
  chip := pairChip
  interface := ⟨inputSegments, outputSegments⟩
  sound := soundChecks

/-- `a first + c second` for the bits `a` and `c`, given `both`, the two points' sum: one call
of the masked pair chip. -/
def maskedPair (a c : Value 1) (first second both : PointValue) : CircuitM PointValue := do
  let inputs : Values inputSegments :=
    (#v[a], #v[c], first.x.low, first.x.top, first.y.low, first.y.top, second.x.low, second.x.top,
      second.y.low, second.y.top, both.x.low, both.x.top, both.y.low, both.y.top, ())
  let (xLow, xTop, yLow, yTop, ()) ← callTyped pair inputs
  return ⟨⟨xLow, xTop⟩, ⟨yLow, yTop⟩⟩

end Gadgets.MaskedPair
