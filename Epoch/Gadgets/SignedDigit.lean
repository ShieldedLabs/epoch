import Epoch.Gadgets.FieldLimbs
import Epoch.Gadgets.Chord

/-!
# The signed digit chip

One digit of a scalar multiplication over four points `X₁` to `X₄`: the sum
`d₁ X₁ + d₂ X₂ + d₃ X₃ + d₄ X₄` with every `dᵢ` either `1` or `-1`, from one bit for each. The
caller's table holds the eight sums with `d₁ = 1`, entry `4 b₂ + 2 b₃ + b₄` for the bits of
`d₂`, `d₃` and `d₄`, each with the square of its `x`. A negative `d₁` takes the negation of the
entry for the other three signs flipped: the same `x`, and `-y`. With the point the chip gives
out the numerator `3 x^2` of its tangent, which the double-and-add step takes.
-/

namespace Gadgets.SignedDigit

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-- One of eight values, by three bits: `entries[4 high + 2 middle + low]`. -/
def pick (high middle low : Vec 1) (e0 e1 e2 e3 e4 e5 e6 e7 : Limbs) : BuilderM Limbs := do
  let p0 ← select low e1 e0
  let p1 ← select low e3 e2
  let p2 ← select low e5 e4
  let p3 ← select low e7 e6
  let q0 ← select middle p1 p0
  let q1 ← select middle p3 p2
  select high q1 q0

/-- A table entry's inputs: its `x`, its `y` and the square of its `x`, in limbs. -/
structure Entry where
  x      : Limbs
  y      : Limbs
  square : Limbs

/-- An entry of the table, as inputs of the three names. -/
def entry (x y square : String) : BuilderM Entry := do
  return ⟨← limbs x, ← limbs y, ← limbs square⟩

/-- The chip's inputs: the four signs' bits, and the eight entries. -/
structure Inputs where
  sign1 : Vec 1
  sign2 : Vec 1
  sign3 : Vec 1
  sign4 : Vec 1
  e0 : Entry
  e1 : Entry
  e2 : Entry
  e3 : Entry
  e4 : Entry
  e5 : Entry
  e6 : Entry
  e7 : Entry

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let sign1 ← input "sign1" 1
  let sign2 ← input "sign2" 1
  let sign3 ← input "sign3" 1
  let sign4 ← input "sign4" 1
  let e0 ← entry "x0" "y0" "s0"
  let e1 ← entry "x1" "y1" "s1"
  let e2 ← entry "x2" "y2" "s2"
  let e3 ← entry "x3" "y3" "s3"
  let e4 ← entry "x4" "y4" "s4"
  let e5 ← entry "x5" "y5" "s5"
  let e6 ← entry "x6" "y6" "s6"
  let e7 ← entry "x7" "y7" "s7"
  return ⟨sign1, sign2, sign3, sign4, e0, e1, e2, e3, e4, e5, e6, e7⟩

/-- The chip's checks, of its inputs: the entry the signs name, negated for a negative `d₁`,
and three times the square of its `x`. -/
def checks (inputs : Inputs) : BuilderM Unit := do
  let ⟨positive, sign2, sign3, sign4, e0, e1, e2, e3, e4, e5, e6, e7⟩ := inputs
  let one ← constant 1 1
  let flip ← xor positive one
  let high ← xor sign2 flip
  let middle ← xor sign3 flip
  let low ← xor sign4 flip
  let x ← pick high middle low e0.x e1.x e2.x e3.x e4.x e5.x e6.x e7.x
  let y ← pick high middle low e0.y e1.y e2.y e3.y e4.y e5.y e6.y e7.y
  let square ← pick high middle low e0.square e1.square e2.square e3.square e4.square
    e5.square e6.square e7.square
  let tangent ← addField prime square (← addField prime square square)
  let zero : Limbs := ⟨← constant 64 0, ← constant 64 0, ← constant 64 0, ← constant 63 0⟩
  let signed ← choose positive y (← subtract prime zero y)
  x.output "x"
  signed.output "y"
  tangent.output "t"

/-- The chip's program: the inputs, then the checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The signed digit chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def digitChip : Chip := build inputs checks

theorem digitChip_eq : digitChip = build inputs checks := by
  unfold digitChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The names of the entries' values, in the inputs' order. -/
def entryNames : List String :=
  ["x0", "y0", "s0", "x1", "y1", "s1", "x2", "y2", "s2", "x3", "y3", "s3", "x4", "y4", "s4",
    "x5", "y5", "s5", "x6", "y6", "s6", "x7", "y7", "s7"]

/-- The chip's inputs, with `id` finding each by name: the signs, then each entry's limbs. -/
def inputSegmentsOf (id : String → Nat) : List Segment :=
  [⟨1, 1, #v[id "sign1"]⟩, ⟨1, 1, #v[id "sign2"]⟩, ⟨1, 1, #v[id "sign3"]⟩,
    ⟨1, 1, #v[id "sign4"]⟩] ++ entryNames.flatMap (Chord.limbSegments id)

/-- The chip's inputs. -/
def inputSegments : List Segment := inputSegmentsOf digitChip.input

/-- The chip's outputs: the limbs of the chosen `x`, `y` and tangent's numerator. -/
def outputSegments : List Segment := ["x", "y", "t"].flatMap (Chord.limbSegments digitChip.output)

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨inputSegmentsOf declaredChip.input, outputSegments⟩ : Interface).InputsOf declaredChip ∧
      declaredChip.Sound = true ∧ declaredChip.committedWidths.all (· ≤ 64) = true := by
  decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨inputSegments, outputSegments⟩ : Interface).InputsOf digitChip ∧
      digitChip.Sound = true ∧ digitChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : digitChip.input = declaredChip.input := by
    rw [digitChip_eq]; exact build_input inputs checks
  have hsegments : inputSegments = inputSegmentsOf declaredChip.input := by
    unfold inputSegments
    rw [hinput]
  rw [hsegments, digitChip_eq]
  exact build_sound declaredSoundChecks

/-- The signed digit chip, with its interface. -/
def digit : TypedChip where
  name := "pallas signed digit"
  chip := digitChip
  interface := ⟨inputSegments, outputSegments⟩
  sound := soundChecks

end Gadgets.SignedDigit
