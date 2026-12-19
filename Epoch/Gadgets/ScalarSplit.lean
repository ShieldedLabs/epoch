import Epoch.Gadgets.FieldLimbs
import Epoch.Gadgets.Chord
import Epoch.Gadgets.FieldValue
import Epoch.Spec.Pallas

/-!
# The scalar split chip

A scalar multiplication `Q = [k]P` is checked from four small signed integers `w₁` to `w₄` with
`w₁ + λ w₂ = k (w₃ + λ w₄)` modulo the group's order `q`, `λ` being the scalar the curve's
endomorphism multiplies by, and `(w₃, w₄)` not both zero. Each `wᵢ` is `2 Eᵢ - (2^65 - 1) - eᵢ`
for a 65-bit `Eᵢ` and a bit `eᵢ`: the bits of `Eᵢ` are the signs of the multiplication's digits.

The chip holds all of that check but its three products modulo `q`, which the caller makes with
the product chip for `q`: `λ w₂`, `λ w₄` and `k (w₃ + λ w₄)`.
-/

namespace Gadgets.ScalarSplit

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Pallas

/-- The product chip for the scalar modulus. -/
def scalarProduct : TypedChip := product "pallas scalar product" scalarModulus

/-- A number below `2^128` in limbs, from its two 64-bit words. -/
def limbsOf (low high : Vec 64) : BuilderM Limbs := do
  return ⟨low, high, ← constant 64 0, ← constant 63 0⟩

/-- A sub-scalar modulo `q`: `2 E - (2^65 - 1) - e`, for `E` the 64 bits of `digits` with bit 0
of `ends` above them, and `e` bit 1 of `ends`. -/
def subScalar (digits : Vec 64) (ends : Vec 2) : BuilderM Limbs := do
  let zero ← constant 64 0
  let big ← limbsOf digits (← place (← slice ends 0 1) 0 64)
  let low ← limbsOf (← place (← slice ends 1 1) 0 64) zero
  let offset ← limbsOf (← constant 64 (2 ^ 64 - 1)) (← constant 64 1)
  let twice ← addField scalarModulus big big
  subtract scalarModulus (← subtract scalarModulus twice offset) low

/-- The chip's inputs: each sub-scalar's `digits` and `ends`, then the three products. -/
structure Inputs where
  digits1      : Vec 64
  digits2      : Vec 64
  digits3      : Vec 64
  digits4      : Vec 64
  ends1        : Vec 2
  ends2        : Vec 2
  ends3        : Vec 2
  ends4        : Vec 2
  lambdaSecond : Limbs
  lambdaFourth : Limbs
  scaled       : Limbs

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let digits1 ← input "digits1" 64
  let digits2 ← input "digits2" 64
  let digits3 ← input "digits3" 64
  let digits4 ← input "digits4" 64
  let ends1 ← input "ends1" 2
  let ends2 ← input "ends2" 2
  let ends3 ← input "ends3" 2
  let ends4 ← input "ends4" 2
  let lambdaSecond ← limbs "lambda_second"
  let lambdaFourth ← limbs "lambda_fourth"
  let scaled ← limbs "scaled"
  return ⟨digits1, digits2, digits3, digits4, ends1, ends2, ends3, ends4, lambdaSecond,
    lambdaFourth, scaled⟩

/-- The chip's checks, of its inputs: `w₃` and `w₄` are not both zero, and
`w₁ + λ w₂ = k (w₃ + λ w₄)` modulo `q`, given `λ w₂`, `λ w₄` and the right side. It gives out
`w₂`, `w₄` and `w₃ + λ w₄`, which the caller multiplies. -/
def checks (inputs : Inputs) : BuilderM Unit := do
  let ⟨digits1, digits2, digits3, digits4, ends1, ends2, ends3, ends4, lambdaSecond,
    lambdaFourth, scaled⟩ := inputs
  let one ← constant 1 1
  let first ← subScalar digits1 ends1
  let second ← subScalar digits2 ends2
  let third ← subScalar digits3 ends3
  let fourth ← subScalar digits4 ends4
  assertAndZero (← xor (← isNonzero third) one) (← xor (← isNonzero fourth) one)
  let combined ← addField scalarModulus third lambdaFourth
  let left ← addField scalarModulus first lambdaSecond
  assertLimbsEqualWhere one left scaled
  second.output "second"
  fourth.output "fourth"
  combined.output "combined"

/-- The chip's program: the inputs, then the checks. -/
def program : BuilderM Unit := inputs >>= checks

/-- The scalar split chip. It is irreducible, so that elaboration never evaluates it. -/
@[irreducible] def splitChip : Chip := build inputs checks

theorem splitChip_eq : splitChip = build inputs checks := by
  unfold splitChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The chip's inputs, with `id` finding each by name: each sub-scalar's `digits`, each one's
`ends`, and the limbs of the three products. -/
def inputSegmentsOf (id : String → Nat) : List Segment :=
  [⟨64, 1, #v[id "digits1"]⟩, ⟨64, 1, #v[id "digits2"]⟩, ⟨64, 1, #v[id "digits3"]⟩,
    ⟨64, 1, #v[id "digits4"]⟩, ⟨2, 1, #v[id "ends1"]⟩, ⟨2, 1, #v[id "ends2"]⟩,
    ⟨2, 1, #v[id "ends3"]⟩, ⟨2, 1, #v[id "ends4"]⟩] ++
    ["lambda_second", "lambda_fourth", "scaled"].flatMap (Chord.limbSegments id)

/-- The chip's inputs. -/
def inputSegments : List Segment := inputSegmentsOf splitChip.input

/-- The chip's outputs: the limbs of `w₂`, `w₄` and `w₃ + λ w₄`. -/
def outputSegments : List Segment :=
  ["second", "fourth", "combined"].flatMap (Chord.limbSegments splitChip.output)

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, and not the checks. -/
theorem declaredSoundChecks :
    (⟨inputSegmentsOf declaredChip.input, outputSegments⟩ : Interface).InputsOf declaredChip ∧
      declaredChip.Sound = true ∧ declaredChip.committedWidths.all (· ≤ 64) = true := by
  decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks :
    (⟨inputSegments, outputSegments⟩ : Interface).InputsOf splitChip ∧
      splitChip.Sound = true ∧ splitChip.committedWidths.all (· ≤ 64) = true := by
  have hinput : splitChip.input = declaredChip.input := by
    rw [splitChip_eq]; exact build_input inputs checks
  have hsegments : inputSegments = inputSegmentsOf declaredChip.input := by
    unfold inputSegments
    rw [hinput]
  rw [hsegments, splitChip_eq]
  exact build_sound declaredSoundChecks

/-- The scalar split chip, with its interface. -/
def split : TypedChip where
  name := "pallas scalar split"
  chip := splitChip
  interface := ⟨inputSegments, outputSegments⟩
  sound := soundChecks

/-! ## The split of a scalar, in a circuit program -/

/-- The four sub-scalars of a split: for each, the 64 low bits of its `E`, and two bits, the top
bit of `E` and then `e`. -/
structure SubScalars where
  digits : Vector (Value 64) 4
  ends   : Vector (Value 2) 4

/-- The hint that splits a scalar: over `a - b ω` for these `a` and `b`, whose norm
`a^2 + a b + b^2` is the group's order, and which is zero modulo it at `ω = λ`. -/
def splitHint : HintOp :=
  .scalarSplit 98231058071186745657228807397848383489 98231058071100081932162823354453065728

/-- `factor` times the sub-scalar of `digits` and `ends`, modulo the group's order `q`, as a sum
of products for a hint: `E (2 factor) + (q - factor (2^65 - 1)) + e (q - factor)`, each constant
reduced modulo `q`. -/
def subScalarProducts (digits : Value 64) (ends : Value 2) (factor : Nat) : List (List Term) :=
  let constant := fun (n : Nat) => (FieldValue.constant (n % scalarModulus)).hintArgument
  [[digits.term, (ends.slice 0 1).term], constant (2 * factor),
    constant 1, constant (scalarModulus - factor * (2 ^ 65 - 1) % scalarModulus),
    [(ends.slice 1 1).term], constant (scalarModulus - factor % scalarModulus)]

/-- Four sub-scalars `w₁` to `w₄`, private inputs, with `w₁ + λ w₂ = k (w₃ + λ w₄)` modulo the
group's order and `w₃`, `w₄` not both zero: one call of the scalar split chip and three of the
product chip for the scalar modulus. Hints compute every private input: the split of `k` gives
each sub-scalar's `digits` and `ends`, and the three products are sums of products of those,
`k (w₃ + λ w₄)` as the `w₁ + λ w₂` it equals. -/
def splitScalar (k : FieldValue) : CircuitM SubScalars :=
  composite "pallas scalar split check" do
    let digits ← Vector.ofFnM fun i : Fin 4 =>
      hintedInput 64 splitHint [k.hintArgument] (66 * i)
    let ends ← Vector.ofFnM fun i : Fin 4 =>
      hintedInput 2 splitHint [k.hintArgument] (66 * i + 64)
    let lambdaSecond ← hintedLimbs (.sumProductsRemainder scalarModulus)
      (subScalarProducts digits[1] ends[1] lambda)
    let lambdaFourth ← hintedLimbs (.sumProductsRemainder scalarModulus)
      (subScalarProducts digits[3] ends[3] lambda)
    let scaled ← hintedLimbs (.sumProductsRemainder scalarModulus)
      (subScalarProducts digits[0] ends[0] 1 ++ subScalarProducts digits[1] ends[1] lambda)
    let inputs : Values inputSegments :=
      (#v[digits[0]], #v[digits[1]], #v[digits[2]], #v[digits[3]], #v[ends[0]], #v[ends[1]],
        #v[ends[2]], #v[ends[3]], lambdaSecond.low, lambdaSecond.top, lambdaFourth.low,
        lambdaFourth.top, scaled.low, scaled.top, ())
    let (secondLow, secondTop, fourthLow, fourthTop, combinedLow, combinedTop, ()) ←
      callTyped split inputs
    assertProductModulo "pallas scalar product" scalarModulus (FieldValue.constant lambda)
      ⟨secondLow, secondTop⟩ lambdaSecond
    assertProductModulo "pallas scalar product" scalarModulus (FieldValue.constant lambda)
      ⟨fourthLow, fourthTop⟩ lambdaFourth
    assertProductModulo "pallas scalar product" scalarModulus k ⟨combinedLow, combinedTop⟩ scaled
    return ⟨digits, ends⟩

end Gadgets.ScalarSplit
