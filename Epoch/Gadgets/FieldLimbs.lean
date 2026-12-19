import Epoch.Gadgets.FieldProduct

/-!
# Pallas field values in limbs

What a chip does with field values beside multiplying them: subtraction modulo the prime, the
test for zero, and the choice between two values. A value is 255 bits in limbs of 64, 64, 64 and
63 bits (`Limbs`), and every operation works limb by limb, on whole words.
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

namespace Limbs

/-- The limbs `f` gives from each limb of `x`. -/
def mapM (f : {w : Nat} → Vec w → BuilderM (Vec w)) (x : Limbs) : BuilderM Limbs := do
  return ⟨← f x.limb0, ← f x.limb1, ← f x.limb2, ← f x.limb3⟩

/-- The limbs `f` gives from each pair of limbs of `x` and `y`. -/
def zipWithM (f : {w : Nat} → Vec w → Vec w → BuilderM (Vec w)) (x y : Limbs) :
    BuilderM Limbs := do
  return ⟨← f x.limb0 y.limb0, ← f x.limb1 y.limb1, ← f x.limb2 y.limb2, ← f x.limb3 y.limb3⟩

/-- Name the four limbs outputs, `name0` to `name3`. -/
def output (name : String) (x : Limbs) : BuilderM Unit := do
  Builder.output (name ++ "0") x.limb0
  Builder.output (name ++ "1") x.limb1
  Builder.output (name ++ "2") x.limb2
  Builder.output (name ++ "3") x.limb3

end Limbs

/-- `v` with every bit inverted. -/
def complement {w : Nat} (v : Vec w) : BuilderM (Vec w) := do
  xor v (← constant w (2 ^ w - 1))

/-- `bit * value`, for a constant `value` of `width` bits: `bit` at every set bit of `value`. -/
def scaledConstant (bit : Vec 1) (width value : Nat) : BuilderM (Vec width) := do
  (List.range width).foldlM (fun word i =>
    if value.testBit i then do xor word (← place bit i width) else pure word) (← constant width 0)

/-- `x - y` modulo the prime, for `x` and `y` below it. The limbs of `x + ~y + 1` are those of
`x - y` modulo `2^255`, and the carry out of the top limb says `x ≥ y`. Where it does not, the
prime is added, modulo `2^255`. -/
def subtract (p : Nat) (x y : Limbs) : BuilderM Limbs := do
  let one ← constant 1 1
  let (difference0, carry0) ← addWithCarryOut x.limb0 (← complement y.limb0) one
  let (difference1, carry1) ← addWithCarryOut x.limb1 (← complement y.limb1) carry0
  let (difference2, carry2) ← addWithCarryOut x.limb2 (← complement y.limb2) carry1
  let (difference3, carry3) ← addWithCarryOut x.limb3 (← complement y.limb3) carry2
  let borrowed ← xor carry3 one
  let primeLimb := fun (limb width : Nat) => scaledConstant borrowed width (p / 2 ^ (64 * limb))
  let (result0, carry0) ← addWithCarryOut difference0 (← primeLimb 0 64) (← constant 1 0)
  let (result1, carry1) ← addWithCarryOut difference1 (← primeLimb 1 64) carry0
  let (result2, carry2) ← addWithCarryOut difference2 (← primeLimb 2 64) carry1
  let result3 ← addWithCarry difference3 (← primeLimb 3 63) carry2
  return ⟨result0, result1, result2, result3⟩

/-- Whether every bit of `v` is 1: the two halves of the word ANDed, an odd bit carried along,
until one bit is left. -/
def allOnes : Nat → (w : Nat) → Vec w → BuilderM (Vec 1)
  | 0, _, _ => constant 1 0
  | fuel + 1, w, v =>
    if w = 0 then constant 1 1
    else if w = 1 then pure ⟨v.expr⟩
    else do
      let half := w / 2
      let both ← and (← slice v 0 half) (← slice v half half)
      if w % 2 = 0 then allOnes fuel half both
      else
        let odd ← place (← slice v (w - 1) 1) half (half + 1)
        allOnes fuel (half + 1) (← xor (← place both 0 (half + 1)) odd)

/-- Whether every bit of `limb` is 0. -/
def isZeroWord {w : Nat} (limb : Vec w) : BuilderM (Vec 1) := do
  allOnes w w (← complement limb)

/-- Whether `x` is not zero. -/
def isNonzero (x : Limbs) : BuilderM (Vec 1) := do
  let low ← and (← isZeroWord x.limb0) (← isZeroWord x.limb1)
  let high ← and (← isZeroWord x.limb2) (← isZeroWord x.limb3)
  xor (← and low high) (← constant 1 1)

/-- `set` if `choice` is 1, and `clear` if it is 0. -/
def selectWord {w : Nat} (choice : Vec 1) (set clear : Vec w) : BuilderM (Vec w) := do
  xor clear (← and (← broadcast choice w) (← xor set clear))

/-- `whenSet` if `choice` is 1, and `whenClear` if it is 0. -/
def select (choice : Vec 1) (whenSet whenClear : Limbs) : BuilderM Limbs :=
  Limbs.zipWithM (fun {_} set clear => selectWord choice set clear) whenSet whenClear

/-- `set` if `choice` is 1, and `clear` if it is 0, as a committed vector: one AND a bit, and
nothing more to name it an output. -/
def chooseWord {w : Nat} (choice : Vec 1) (set clear : Vec w) : BuilderM (Vec w) := do
  let spread ← broadcast choice w
  let difference ← xor set clear
  let chosen ← addCommitted w (.andXor spread.expr difference.expr clear.expr)
  pushConstraint spread difference (← xor chosen clear)
  return chosen

/-- `whenSet` if `choice` is 1, and `whenClear` if it is 0, in committed limbs. -/
def choose (choice : Vec 1) (whenSet whenClear : Limbs) : BuilderM Limbs :=
  Limbs.zipWithM (fun {_} set clear => chooseWord choice set clear) whenSet whenClear

/-- The constant `n`, below `2^255`, in limbs. -/
def constantLimbs (n : Nat) : BuilderM Limbs := do
  return ⟨← constant 64 n, ← constant 64 (n / 2 ^ 64), ← constant 64 (n / 2 ^ 128),
    ← constant 63 (n / 2 ^ 192)⟩

/-- `x + y` modulo the prime, for `x` and `y` below it. The limbs of `x + y` are the sum modulo
`2^255`, with a carry out of the top; adding `2^255 - p` to them gives `x + y - p` modulo `2^255`,
with a carry out where the sum is at least the prime and did not carry. One of the two carries
says the sum is at least the prime, and then the second sum is the result. -/
def addField (p : Nat) (x y : Limbs) : BuilderM Limbs := do
  let zero ← constant 1 0
  let (sum0, carry0) ← addWithCarryOut x.limb0 y.limb0 zero
  let (sum1, carry1) ← addWithCarryOut x.limb1 y.limb1 carry0
  let (sum2, carry2) ← addWithCarryOut x.limb2 y.limb2 carry1
  let (sum3, carried) ← addWithCarryOut x.limb3 y.limb3 carry2
  let less := fun (limb width : Nat) => constant width ((2 ^ 255 - p) / 2 ^ (64 * limb))
  let (reduced0, carry0) ← addWithCarryOut sum0 (← less 0 64) zero
  let (reduced1, carry1) ← addWithCarryOut sum1 (← less 1 64) carry0
  let (reduced2, carry2) ← addWithCarryOut sum2 (← less 2 64) carry1
  let (reduced3, reached) ← addWithCarryOut sum3 (← less 3 63) carry2
  choose (← xor carried reached) ⟨reduced0, reduced1, reduced2, reduced3⟩ ⟨sum0, sum1, sum2, sum3⟩

/-- `limb` if `keep` is 1, and zero if it is 0. -/
def keepWord {w : Nat} (keep : Vec 1) (limb : Vec w) : BuilderM (Vec w) := do
  and (← broadcast keep w) limb

/-- `x` if `keep` is 1, and zero if it is 0. Its limbs are committed vectors. -/
def keepWhere (keep : Vec 1) (x : Limbs) : BuilderM Limbs :=
  x.mapM fun {_} limb => keepWord keep limb

/-- Asserts `x = y` where `guard` is 1, and nothing where it is 0. -/
def assertLimbsEqualWhere (guard : Vec 1) (x y : Limbs) : BuilderM Unit := do
  assertEqualWhere guard x.limb0 y.limb0
  assertEqualWhere guard x.limb1 y.limb1
  assertEqualWhere guard x.limb2 y.limb2
  assertEqualWhere guard x.limb3 y.limb3

end Gadgets.FieldProduct
