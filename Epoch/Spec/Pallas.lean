import Init.Data.Nat.PowMod

/-!
# The Pallas curve

The curve `y^2 = x^3 + 5` over its base field, in affine coordinates, with complete addition:
the group the Recovery JoinSplit's keys and commitments live in. It needs nothing but Lean's
core: no circuit code, no hints, and no library of algebra.
-/

namespace Pallas

/-- The Pallas base field's prime. -/
def baseModulus : Nat := 2 ^ 254 + 45560315531419706090280762371685220353

/-- An element of the base field: a number below the prime. -/
abbrev Base := Fin baseModulus

/-- `n` in the base field. -/
def field (n : Nat) : Base := ⟨n % baseModulus, Nat.mod_lt _ (by decide)⟩

/-- A point of the curve's plane, or the point at infinity. -/
inductive Point where
  | identity
  | affine (x y : Base)
  deriving DecidableEq, Inhabited

/-- The point is on the curve; the point at infinity is. -/
def Point.onCurve : Point → Prop
  | .identity => True
  | .affine x y => y * y = x * x * x + field 5

/-- The inverse of a non-zero field element, by Fermat's little theorem. -/
def inverse (x : Base) : Base := field (Nat.powMod x.val (baseModulus - 2) baseModulus)

/-- Complete addition in affine coordinates: the chord through two points, the tangent at a
doubled point, and the point at infinity for opposite points. -/
def Point.add : Point → Point → Point
  | .identity, q => q
  | p, .identity => p
  | .affine x y, .affine u v =>
    if x = u && y + v = field 0 then .identity else
    let slope :=
      if x = u then field 3 * x * x * inverse (field 2 * y) else (v - y) * inverse (u - x)
    let sumX := slope * slope - x - u
    .affine sumX (slope * (x - sumX) - y)

/-- The order of the curve's group: the Pallas scalar field's prime. -/
def scalarModulus : Nat := 2 ^ 254 + 45560315531506369815346746415080538113

/-- A cube root of one in the base field: `(x, y) ↦ (zeta * x, y)` maps the curve to itself. -/
def zeta : Nat := 0x12ccca834acdba712caad5dc57aab1b01d1f8bd237ad31491dad5ebdfdfe4ab9

/-- The scalar `(x, y) ↦ (zeta * x, y)` multiplies every point of the curve by. -/
def lambda : Nat := 0x6819a58283e528e511db4d81cf70f5a0fed467d47c033af2aa9d2e050aa0e4f

/-- The curve's endomorphism `(x, y) ↦ (zeta * x, y)`. -/
def Point.endomorphism : Point → Point
  | .identity => .identity
  | .affine x y => .affine (field zeta * x) y

/-- The multiple `[n] P`: `P` added to itself `n` times. -/
def Point.multiple (P : Point) : Nat → Point
  | 0 => .identity
  | n + 1 => (P.multiple n).add P

/-- The point a Sinsemilla hash reaches from `initial` over digits, with generators `S`: each
digit `d` takes the point `a` to `(a + S d) + a`. -/
def sinsemillaPoint (S : Nat → Point) (initial : Point) (digits : List Nat) : Point :=
  digits.foldl (fun a d => (a.add (S d)).add a) initial

end Pallas
