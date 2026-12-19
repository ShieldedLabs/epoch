import Epoch.Spec.Pallas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Primality
import Mathlib.Tactic.LinearCombination

/-!
# The Pallas base field

The base field's modulus is prime, so numbers below it are a field (`F`); the specification's
inverse is the field's; and no point of the curve has `y = 0`, which is what lets a circuit hold
the point at infinity as `(0, 0)`.

The statements and proofs follow ShieldedLabs/epoch-joinsplit's `lean/Proofs/Curve`.
-/

namespace Pallas

set_option maxHeartbeats 4000000 in
theorem basePrime : Nat.Prime baseModulus := by
  unfold baseModulus
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 463, 539204044132271846773, 8999194758858563409123804352480028797519453] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 2531, 115603, 1197907, 22160661629, 325086459374267] },
    .lucas { root := 2, primeFactors := [2, 509, 413527, 772231] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 25741] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 11, 13] },
    .lucas { root := 3, primeFactors := [2, 3, 41] },
    .lucas { root := 3, primeFactors := [2, 7, 19, 41655379] },
    .lucas { root := 2, primeFactors := [2, 3, 6942563] },
    .lucas { root := 2, primeFactors := [2, 11, 17, 19, 977] },
    .lucas { root := 3, primeFactors := [2, 3, 53, 3767] },
    .lucas { root := 5, primeFactors := [2, 7, 269] },
    .lucas { root := 2, primeFactors := [2, 3, 19267] },
    .lucas { root := 3, primeFactors := [2, 3, 13, 19] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 23] },
    .lucas { root := 5, primeFactors := [2, 3, 89, 14923, 417677162933] },
    .lucas { root := 2, primeFactors := [2, 59, 1973, 897019] },
    .lucas { root := 2, primeFactors := [2, 3, 149503] },
    .lucas { root := 3, primeFactors := [2, 3, 24917] },
    .lucas { root := 2, primeFactors := [2, 6229] },
    .lucas { root := 2, primeFactors := [2, 3, 173] },
    .lucas { root := 2, primeFactors := [2, 17, 29] },
    .lucas { root := 2, primeFactors := [2, 3, 829] }])


instance : Fact baseModulus.Prime := ⟨basePrime⟩

/-- The base field. Its elements are the specification's: numbers below the prime. -/
abbrev F := ZMod baseModulus

/-- The specification's inverse, as a function of the field. -/
def powInv (d : F) : F := inverse d

/-- The specification's inverse is the field's. -/
theorem powInv_eq (d : F) : powInv d = d⁻¹ := by
  show ((Nat.powMod d.val (baseModulus - 2) baseModulus : Nat) : F) = d⁻¹
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  by_cases hd : d = 0
  · simp [hd, show baseModulus - 2 ≠ 0 by decide]
  apply mul_right_cancel₀ hd
  rw [← pow_succ, show baseModulus - 2 + 1 = baseModulus - 1 by decide,
    ZMod.pow_card_sub_one_eq_one hd, inv_mul_cancel₀ hd]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Every point of the curve's plane on the curve has non-zero `y`: `-5` is not a cube. -/
theorem affine_y_ne_zero {x y : F} (onCurve : (Point.affine x y).onCurve) : y ≠ 0 := by
  intro hy
  change y * y = x * x * x + 5 at onCurve
  rw [hy, zero_mul] at onCurve
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul, zero_add] at onCurve
    exact (by decide : (0 : F) ≠ 5) onCurve
  have cube : x ^ 3 = (-5 : F) := by linear_combination -onCurve
  let e := (baseModulus - 1) / 3
  have expEq : 3 * e = baseModulus - 1 := by decide
  have h := congrArg (fun z : F => z ^ e) cube
  change (x ^ 3) ^ e = (-5 : F) ^ e at h
  rw [← pow_mul, expEq, ZMod.pow_card_sub_one_eq_one hx] at h
  have residue : (Nat.powMod (-5 : F).val e baseModulus : F) = (-5 : F) ^ e := by
    rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]
  exact (by decide : (Nat.powMod (-5 : F).val e baseModulus : F) ≠ 1) (residue.trans h.symm)

end Pallas
