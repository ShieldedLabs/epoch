import EpochCurve.ChordAddition
import Epoch.Proofs.Gadgets.TableAddition

/-!
# The table step adds points of the curve

`stepAdd_sound`: where the table step addition's constraints hold on a point of the Pallas curve,
a table's entry and the entry's double, its result is the point plus the entry. The circuit's
statement is the step's equations over numbers modulo the prime (`stepAdd_spec`, proved without
mathlib); here they are read in the field.
-/

namespace Gadgets.TableAddition

open Arithmetization Gadgets.FieldProduct Gadgets.Chord Gadgets.ChordAddition Pallas
  Pallas.Addition

/-- A non-zero field element and its negation have numbers of different parity, the prime being
odd. -/
theorem parity_neg {v : F} (hv : v ≠ 0) : (-v).val % 2 ≠ v.val % 2 := by
  have hlt := ZMod.val_lt v
  have hpos : v.val ≠ 0 := fun h => hv ((ZMod.val_eq_zero v).mp h)
  have hodd : baseModulus % 2 = 1 := by decide
  rw [ZMod.neg_val, ite_eq_right hv]
  omega

/-- Two points of the curve with the same `x`, and `y` of the same parity, are the same point. -/
theorem affine_eq_of_parity {x y v : F} (hP : (Point.affine x y).onCurve)
    (hT : (Point.affine x v).onCurve) (hparity : y.val % 2 = v.val % 2) : y = v := by
  have hsquares : y * y = v * v := by
    change y * y = x * x * x + 5 at hP
    change v * v = x * x * x + 5 at hT
    rw [hP, hT]
  rcases mul_self_eq_mul_self_iff.mp hsquares with h | h
  · exact h
  · exact absurd (h ▸ hparity) (parity_neg (affine_y_ne_zero hT))

/-- The step's equations give the curve's sum, for points of the curve's plane. -/
theorem stepSum_affine (x y u v : F) (hP : (Point.affine x y).onCurve)
    (hT : (Point.affine u v).onCurve) {s sumX sumY : Nat}
    (h : StepSum baseModulus x.val y.val u.val v.val
      (coordinates ((Point.affine u v).add (.affine u v))).1.val
      (coordinates ((Point.affine u v).add (.affine u v))).2.val s sumX sumY) :
    sumX = (coordinates ((Point.affine x y).add (.affine u v))).1.val ∧
      sumY = (coordinates ((Point.affine x y).add (.affine u v))).2.val := by
  obtain ⟨hy, -, hparity, hline, hsum⟩ := h
  have hlt : ∀ z : F, z.val < baseModulus := fun z => ZMod.val_lt z
  have hne : ∀ z w : F, z ≠ w → z.val ≠ w.val := fun z w hz h => hz (ZMod.val_injective _ h)
  have hv := affine_y_ne_zero hT
  have hy' : y ≠ 0 := fun h0 => hy (by rw [h0]; exact ZMod.val_zero)
  by_cases hx : x = u
  · subst hx
    rw [ite_eq_left rfl] at hsum
    have hsame : y = v := affine_eq_of_parity hP hT (hparity rfl)
    subst hsame
    exact ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum⟩
  · rw [ite_eq_right (hne _ _ hx)] at hsum
    have key := Chord.correct (.affine x y) (.affine u v) hP hT (s : F)
      (fun _ _ hsame => absurd hsame hx)
      (fun _ _ _ => by
        have := congrArg (Nat.cast : Nat → F) (hline (hne _ _ hx))
        rw [ZMod.natCast_mod, Nat.cast_mul, cast_sub_mod _ _ (hlt _),
          cast_sub_mod _ _ (hlt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
        exact this)
    rw [← key]
    have hpos : 0 < baseModulus := by decide
    have hcx : ((chordX baseModulus x.val u.val s : Nat) : F) = (s : F) * s - x - u := by
      unfold chordX
      rw [cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ (hlt _), ZMod.natCast_mod,
        Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hcxlt : chordX baseModulus x.val u.val s < baseModulus := Nat.mod_lt _ hpos
    have h₁ := congrArg Prod.fst hsum
    have h₂ := congrArg Prod.snd hsum
    simp only at h₁ h₂
    have hout : Chord.output (coordinates (.affine x y)) (coordinates (.affine u v)) (s : F) =
        formula (x, y) (u, v) (s : F) := by
      show (if y = 0 then _ else if v = 0 then _ else if x = u then _ else _) = _
      rw [ite_eq_right hy', ite_eq_right hv, ite_eq_right hx]
      rfl
    rw [hout]
    refine ⟨eq_val_of_cast (by rw [h₁]; exact hcxlt) ?_,
      eq_val_of_cast (by rw [h₂]; exact Nat.mod_lt _ hpos) ?_⟩
    · rw [h₁, hcx]; rfl
    · rw [h₂, cast_sub_mod _ _ (hlt _), ZMod.natCast_mod, Nat.cast_mul,
        cast_sub_mod _ _ hcxlt, hcx, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rfl

/-- **The step's equations give the curve's sum**, for a point `P`, a table's entry `T` that is
not the point at infinity, and the entry's double. -/
theorem stepSum_correct (P T : Point) (hP : P.onCurve) (hT : T.onCurve)
    (hfinite : T ≠ .identity) {s sumX sumY : Nat}
    (h : StepSum baseModulus (coordinates P).1.val (coordinates P).2.val
      (coordinates T).1.val (coordinates T).2.val (coordinates (T.add T)).1.val
      (coordinates (T.add T)).2.val s sumX sumY) :
    sumX = (coordinates (P.add T)).1.val ∧ sumY = (coordinates (P.add T)).2.val := by
  cases P with
  | identity => exact absurd ZMod.val_zero h.1
  | affine x y =>
    cases T with
    | identity => exact absurd rfl hfinite
    | affine u v => exact stepSum_affine x y u v hP hT h

/-- **The table step addition is sound.** Where its constraints hold on values that hold a point
of the curve, a table's entry that is not the point at infinity, and the entry's double, its
result holds the point plus the entry. -/
theorem stepAdd_sound (point entry twice : PointValue) :
    Spec (stepAdd point entry twice) (fun r env => ∀ P T : Point, P.onCurve → T.onCurve →
      T ≠ .identity → Encodes env point P → Encodes env entry T →
      Encodes env twice (T.add T) → Encodes env r (P.add T)) :=
  (stepAdd_spec point entry twice).mono fun r env h P T hP hT hfinite ⟨hx, hy⟩ ⟨hu, hv⟩
      ⟨htx, hty⟩ => by
    have hprime : prime = baseModulus := rfl
    have hlt : ∀ z : F, z.val < prime := fun z => by rw [hprime]; exact ZMod.val_lt z
    obtain ⟨s, -, hsum⟩ := h (by rw [hx]; exact hlt _) (by rw [hy]; exact hlt _)
      (by rw [hu]; exact hlt _) (by rw [hv]; exact hlt _)
    rw [hx, hy, hu, hv, htx, hty, hprime] at hsum
    exact stepSum_correct P T hP hT hfinite hsum

end Gadgets.TableAddition
