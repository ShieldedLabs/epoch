import EpochCurve.ChordAddition
import Epoch.Proofs.Gadgets.CompleteAdd
import Epoch.Proofs.Gadgets.CompleteAddition

/-!
# The complete addition's equations are the curve's

`additionSum_correct`: the equations the complete addition chip and its two products enforce,
read in the field, give the sum of two points of the Pallas curve in every case.
`completeAdd_sound`: so the complete addition, as a circuit program, adds points of the curve.
-/

namespace Gadgets.CompleteAdd

open Arithmetization Gadgets.FieldProduct Gadgets.Chord Gadgets.ChordAddition Pallas
  Pallas.Addition

/-- The equations give the sum of two finite points. -/
theorem additionSum_affine (x y u v : F) (hP : (Point.affine x y).onCurve)
    (hQ : (Point.affine u v).onCurve) {xx s sumX sumY : Nat} (hxx : xx = (x * x).val)
    (h : AdditionSum baseModulus x.val y.val u.val v.val xx s sumX sumY) :
    sumX = (coordinates ((Point.affine x y).add (.affine u v))).1.val ∧
      sumY = (coordinates ((Point.affine x y).add (.affine u v))).2.val := by
  obtain ⟨hline, hsum⟩ := h
  have hpos : 0 < baseModulus := by decide
  have hlt : ∀ z : F, z.val < baseModulus := fun z => ZMod.val_lt z
  have hval : ∀ z w : F, z.val = w.val ↔ z = w :=
    fun z w => ⟨fun h => ZMod.val_injective _ h, fun h => congrArg _ h⟩
  have hy : y ≠ 0 := affine_y_ne_zero hP
  have hv : v ≠ 0 := affine_y_ne_zero hQ
  have hyn : y.val ≠ 0 := mt (ZMod.val_eq_zero y).mp hy
  have hvn : v.val ≠ 0 := mt (ZMod.val_eq_zero v).mp hv
  have hopposite : (x.val = u.val ∧ y.val ≠ v.val) ↔ vertical (x, y) (u, v) := by
    unfold vertical
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨(hval _ _).mp h₁, fun h => h₂ (congrArg _ h.1)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨congrArg _ h₁, fun h => h₂ ⟨(hval _ _).mp h, hy⟩⟩
  have key := Addition.correct (.affine x y) (.affine u v) hP hQ (s : F) (fun _ _ hnv => by
    have h₁ := congrArg (Nat.cast : Nat → F) (hline hyn hvn (mt hopposite.mp hnv))
    show (s : F) * (if x = u then y + y else u - x) =
      if x = u then x * x + (x * x + x * x) else v - y
    by_cases hx : x = u
    · subst hx
      rw [ite_eq_left rfl, ite_eq_left rfl] at h₁
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, hxx]
        at h₁
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact h₁
    · rw [ite_eq_right (mt (hval x u).mp hx), ite_eq_right (mt (hval x u).mp hx),
        ZMod.natCast_mod, Nat.cast_mul, cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ (hlt _),
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at h₁
      rw [ite_eq_right hx, ite_eq_right hx]
      exact h₁)
  rw [← key]
  have han : ((x, y) : F × F) ≠ (0, 0) := fun e => hy (congrArg Prod.snd e)
  have hbn : ((u, v) : F × F) ≠ (0, 0) := fun e => hv (congrArg Prod.snd e)
  show sumX = (result (x, y) (u, v) (s : F)).1.val ∧ sumY = (result (x, y) (u, v) (s : F)).2.val
  rw [result, ite_eq_right han, ite_eq_right hbn]
  rw [ite_eq_right hyn, ite_eq_right hvn] at hsum
  by_cases hvert : vertical (x, y) (u, v)
  · rw [ite_eq_left hvert]
    rw [ite_eq_left (hopposite.mpr hvert)] at hsum
    exact ⟨(congrArg Prod.fst hsum).trans ZMod.val_zero.symm,
      (congrArg Prod.snd hsum).trans ZMod.val_zero.symm⟩
  · rw [ite_eq_right hvert]
    rw [ite_eq_right (mt hopposite.mp hvert)] at hsum
    have hcx : ((chordX baseModulus x.val u.val s : Nat) : F) = (s : F) * s - x - u := by
      unfold chordX
      rw [cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ (hlt _), ZMod.natCast_mod,
        Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hcxlt : chordX baseModulus x.val u.val s < baseModulus := Nat.mod_lt _ hpos
    have h₁ := congrArg Prod.fst hsum
    have h₂ := congrArg Prod.snd hsum
    simp only at h₁ h₂
    refine ⟨eq_val_of_cast (by rw [h₁]; exact hcxlt) ?_,
      eq_val_of_cast (by rw [h₂]; exact Nat.mod_lt _ hpos) ?_⟩
    · rw [h₁, hcx]; rfl
    · rw [h₂, cast_sub_mod _ _ (hlt _), ZMod.natCast_mod, Nat.cast_mul,
        cast_sub_mod _ _ hcxlt, hcx, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rfl

/-- **The complete addition's equations give the curve's sum**, for any two points of the curve,
with `xx` the square of the left point's `x`. -/
theorem additionSum_correct (P Q : Point) (hP : P.onCurve) (hQ : Q.onCurve)
    {xx s sumX sumY : Nat} (hxx : xx = ((coordinates P).1 * (coordinates P).1).val)
    (h : AdditionSum baseModulus (coordinates P).1.val (coordinates P).2.val
      (coordinates Q).1.val (coordinates Q).2.val xx s sumX sumY) :
    sumX = (coordinates (P.add Q)).1.val ∧ sumY = (coordinates (P.add Q)).2.val := by
  cases P with
  | identity =>
    have hsum := h.2
    rw [ite_eq_left (show (coordinates Point.identity).2.val = 0 from ZMod.val_zero)] at hsum
    exact ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum⟩
  | affine x y =>
    cases Q with
    | identity =>
      have hsum := h.2
      have hyn : (coordinates (Point.affine x y)).2.val ≠ 0 :=
        mt (ZMod.val_eq_zero _).mp (affine_y_ne_zero hP)
      rw [ite_eq_right hyn,
        ite_eq_left (show (coordinates Point.identity).2.val = 0 from ZMod.val_zero)] at hsum
      exact ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum⟩
    | affine u v => exact additionSum_affine x y u v hP hQ hxx h

end Gadgets.CompleteAdd

namespace Gadgets.CompleteAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.CompleteAdd Pallas
  Pallas.Addition

/-- **The complete addition is sound.** Where its constraints hold on values that hold two
points of the curve, its result holds their sum. -/
theorem completeAdd_sound (left right : PointValue) :
    Spec (completeAdd left right) (fun r env => ∀ P Q : Point, P.onCurve → Q.onCurve →
      Encodes env left P → Encodes env right Q → Encodes env r (P.add Q)) :=
  (completeAdd_spec left right).mono fun r env h P Q hP hQ ⟨hx, hy⟩ ⟨hu, hv⟩ => by
    have hprime : prime = baseModulus := rfl
    have hlt : ∀ z : F, z.val < prime := fun z => by rw [hprime]; exact ZMod.val_lt z
    obtain ⟨s, -, hsum⟩ := h (by rw [hx]; exact hlt _) (by rw [hy]; exact hlt _)
      (by rw [hu]; exact hlt _) (by rw [hv]; exact hlt _)
    rw [hx, hy, hu, hv, hprime] at hsum
    exact additionSum_correct P Q hP hQ (ZMod.val_mul _ _).symm hsum

end Gadgets.CompleteAddition
