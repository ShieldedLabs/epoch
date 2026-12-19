import EpochCurve.ChordAddition
import EpochCurve.Pallas.DoubleAdd
import Epoch.Proofs.Gadgets.DoubleAddStep

/-!
# The double-and-add step is the curve's

`doubleAndAdd_sound`: where the step's constraints hold on a point `P` of the Pallas curve and an
entry `T`, with the tangent's numerator at the entry, its result is `(P + T) + P`. The circuit's
statement is the step's equations over numbers modulo the prime (`doubleAndAddOnce_spec`, proved
without mathlib); here they are read in the field.
-/

namespace Gadgets.DoubleAddition

open Arithmetization Gadgets.FieldProduct Gadgets.Chord Gadgets.ChordAddition Gadgets.DoubleAdd
  Pallas Pallas.Addition

/-- The second line's third point, read in the field: from the numbers the circuit computes for
a line of slope `s` through the point `(x, y)` and a point of `x`-coordinate `mid`. -/
theorem secondPoint_cast (x y mid s : F) {M S sumX sumY : Nat} (hM : (M : F) = mid)
    (hMlt : M < baseModulus) (hS : (S : F) = s) (hX : sumX = chordX baseModulus M x.val S)
    (hY : sumY = (S * ((x.val + baseModulus - chordX baseModulus M x.val S) % baseModulus) %
      baseModulus + baseModulus - y.val) % baseModulus) :
    sumX = (s * s - mid - x).val ∧ sumY = (s * (x - (s * s - mid - x)) - y).val := by
  have hpos : 0 < baseModulus := by decide
  have hlt : ∀ z : F, z.val < baseModulus := fun z => ZMod.val_lt z
  have hcx : ((chordX baseModulus M x.val S : Nat) : F) = s * s - mid - x := by
    unfold chordX
    rw [cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ hMlt, ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_zmod_val, hM, hS]
  have hcxlt : chordX baseModulus M x.val S < baseModulus := Nat.mod_lt _ hpos
  refine ⟨eq_val_of_cast (by rw [hX]; exact hcxlt) (by rw [hX, hcx]),
    eq_val_of_cast (by rw [hY]; exact Nat.mod_lt _ hpos) ?_⟩
  rw [hY, cast_sub_mod _ _ (hlt _), ZMod.natCast_mod, Nat.cast_mul, cast_sub_mod _ _ hcxlt,
    hcx, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hS]

/-- The step's equations give twice a finite point plus a finite entry. -/
theorem doubleAddSum_affine (x y u v : F) (hP : (Point.affine x y).onCurve)
    (hT : (Point.affine u v).onCurve) {tangent first total sumX sumY : Nat}
    (hfirst : first < baseModulus) (htangent : (tangent : F) = u * u + (u * u + u * u))
    (h : DoubleAddSum baseModulus x.val y.val u.val v.val tangent first total sumX sumY) :
    sumX = (coordinates (((Point.affine x y).add (.affine u v)).add (.affine x y))).1.val ∧
      sumY = (coordinates (((Point.affine x y).add (.affine u v)).add (.affine x y))).2.val := by
  obtain ⟨hline₁, hline₂, hsum⟩ := h
  have hpos : 0 < baseModulus := by decide
  have hlt : ∀ z : F, z.val < baseModulus := fun z => ZMod.val_lt z
  have hval : ∀ z w : F, z.val = w.val ↔ z = w :=
    fun z w => ⟨fun h => ZMod.val_injective _ h, fun h => congrArg _ h⟩
  have hzero : ∀ z : F, z.val = 0 ↔ z = 0 := fun z => ZMod.val_eq_zero z
  have hy : y ≠ 0 := affine_y_ne_zero hP
  have hv : v ≠ 0 := affine_y_ne_zero hT
  have hyn : y.val ≠ 0 := mt (hzero y).mp hy
  have hvn : v.val ≠ 0 := mt (hzero v).mp hv
  -- The first line's third point, in the field.
  have hmiddle : middleX baseModulus x.val u.val v.val first =
      chordX baseModulus x.val u.val first := ite_eq_left hvn
  have hcx : ((chordX baseModulus x.val u.val first : Nat) : F) =
      (first : F) * first - x - u := by
    unfold chordX
    rw [cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ (hlt _), ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hcxlt : chordX baseModulus x.val u.val first < baseModulus := Nat.mod_lt _ hpos
  have hcxval : chordX baseModulus x.val u.val first = ((first : F) * first - x - u).val :=
    eq_val_of_cast hcxlt hcx
  have hopposite : Opposite x.val y.val u.val v.val ↔ DoubleAdd.inversePair (x, y) (u, v) := by
    unfold Opposite DoubleAdd.inversePair
    exact ⟨fun h => ⟨(hval _ _).mp h.2.1, fun e => h.2.2 (congrArg _ e)⟩,
      fun h => ⟨hvn, congrArg _ h.1, fun e => h.2 ((hval _ _).mp e)⟩⟩
  have hback : Back baseModulus x.val u.val v.val first ↔ (first : F) * first - x - u = x := by
    unfold Back
    rw [hmiddle, hcxval, hval]
    exact and_iff_right hvn
  rw [hmiddle] at hline₂ hsum
  have key := DoubleAdd.correct (.affine x y) u v (first : F) (total : F) hP hT
    (fun _ hno => by
      have h₁ := congrArg (Nat.cast : Nat → F) (hline₁ hvn hyn (mt hopposite.mp hno))
      show (first : F) * (if x = u then y + y else u - x) =
        if x = u then x * x + (x * x + x * x) else v - y
      by_cases hx : x = u
      · subst hx
        rw [ite_eq_left rfl, ite_eq_left rfl, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
          Nat.cast_add, ZMod.natCast_zmod_val, htangent] at h₁
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact h₁
      · rw [ite_eq_right (mt (hval x u).mp hx), ite_eq_right (mt (hval x u).mp hx),
          ZMod.natCast_mod, Nat.cast_mul, cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ (hlt _),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val] at h₁
        rw [ite_eq_right hx, ite_eq_right hx]
        exact h₁)
    (fun _ hno hmid => by
      have h₂ := congrArg (Nat.cast : Nat → F)
        (hline₂ hyn (mt hopposite.mp hno) (mt hback.mp hmid))
      rw [ite_eq_left hvn, ite_eq_left hvn, ZMod.natCast_mod, Nat.cast_mul,
        cast_sub_mod _ _ hcxlt, hcx, ZMod.natCast_mod, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h₂
      exact h₂)
  rw [← key]
  show sumX = (DoubleAdd.output (x, y) (u, v) (first : F) (total : F)).1.val ∧
    sumY = (DoubleAdd.output (x, y) (u, v) (first : F) (total : F)).2.val
  unfold DoubleAdd.output
  rw [ite_eq_right hyn] at hsum
  simp only [ite_eq_right hy]
  by_cases hno : DoubleAdd.inversePair (x, y) (u, v)
  · rw [ite_eq_left (hopposite.mpr hno)] at hsum
    rw [ite_eq_left hno]
    exact ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum⟩
  · rw [ite_eq_right (mt hopposite.mp hno)] at hsum
    rw [ite_eq_right hno]
    by_cases hmid : (first : F) * first - x - u = x
    · rw [ite_eq_left (hback.mpr hmid)] at hsum
      rw [ite_eq_left (show (formula (x, y) (u, v) (first : F)).1 = x from hmid)]
      exact ⟨(congrArg Prod.fst hsum).trans ZMod.val_zero.symm,
        (congrArg Prod.snd hsum).trans ZMod.val_zero.symm⟩
    · rw [ite_eq_right (mt hback.mp hmid)] at hsum
      rw [ite_eq_right (show ¬(formula (x, y) (u, v) (first : F)).1 = x from hmid)]
      have hsecond : ((secondSlope baseModulus v.val first total : Nat) : F) =
          (total : F) - first := by
        unfold secondSlope
        rw [ite_eq_left hvn, cast_sub_mod _ _ hfirst]
      have hpoint := secondPoint_cast x y _ _ hcx hcxlt hsecond (congrArg Prod.fst hsum)
        (congrArg Prod.snd hsum)
      have hformula : formula (x, y) (formula (x, y) (u, v) (first : F))
          ((total : F) - first) =
          (((total : F) - first) * ((total : F) - first) - ((first : F) * first - x - u) - x,
            ((total : F) - first) * (x - (((total : F) - first) * ((total : F) - first) -
              ((first : F) * first - x - u) - x)) - y) :=
        Prod.ext (by show _ - x - ((first : F) * first - x - u) = _; ring) (by
          show _ * (x - (_ - x - ((first : F) * first - x - u))) - y = _; ring)
      rw [hformula]
      exact hpoint

/-- The step's equations give twice a finite point, for an entry at infinity. -/
theorem doubleAddSum_double (x y : F) (hP : (Point.affine x y).onCurve)
    {tangent first total sumX sumY : Nat}
    (h : DoubleAddSum baseModulus x.val y.val 0 0 tangent first total sumX sumY) :
    sumX = (coordinates ((Point.affine x y).add (.affine x y))).1.val ∧
      sumY = (coordinates ((Point.affine x y).add (.affine x y))).2.val := by
  obtain ⟨-, hline₂, hsum⟩ := h
  have hlt : ∀ z : F, z.val < baseModulus := fun z => ZMod.val_lt z
  have hy : y ≠ 0 := affine_y_ne_zero hP
  have hyn : y.val ≠ 0 := mt (ZMod.val_eq_zero y).mp hy
  have hno : ¬Opposite x.val y.val 0 0 := fun h => h.1 rfl
  have hnb : ¬Back baseModulus x.val 0 0 first := fun h => h.1 rfl
  have h₂ := congrArg (Nat.cast : Nat → F) (hline₂ hyn hno hnb)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h₂
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] at h₂
  rw [← DoubleAdd.double_correct x y (total : F) hP h₂]
  rw [ite_eq_right hyn, ite_eq_right hno, ite_eq_right hnb] at hsum
  have hmiddle : middleX baseModulus x.val 0 0 first = x.val := ite_eq_right (by decide)
  rw [hmiddle] at hsum
  have hsecond : ((secondSlope baseModulus 0 first total : Nat) : F) = (total : F) := by
    unfold secondSlope
    rw [ite_eq_right (by decide), Nat.sub_zero, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_self, add_zero]
  exact secondPoint_cast x y x _ (ZMod.natCast_zmod_val x) (hlt x) hsecond
    (congrArg Prod.fst hsum) (congrArg Prod.snd hsum)

/-- **The step's equations give the curve's `(P + T) + P`**, for a point `P` and an entry `T`
with the tangent's numerator at the entry. -/
theorem doubleAddSum_correct (P T : Point) (hP : P.onCurve) (hT : T.onCurve)
    {tangent first total sumX sumY : Nat} (hfirst : first < baseModulus)
    (htangent : (tangent : F) = (coordinates T).1 * (coordinates T).1 +
      ((coordinates T).1 * (coordinates T).1 + (coordinates T).1 * (coordinates T).1))
    (h : DoubleAddSum baseModulus (coordinates P).1.val (coordinates P).2.val
      (coordinates T).1.val (coordinates T).2.val tangent first total sumX sumY) :
    sumX = (coordinates ((P.add T).add P)).1.val ∧
      sumY = (coordinates ((P.add T).add P)).2.val := by
  cases P with
  | identity =>
    have hsum := h.2.2
    rw [ite_eq_left (show (coordinates Point.identity).2.val = 0 from ZMod.val_zero)] at hsum
    have hsame : (Point.identity.add T).add .identity = T := by cases T <;> rfl
    rw [hsame]
    exact ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum⟩
  | affine x y =>
    cases T with
    | identity =>
      have hzero : (coordinates Point.identity).1.val = 0 ∧
          (coordinates Point.identity).2.val = 0 := ⟨ZMod.val_zero, ZMod.val_zero⟩
      rw [hzero.1, hzero.2] at h
      exact doubleAddSum_double x y hP h
    | affine u v => exact doubleAddSum_affine x y u v hP hT hfirst htangent h

/-- **The double-and-add step is sound.** Where its constraints hold on values that hold a point
`P` of the curve, an entry `T` of the curve or at infinity, and three times the square of the
entry's `x`, its result holds `(P + T) + P`. -/
theorem doubleAndAdd_sound (point entry : PointValue) (tangent : FieldValue) :
    Spec (DoubleAddStep.doubleAndAddOnce point entry tangent) (fun r env => ∀ P T : Point,
      P.onCurve →
      T.onCurve → Encodes env point P → Encodes env entry T →
      ((tangent.value env : Nat) : F) = (coordinates T).1 * (coordinates T).1 +
        ((coordinates T).1 * (coordinates T).1 + (coordinates T).1 * (coordinates T).1) →
      Encodes env r ((P.add T).add P)) :=
  (DoubleAddStep.doubleAndAddOnce_spec point entry tangent).mono fun r env h P T hP hT ⟨hx, hy⟩ ⟨hu, hv⟩
      htangent => by
    have hprime : prime = baseModulus := rfl
    have hlt : ∀ z : F, z.val < prime := fun z => by rw [hprime]; exact ZMod.val_lt z
    obtain ⟨first, hfirst, total, -, hsum⟩ := h (by rw [hx]; exact hlt _)
      (by rw [hy]; exact hlt _) (by rw [hu]; exact hlt _) (by rw [hv]; exact hlt _)
    rw [hx, hy, hu, hv, hprime] at hsum
    exact doubleAddSum_correct P T hP hT (hprime ▸ hfirst) htangent hsum

end Gadgets.DoubleAddition
