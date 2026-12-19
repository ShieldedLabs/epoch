import EpochCurve.Pallas.Addition
import Epoch.Proofs.Gadgets.ChordAddition

/-!
# The chord addition adds points of the curve

`chordAdd_sound`: where the chord addition's constraints hold on two points of the Pallas curve,
its result is their sum. The circuit's statement is the addition's equations over numbers modulo
the prime (`chordAdd_spec`, proved without mathlib); here they are read in the field, where the
curve's formulas hold (`Pallas.Chord.correct`).
-/

namespace Gadgets.ChordAddition

open Arithmetization Gadgets.FieldProduct Gadgets.Chord Pallas Pallas.Addition

/-- A number below the prime whose image in the field is `z` is `z`'s number. -/
theorem eq_val_of_cast {n : Nat} {z : F} (hn : n < baseModulus) (h : (n : F) = z) :
    n = z.val := by
  rw [← h, ZMod.val_natCast_of_lt hn]

/-- `(m - n) mod p`, as the circuit computes it, is the field's difference. -/
theorem cast_sub_mod (m n : Nat) (hn : n < baseModulus) :
    (((m + baseModulus - n) % baseModulus : Nat) : F) = (m : F) - n := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

/-- **The addition's equations give the curve's sum.** -/
theorem chordSum_correct (P Q : Point) (hP : P.onCurve) (hQ : Q.onCurve) {s sumX sumY : Nat}
    (h : ChordSum baseModulus (coordinates P).1.val (coordinates P).2.val
      (coordinates Q).1.val (coordinates Q).2.val s sumX sumY) :
    sumX = (coordinates (P.add Q)).1.val ∧ sumY = (coordinates (P.add Q)).2.val := by
  obtain ⟨hparity, hline, hsum⟩ := h
  have hlt : ∀ z : F, z.val < baseModulus := fun z => ZMod.val_lt z
  have hzero : ∀ z : F, z ≠ 0 → z.val ≠ 0 := fun z hz h => hz ((ZMod.val_eq_zero z).mp h)
  have hne : ∀ z w : F, z ≠ w → z.val ≠ w.val := fun z w hz h => hz (ZMod.val_injective _ h)
  have key := Chord.correct P Q hP hQ (s : F)
    (fun ha hb hx => by
      have := hparity (hzero _ ha) (hzero _ hb) (congrArg ZMod.val hx)
      simp only [Nat.testBit_zero, ne_eq, decide_eq_decide] at this ⊢
      omega)
    (fun ha hb hx => by
      have := congrArg (Nat.cast : Nat → F) (hline (hzero _ ha) (hzero _ hb) (hne _ _ hx))
      rw [ZMod.natCast_mod, Nat.cast_mul, cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ (hlt _),
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val] at this
      exact this)
  rw [← key]
  generalize coordinates P = a at hsum ⊢
  generalize coordinates Q = b at hsum ⊢
  have hcx : ((chordX baseModulus a.1.val b.1.val s : Nat) : F) = (s : F) * s - a.1 - b.1 := by
    unfold chordX
    rw [cast_sub_mod _ _ (hlt _), cast_sub_mod _ _ (hlt _), ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hpos : 0 < baseModulus := by decide
  have hcxlt : chordX baseModulus a.1.val b.1.val s < baseModulus := Nat.mod_lt _ hpos
  unfold Chord.output
  by_cases ha : a.2 = 0
  · rw [ite_eq_left ha]
    rw [ite_eq_left (by rw [ha]; exact ZMod.val_zero)] at hsum
    exact ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum⟩
  · rw [ite_eq_right ha]
    rw [ite_eq_right (hzero _ ha)] at hsum
    by_cases hb : b.2 = 0
    · rw [ite_eq_left hb]
      rw [ite_eq_left (by rw [hb]; exact ZMod.val_zero)] at hsum
      exact ⟨congrArg Prod.fst hsum, congrArg Prod.snd hsum⟩
    · rw [ite_eq_right hb]
      rw [ite_eq_right (hzero _ hb)] at hsum
      by_cases hx : a.1 = b.1
      · rw [ite_eq_left hx]
        rw [ite_eq_left (congrArg ZMod.val hx)] at hsum
        have h₁ := congrArg Prod.fst hsum
        have h₂ := congrArg Prod.snd hsum
        simp only at h₁ h₂
        exact ⟨by rw [h₁]; exact ZMod.val_zero.symm, by rw [h₂]; exact ZMod.val_zero.symm⟩
      · rw [ite_eq_right hx]
        rw [ite_eq_right (hne _ _ hx)] at hsum
        have h₁ := congrArg Prod.fst hsum
        have h₂ := congrArg Prod.snd hsum
        simp only at h₁ h₂
        refine ⟨eq_val_of_cast (by rw [h₁]; exact Nat.mod_lt _ hpos) ?_,
          eq_val_of_cast (by rw [h₂]; exact Nat.mod_lt _ hpos) ?_⟩
        · rw [h₁, hcx]; rfl
        · rw [h₂, cast_sub_mod _ _ (hlt _), ZMod.natCast_mod, Nat.cast_mul,
            cast_sub_mod _ _ hcxlt, hcx, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          rfl

/-- The values of a circuit program hold the point `P`: its coordinates, or `(0, 0)` for the
point at infinity. -/
def Encodes (env : Env) (point : PointValue) (P : Point) : Prop :=
  point.x.value env = (coordinates P).1.val ∧ point.y.value env = (coordinates P).2.val

/-- **The chord addition is sound.** Where its constraints hold on values that hold two points
of the curve, its result holds their sum. Two equal points other than the point at infinity
satisfy no witness, so the statement covers them too. -/
theorem chordAdd_sound (left right : PointValue) :
    Spec (chordAdd left right) (fun r env => ∀ P Q : Point, P.onCurve → Q.onCurve →
      Encodes env left P → Encodes env right Q → Encodes env r (P.add Q)) :=
  (chordAdd_spec left right).mono fun r env h P Q hP hQ ⟨hx, hy⟩ ⟨hu, hv⟩ => by
    have hprime : prime = baseModulus := rfl
    have hlt : ∀ z : F, z.val < prime := fun z => by rw [hprime]; exact ZMod.val_lt z
    obtain ⟨s, -, hsum⟩ := h (by rw [hx]; exact hlt _) (by rw [hy]; exact hlt _)
      (by rw [hu]; exact hlt _) (by rw [hv]; exact hlt _)
    rw [hx, hy, hu, hv, hprime] at hsum
    exact chordSum_correct P Q hP hQ hsum

end Gadgets.ChordAddition
