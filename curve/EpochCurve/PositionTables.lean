import EpochCurve.TableStep
import EpochCurve.Pallas.Group

/-!
# A hash step over derived tables

The tables of a hash are derived from its generators by doubling (`positionPoint`), so the table
a step reads the entry's double from holds it by definition. `hashStep_sound`: where a step's
constraints hold on a point of the curve, its result is the point plus the generator the digit
names, doubled as many times as the table's position says. The only fact about table contents it
needs is that the generators are points of the curve and none is the point at infinity.
-/

namespace Gadgets.TableAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Pallas Pallas.Addition

/-- The double of a point of the curve's plane on the curve is not the point at infinity. -/
theorem double_affine_ne_identity (x y : F) (hP : (Point.affine x y).onCurve) :
    (Point.affine x y).add (.affine x y) ≠ .identity := by
  have hy : y ≠ 0 := affine_y_ne_zero hP
  have htwo : y + y ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero (by decide) hy
  intro h
  simp only [Point.add] at h
  split at h
  · next hc =>
    exact htwo (of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2)
  · cases h

/-- The double of a point of the curve that is not the point at infinity is not either. -/
theorem double_ne_identity {P : Point} (hP : P.onCurve) (hfinite : P ≠ .identity) :
    P.add P ≠ .identity := by
  cases P with
  | identity => exact absurd rfl hfinite
  | affine x y => exact double_affine_ne_identity x y hP

/-- Every entry of every table is a point of the curve and not the point at infinity, if the
generators are. -/
theorem positionPoint_finite {S : Nat → Point}
    (hS : ∀ m, (S m).onCurve ∧ S m ≠ .identity) :
    ∀ j m, (positionPoint S j m).onCurve ∧ positionPoint S j m ≠ .identity
  | 0, m => hS m
  | j + 1, m =>
    have ih := positionPoint_finite hS j m
    ⟨Group.add_onCurve _ _ ih.1 ih.1, double_ne_identity ih.1 ih.2⟩

/-- A table entry's low 255 bits and next 255 are its point's coordinates. -/
theorem pointEntry_coordinates (P : Point) :
    pointEntry P / 2 ^ 0 % 2 ^ 255 = (coordinates P).1.val ∧
      pointEntry P / 2 ^ 255 % 2 ^ 255 = (coordinates P).2.val := by
  cases P with
  | identity => exact ⟨by simp [pointEntry, coordinates], by simp [pointEntry, coordinates]⟩
  | affine x y =>
    have hp : baseModulus < 2 ^ 255 := by decide
    have hx : x.val < 2 ^ 255 := Nat.lt_trans x.isLt hp
    have hy : y.val < 2 ^ 255 := Nat.lt_trans y.isLt hp
    refine ⟨?_, ?_⟩
    · show (x.val + 2 ^ 255 * y.val) / 2 ^ 0 % 2 ^ 255 = x.val
      rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    · show (x.val + 2 ^ 255 * y.val) / 2 ^ 255 % 2 ^ 255 = y.val
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 255), Nat.div_eq_of_lt hx, Nat.zero_add,
        Nat.mod_eq_of_lt hy]

/-- **One step of a hash over derived tables is sound.** With the step's two tables those of
positions `j` and `j + 1` of generators that are points of the curve, none the point at infinity:
where the step's constraints hold on values that hold a point of the curve, its result holds
that point plus the generator the digit names, doubled `j` times. -/
theorem hashStep_sound (name nameTwice : String) (entry entryTwice : Nat → Nat)
    (S : Nat → Point) (j : Nat) (hS : ∀ m, (S m).onCurve ∧ S m ≠ .identity)
    (hentry : ∀ m < 1024, entry m = pointEntry (positionPoint S j m))
    (htwice : ∀ m < 1024, entryTwice m = pointEntry (positionPoint S (j + 1) m))
    (point : PointValue) (digit : Value 10) :
    Spec (hashStep name nameTwice entry entryTwice point digit) (fun r env =>
      ∀ P : Point, P.onCurve → Encodes env point P →
        Encodes env r (P.add (positionPoint S j (digitIn env digit)))) :=
  (hashStep_spec name nameTwice entry entryTwice point digit).mono
    fun r env h P hP ⟨hx, hy⟩ => by
      have hprime : prime = baseModulus := rfl
      have hlt : ∀ z : F, z.val < prime := fun z => by rw [hprime]; exact ZMod.val_lt z
      have hd : digitIn env digit < 1024 := number_lt _ 10
      obtain ⟨hT, hfinite⟩ := positionPoint_finite hS j (digitIn env digit)
      obtain ⟨ex, ey⟩ := pointEntry_coordinates (positionPoint S j (digitIn env digit))
      obtain ⟨tx, ty⟩ := pointEntry_coordinates (positionPoint S (j + 1) (digitIn env digit))
      unfold entryX entryY at h
      rw [hentry _ hd, htwice _ hd, ex, ey, tx, ty] at h
      obtain ⟨s, -, hsum⟩ := h (by rw [hx]; exact hlt _) (by rw [hy]; exact hlt _) (hlt _)
        (hlt _)
      rw [hx, hy, hprime] at hsum
      exact stepSum_correct P _ hP hT hfinite hsum

/-- The point a hash's steps reach from `P` over digits, most significant position first: each
digit adds its generator, doubled as many times as there are digits after it. -/
def stepsPoint (S : Nat → Point) (env : Env) : Point → List (Value 10) → Point
  | P, [] => P
  | P, digit :: digits =>
    stepsPoint S env (P.add (positionPoint S digits.length (digitIn env digit))) digits

/-- **A hash's steps over derived tables are sound.** With every table that of its position:
where the steps' constraints hold on values that hold a point of the curve, the result holds
that point plus, for each digit, its generator doubled as many times as there are digits after
it. -/
theorem hashSteps_sound (tables : Nat → String × (Nat → Nat)) (S : Nat → Point)
    (hS : ∀ m, (S m).onCurve ∧ S m ≠ .identity)
    (htables : ∀ j, ∀ m < 1024, (tables j).2 m = pointEntry (positionPoint S j m)) :
    ∀ (digits : List (Value 10)) (point : PointValue),
      Spec (hashSteps tables point digits) (fun r env => ∀ P : Point, P.onCurve →
        Encodes env point P → Encodes env r (stepsPoint S env P digits))
  | [], point => Spec.pure fun _ _ _ h => h
  | digit :: digits, point => by
    unfold hashSteps
    refine Spec.seq (hashStep_sound _ _ _ _ S digits.length hS (htables _) (htables _) point
      digit) fun next => ?_
    exact (hashSteps_sound tables S hS htables digits next).mono fun r env h hstep P hP hpoint =>
      h _ (Group.add_onCurve _ _ hP (positionPoint_finite hS _ _).1) (hstep P hP hpoint)

end Gadgets.TableAddition
