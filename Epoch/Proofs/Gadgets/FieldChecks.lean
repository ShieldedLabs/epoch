import Epoch.Gadgets.FieldChecks
import Epoch.Proofs.Gadgets.DoubleAddStep

/-!
# Small checks on field values and points, proved

Each check's body is specified as a chip body, and its call's specification follows from the
body's (`ChipTemplate.call_spec`).
-/

namespace Gadgets.FieldChecks

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.ChordAddition
open Gadgets.DoubleAddStep (materializeField exportField multiply materializeField_spec
  exportField_spec multiply_spec)

theorem five_lt_prime : 5 < prime := by decide

-- The prime stays a name.
attribute [local irreducible] prime

/-! ## Below the prime -/

theorem canonicalBody_spec (x : FieldValue) :
    BodySpec (canonicalBody x) (fun _ _ env => x.value env < prime) := by
  unfold canonicalBody
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materializeField_spec x) wf fun limbs s wf => ?_
  exact BodySpec.last (.rows (canonical_spec (p := prime) limbs)) wf
    fun _ F env hx hcanonical => hx ▸ hcanonical

/-- **A value asserted canonical** is below the prime. -/
theorem assertCanonical_spec (x : FieldValue) :
    Spec (assertCanonical x) (fun _ env => x.value env < prime) := by
  have hbody : ∀ a : FieldValue, BodySpec (canonicalBody a) fun r _ env =>
      (fun (n : Nat) (_ : Unit) => n < prime) (Meaning.meaning env a) (Meaning.meaning env r) :=
    canonicalBody_spec
  unfold assertCanonical
  rw [canonicalTemplate_eq]
  exact ChipTemplate.call_spec (name := "pallas canonical value") (body := canonicalBody)
    (G := fun (n : Nat) (_ : Unit) => n < prime) hbody x

/-! ## Not zero -/

theorem nonzeroBody_spec (x : FieldValue) :
    BodySpec (nonzeroBody x) (fun _ _ env => x.value env ≠ 0) := by
  unfold nonzeroBody
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materializeField_spec x) wf fun limbs s wf => ?_
  refine BodySpec.step (.rows (isNonzero_spec limbs)) wf fun flag s wf => ?_
  refine BodySpec.step (.rows (constant_spec 1 1)) wf fun one s wf => ?_
  refine BodySpec.last (.rows (assertEqualWhere_spec one flag one)) wf
    fun _ F env hx hflag hone hequal => ?_
  dsimp only at hx hflag hone hequal
  have hone0 : F.frame.val (F.vectors env) one.expr 0 = true := by rw [hone]; decide
  rw [← hx]
  exact hflag.mp ((hequal hone0 0 (by decide)).trans hone0)

/-- **A value asserted nonzero** is not zero. -/
theorem assertNonzero_spec (x : FieldValue) :
    Spec (assertNonzero x) (fun _ env => x.value env ≠ 0) := by
  have hbody : ∀ a : FieldValue, BodySpec (nonzeroBody a) fun r _ env =>
      (fun (n : Nat) (_ : Unit) => n ≠ 0) (Meaning.meaning env a) (Meaning.meaning env r) :=
    nonzeroBody_spec
  unfold assertNonzero
  rw [nonzeroTemplate_eq]
  exact ChipTemplate.call_spec (name := "pallas nonzero value") (body := nonzeroBody)
    (G := fun (n : Nat) (_ : Unit) => n ≠ 0) hbody x

/-! ## A choice -/

theorem selectBody_spec (arguments : Value 1 × FieldValue × FieldValue) :
    BodySpec (selectBody arguments) (fun r _ env => r.value env =
      if (wordOf env arguments.1).getLsbD 0 then arguments.2.1.value env
      else arguments.2.2.value env) := by
  unfold selectBody
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materialize_spec arguments.1) wf fun choice s wf => ?_
  refine BodySpec.step (materializeField_spec arguments.2.1) wf fun whenSet s wf => ?_
  refine BodySpec.step (materializeField_spec arguments.2.2) wf fun whenClear s wf => ?_
  refine BodySpec.step (.rows (select_spec choice whenSet whenClear)) wf fun chosen s wf => ?_
  refine BodySpec.last (exportField_spec chosen) wf
    fun r F env hchoice hset hclear hchosen hresult => ?_
  dsimp only at hchoice hset hclear hchosen hresult
  rw [hresult, hchosen, hset, hclear, hchoice 0 (by decide)]
  simp [wordOf]

/-- **A choice between two values** is the first where the bit is 1, and the second where it
is 0. -/
theorem selectField_spec (choice : Value 1) (whenSet whenClear : FieldValue) :
    Spec (selectField choice whenSet whenClear) (fun r env => r.value env =
      if (wordOf env choice).getLsbD 0 then whenSet.value env else whenClear.value env) := by
  have hbody : ∀ a : Value 1 × FieldValue × FieldValue, BodySpec (selectBody a) fun r _ env =>
      (fun (a : BitVec 1 × Nat × Nat) (r : Nat) => r = if a.1.getLsbD 0 then a.2.1 else a.2.2)
        (Meaning.meaning env a) (Meaning.meaning env r) :=
    selectBody_spec
  unfold selectField
  rw [selectTemplate_eq]
  exact ChipTemplate.call_spec (name := "pallas value choice") (body := selectBody)
    (G := fun (a : BitVec 1 × Nat × Nat) (r : Nat) =>
      r = if a.1.getLsbD 0 then a.2.1 else a.2.2) hbody (choice, whenSet, whenClear)

/-! ## A sum -/

theorem sumBody_spec (arguments : FieldValue × FieldValue) :
    BodySpec (sumBody arguments) (fun r _ env =>
      arguments.1.value env < prime → arguments.2.value env < prime →
        r.value env = (arguments.1.value env + arguments.2.value env) % prime) := by
  unfold sumBody
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materializeField_spec arguments.1) wf fun x s wf => ?_
  refine BodySpec.step (materializeField_spec arguments.2) wf fun y s wf => ?_
  refine BodySpec.step (.rows (addField_spec (p := prime) x y)) wf fun sum s wf => ?_
  refine BodySpec.last (exportField_spec sum) wf fun r F env hx hy hsum hresult hX hY => ?_
  dsimp only at hx hy hsum hresult
  rw [hresult, hsum (hx ▸ hX) (hy ▸ hY), hx, hy]

/-- **The sum of two values** below the prime is their sum modulo the prime. -/
theorem addFields_spec (x y : FieldValue) :
    Spec (addFields x y) (fun r env => x.value env < prime → y.value env < prime →
      r.value env = (x.value env + y.value env) % prime) := by
  have hbody : ∀ a : FieldValue × FieldValue, BodySpec (sumBody a) fun r _ env =>
      (fun (a : Nat × Nat) (r : Nat) => a.1 < prime → a.2 < prime → r = (a.1 + a.2) % prime)
        (Meaning.meaning env a) (Meaning.meaning env r) :=
    sumBody_spec
  unfold addFields
  rw [sumTemplate_eq]
  exact ChipTemplate.call_spec (name := "pallas field sum") (body := sumBody)
    (G := fun (a : Nat × Nat) (r : Nat) => a.1 < prime → a.2 < prime → r = (a.1 + a.2) % prime)
    hbody (x, y)

/-! ## A point, or the point at infinity -/

/-- What the check says of a point's coordinates: they are below the prime; where `y` is not
zero they satisfy the curve's equation; and where it is, `x` is zero. -/
def PointChecked (x y : Nat) : Prop :=
  x < prime ∧ y < prime ∧ (y ≠ 0 → (x * x % prime * x % prime + 5) % prime = y * y % prime) ∧
    (y = 0 → x = 0)

theorem pointBody_spec (point : PointValue) :
    BodySpec (pointBody point) (fun _ _ env =>
      PointChecked (point.x.value env) (point.y.value env)) := by
  unfold pointBody
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materializeField_spec point.x) wf fun x s wf => ?_
  refine BodySpec.step (materializeField_spec point.y) wf fun y s wf => ?_
  refine BodySpec.step (.rows (canonical_spec (p := prime) x)) wf fun _ s wf => ?_
  refine BodySpec.step (.rows (canonical_spec (p := prime) y)) wf fun _ s wf => ?_
  refine BodySpec.step (multiply_spec x x) wf fun square s wf => ?_
  refine BodySpec.step (multiply_spec square x) wf fun cube s wf => ?_
  refine BodySpec.step (multiply_spec y y) wf fun ySquare s wf => ?_
  refine BodySpec.step (.rows (constantLimbs_spec 5 (by decide))) wf fun five s wf => ?_
  refine BodySpec.step (.rows (addField_spec (p := prime) cube five)) wf fun right s wf => ?_
  refine BodySpec.step (.rows (isNonzero_spec y)) wf fun finite s wf => ?_
  refine BodySpec.step (.rows (assertLimbsEqualWhere_spec finite right ySquare)) wf
    fun _ s wf => ?_
  refine BodySpec.step (.rows (constant_spec 1 1)) wf fun one s wf => ?_
  refine BodySpec.step (.rows (xor_spec finite one)) wf fun infinite s wf => ?_
  refine BodySpec.step (.rows (constantLimbs_spec 0 (by decide))) wf fun zero s wf => ?_
  refine BodySpec.last (.rows (assertLimbsEqualWhere_spec infinite x zero)) wf
    fun _ F env hx hy hX hY hsquare hcube hySquare hfive hright hfinite hcurve hone hinfinite
      hzero hatInfinity => ?_
  dsimp only at hx hy hX hY hsquare hcube hySquare hfive hright hfinite hcurve hone hinfinite
  dsimp only at hzero hatInfinity
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hX
  have hone0 : F.frame.val (F.vectors env) one.expr 0 = true := by rw [hone]; decide
  rw [hx] at hX hsquare hcube hatInfinity
  rw [hy] at hY hySquare hfinite
  refine ⟨hX, hY, fun hnonzero => ?_, fun hzeroY => ?_⟩
  · have := hcurve (hfinite.mpr hnonzero)
    rw [hright (by rw [hcube]; exact Nat.mod_lt _ hpos) (by rw [hfive]; exact five_lt_prime),
      hcube, hsquare, hfive, hySquare] at this
    exact this
  · have hclear : F.frame.val (F.vectors env) finite.expr 0 = false := by
      cases h : F.frame.val (F.vectors env) finite.expr 0
      · rfl
      · exact absurd hzeroY (hfinite.mp h)
    have hset : F.frame.val (F.vectors env) infinite.expr 0 = true := by
      rw [congrFun hinfinite 0, hclear, hone0]; rfl
    rw [hatInfinity hset, hzero]

/-- **A checked point** has coordinates below the prime, on the curve where its `y` is not
zero, and both zero where it is. -/
theorem checkPointOrInfinity_spec (point : PointValue) :
    Spec (checkPointOrInfinity point) (fun _ env =>
      PointChecked (point.x.value env) (point.y.value env)) := by
  have hbody : ∀ a : PointValue, BodySpec (pointBody a) fun r _ env =>
      (fun (a : Nat × Nat) (_ : Unit) => PointChecked a.1 a.2)
        (Meaning.meaning env a) (Meaning.meaning env r) :=
    pointBody_spec
  unfold checkPointOrInfinity
  rw [pointTemplate_eq]
  exact ChipTemplate.call_spec (name := "pallas point or infinity") (body := pointBody)
    (G := fun (a : Nat × Nat) (_ : Unit) => PointChecked a.1 a.2) hbody point

end Gadgets.FieldChecks
