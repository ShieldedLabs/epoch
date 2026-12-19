import Epoch.Gadgets.DoubleAddStep
import Epoch.Proofs.Arithmetization.ChipTemplate
import Epoch.Proofs.Gadgets.DoubleAddition
import Epoch.Proofs.Gadgets.FieldHint

/-!
# Doubling a point and adding a table's entry, as one chip body, proved

`doubleAndAddOnce_spec`: the result of the step, written as one chip body and called as its
template, satisfies the step's equations, `DoubleAddSum`, for some two slopes below the prime.
The proof walks the body, one step for each line: a line of rows by the lemma a leaf chip's
proof uses for it (`BodySpec.rows`), a product by `multiply_spec`, which is the lemma a
composite's proof uses for a product call (`BodySpec.calls`).

What it takes from today's proofs is the step's arithmetic alone: `doubleAddRelation_of_flags`
and `doubleAddSum_of_relation`, which are about numbers.
-/

namespace Gadgets.DoubleAddStep

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord
  Gadgets.ChordAddition Gadgets.DoubleAdd Gadgets.DoubleAddition

/-! ## Field values between the frame and the log -/

/-- Limbs of the frame and a field value of the log that hold the same bits hold the same
number. -/
theorem value_eq_of_bits {x : Limbs} {F : BuildState} {v : Nat → Bits} {y : FieldValue}
    {env : Env}
    (h0 : ∀ i < 64, F.val v x.limb0.expr i = y.low[0].term.eval env i)
    (h1 : ∀ i < 64, F.val v x.limb1.expr i = y.low[1].term.eval env i)
    (h2 : ∀ i < 64, F.val v x.limb2.expr i = y.low[2].term.eval env i)
    (h3 : ∀ i < 63, F.val v x.limb3.expr i = y.top[0].term.eval env i) :
    x.value F v = y.value env := by
  have e0 : F.word v x.limb0 = toWord 64 (y.low[0].term.eval env) := toWord_congr h0
  have e1 : F.word v x.limb1 = toWord 64 (y.low[1].term.eval env) := toWord_congr h1
  have e2 : F.word v x.limb2 = toWord 64 (y.low[2].term.eval env) := toWord_congr h2
  have e3 : F.word v x.limb3 = toWord 63 (y.top[0].term.eval env) := toWord_congr h3
  rw [FieldValue.value, limbsValue_words, x.value_words F v, e0, e1, e2, e3]
  rfl

/-- A materialized field value holds the value's number. -/
theorem materializeField_spec (x : FieldValue) :
    BodySpec (materializeField x)
      (fun limbs F env => limbs.value F.frame (F.vectors env) = x.value env) := by
  unfold materializeField
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materialize_spec _) wf fun limb0 s wf => ?_
  refine BodySpec.step (materialize_spec _) wf fun limb1 s wf => ?_
  refine BodySpec.step (materialize_spec _) wf fun limb2 s wf => ?_
  refine BodySpec.step (materialize_spec _) wf fun limb3 s wf => ?_
  exact BodySpec.done wf fun F env h0 h1 h2 h3 => value_eq_of_bits h0 h1 h2 h3

/-- An exported field value holds the limbs' number. -/
theorem exportField_spec (x : Limbs) :
    BodySpec (exportField x)
      (fun value F env => value.value env = x.value F.frame (F.vectors env)) := by
  unfold exportField
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (exportVector_spec _) wf fun value0 s wf => ?_
  refine BodySpec.step (exportVector_spec _) wf fun value1 s wf => ?_
  refine BodySpec.step (exportVector_spec _) wf fun value2 s wf => ?_
  refine BodySpec.step (exportVector_spec _) wf fun value3 s wf => ?_
  exact BodySpec.done wf fun F env h0 h1 h2 h3 =>
    (value_eq_of_bits (y := ⟨#v[value0, value1, value2], #v[value3]⟩)
      (fun i hi => (h0 i hi).symm) (fun i hi => (h1 i hi).symm) (fun i hi => (h2 i hi).symm)
      (fun i hi => (h3 i hi).symm)).symm

/-- **A product in a body.** `multiply a b` is `a * b` modulo the prime: the product chip's
statement, as the composite's proof reads it today, at the limbs of the frame. -/
theorem multiply_spec (a b : Limbs) :
    BodySpec (multiply a b) (fun r F env => r.value F.frame (F.vectors env) =
      a.value F.frame (F.vectors env) * b.value F.frame (F.vectors env) % prime) := by
  unfold multiply
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (BodySpec.rows (hintLimbs_spec _ _)) wf fun product s wf => ?_
  refine BodySpec.step (exportField_spec a) wf fun left s wf => ?_
  refine BodySpec.step (exportField_spec b) wf fun right s wf => ?_
  refine BodySpec.step (exportField_spec product) wf fun result s wf => ?_
  refine BodySpec.step (BodySpec.calls (assertProduct_spec left right result)) wf
    fun _ s wf => ?_
  exact BodySpec.done wf fun F env _ hleft hright hresult hproduct => by
    rw [← hresult, hproduct, hleft, hright]

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **A square by rows of the frame.** `squareHere a` is `a * a` modulo the prime, and below
it. A chip builder program's specification, proved as a leaf chip's is. -/
theorem squareHere_spec (a : Limbs) :
    ChipSpec (squareHere a) (fun r F v =>
      r.value F v = a.value F v * a.value F v % prime ∧ r.value F v < prime) := by
  unfold squareHere squareResidueHints
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun quotient s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun square s wf => ?_
  refine Logic.step (squareHints_spec a quotient square pairWidths)
    wf trivial fun residues s wf _ hwidths => ?_
  refine ChipSpec.step (checkSquare_spec a quotient square residues hwidths) wf
    fun _ s wf => ?_
  exact ChipSpec.done wf fun F v _ _ _ hsquare =>
    ⟨by rw [hsquare.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hsquare.2], hsquare.2⟩

/-! ## The step -/

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **Doubling and adding, as one chip body.** For a point and an entry with coordinates below
the prime, the result satisfies the step's equations for some two slopes below the prime. -/
theorem stepBody_spec (point entry : PointValue) (tangent : FieldValue) :
    BodySpec (stepBody point entry tangent) (fun r _ env =>
      point.x.value env < prime → point.y.value env < prime → entry.x.value env < prime →
      entry.y.value env < prime →
        ∃ first < prime, ∃ total < prime, DoubleAddSum prime (point.x.value env)
          (point.y.value env) (entry.x.value env) (entry.y.value env) (tangent.value env) first
          total (r.x.value env) (r.y.value env)) := by
  unfold stepBody
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materializeField_spec point.x) wf fun x s wf => ?_
  refine BodySpec.step (materializeField_spec point.y) wf fun y s wf => ?_
  refine BodySpec.step (materializeField_spec entry.x) wf fun u s wf => ?_
  refine BodySpec.step (materializeField_spec entry.y) wf fun w s wf => ?_
  refine BodySpec.step (materializeField_spec tangent) wf fun tangentLimbs s wf => ?_
  refine BodySpec.step (.rows (constant_spec 1 1)) wf fun one s wf => ?_
  refine BodySpec.step (.rows (isNonzero_spec y)) wf fun finite s wf => ?_
  refine BodySpec.step (.rows (isNonzero_spec w)) wf fun entryFinite s wf => ?_
  refine BodySpec.step (.rows (xorLimbs_spec x u)) wf fun xu s wf => ?_
  refine BodySpec.step (.rows (isNonzero_spec xu)) wf fun apartX s wf => ?_
  refine BodySpec.step (.rows (xor_spec apartX one)) wf fun sameX s wf => ?_
  refine BodySpec.step (.rows (xorLimbs_spec y w)) wf fun yw s wf => ?_
  refine BodySpec.step (.rows (isNonzero_spec yw)) wf fun differY s wf => ?_
  refine BodySpec.step (.rows (and_spec sameX differY)) wf fun sameDiffer s wf => ?_
  refine BodySpec.step (.rows (and_spec entryFinite sameDiffer)) wf fun opposite s wf => ?_
  refine BodySpec.step (.rows (xor_spec opposite one)) wf fun notOpposite s wf => ?_
  refine BodySpec.step (.rows (and_spec finite notOpposite)) wf fun active s wf => ?_
  refine BodySpec.step (.rows (subtract_spec w y)) wf fun rise s wf => ?_
  refine BodySpec.step (.rows (addField_spec y y)) wf fun twiceY s wf => ?_
  refine BodySpec.step (.rows (select_spec sameX tangentLimbs rise)) wf fun numerator s wf => ?_
  refine BodySpec.step (.rows (subtract_spec u x)) wf fun ux s wf => ?_
  refine BodySpec.step (.rows (choose_spec sameX twiceY ux)) wf fun run s wf => ?_
  refine BodySpec.step (.rows (hintLimbs_spec _ _)) wf fun first s wf => ?_
  refine BodySpec.step (.rows (canonical_spec first)) wf fun _ s wf => ?_
  refine BodySpec.step (multiply_spec first run) wf fun m₁ s wf => ?_
  refine BodySpec.step (.rows (and_spec entryFinite active)) wf fun firstActive s wf => ?_
  refine BodySpec.step (.rows (assertLimbsEqualWhere_spec firstActive m₁ numerator)) wf
    fun _ s wf => ?_
  refine BodySpec.step (.rows (select_spec entryFinite first x)) wf fun base s wf => ?_
  refine BodySpec.step (.rows (squareHere_spec base)) wf fun square₁ s wf => ?_
  refine BodySpec.step (.rows (subtract_spec square₁ x)) wf fun t₁ s wf => ?_
  refine BodySpec.step (.rows (subtract_spec t₁ u)) wf fun t₂ s wf => ?_
  refine BodySpec.step (.rows (select_spec entryFinite t₂ x)) wf fun middle s wf => ?_
  refine BodySpec.step (.rows (xorLimbs_spec middle x)) wf fun mx s wf => ?_
  refine BodySpec.step (.rows (isNonzero_spec mx)) wf fun apartM s wf => ?_
  refine BodySpec.step (.rows (xor_spec apartM one)) wf fun sameM s wf => ?_
  refine BodySpec.step (.rows (and_spec entryFinite sameM)) wf fun back s wf => ?_
  refine BodySpec.step (.rows (xor_spec back one)) wf fun notBack s wf => ?_
  refine BodySpec.step (.rows (and_spec active notBack)) wf fun secondActive s wf => ?_
  refine BodySpec.step (.rows (subtract_spec x middle)) wf fun gap s wf => ?_
  refine BodySpec.step (.rows (addField_spec square₁ square₁)) wf fun dbl s wf => ?_
  refine BodySpec.step (.rows (addField_spec square₁ dbl)) wf fun triple s wf => ?_
  refine BodySpec.step (.rows (select_spec entryFinite twiceY triple)) wf
    fun numeratorTotal s wf => ?_
  refine BodySpec.step (.rows (choose_spec entryFinite gap twiceY)) wf fun runTotal s wf => ?_
  refine BodySpec.step (.rows (hintLimbs_spec _ _)) wf fun total s wf => ?_
  refine BodySpec.step (.rows (canonical_spec total)) wf fun _ s wf => ?_
  refine BodySpec.step (multiply_spec total runTotal) wf fun m₂ s wf => ?_
  refine BodySpec.step (.rows (assertLimbsEqualWhere_spec secondActive m₂ numeratorTotal)) wf
    fun _ s wf => ?_
  refine BodySpec.step (.rows (keepWhere_spec entryFinite first)) wf fun kept s wf => ?_
  refine BodySpec.step (.rows (subtract_spec total kept)) wf fun second s wf => ?_
  refine BodySpec.step (.rows (squareHere_spec second)) wf fun square₂ s wf => ?_
  refine BodySpec.step (.rows (subtract_spec square₂ middle)) wf fun s₁ s wf => ?_
  refine BodySpec.step (.rows (subtract_spec s₁ x)) wf fun sumXc s wf => ?_
  refine BodySpec.step (.rows (subtract_spec x sumXc)) wf fun step s wf => ?_
  refine BodySpec.step (multiply_spec second step) wf fun m₃ s wf => ?_
  refine BodySpec.step (.rows (subtract_spec m₃ y)) wf fun sumYc s wf => ?_
  refine BodySpec.step (.rows (xor_spec back one)) wf fun forward s wf => ?_
  refine BodySpec.step (.rows (keepWhere_spec forward sumXc)) wf fun kx s wf => ?_
  refine BodySpec.step (.rows (select_spec opposite x kx)) wf fun cx s wf => ?_
  refine BodySpec.step (.rows (keepWhere_spec forward sumYc)) wf fun ky s wf => ?_
  refine BodySpec.step (.rows (select_spec opposite y ky)) wf fun cy s wf => ?_
  refine BodySpec.step (.rows (choose_spec finite cx u)) wf fun resultX s wf => ?_
  refine BodySpec.step (.rows (choose_spec finite cy w)) wf fun resultY s wf => ?_
  refine BodySpec.step (exportField_spec resultX) wf fun sumX s wf => ?_
  refine BodySpec.step (exportField_spec resultY) wf fun sumY s wf => ?_
  refine BodySpec.done wf fun F env hx hy hu hw htt hone hfinite hentry hxu hapartX hsameX hyw
    hdifferY hsameDiffer hopposite hnotOpposite hactive hrise htwice hnumerator hux hrun _
    hcanon₁ hm₁ hfirstActive hequal₁ hbase hsquare₁ ht₁ ht₂ hmiddle hmx hapartM hsameM hback
    hnotBack hsecondActive hgap hdbl htriple hnumeratorTotal hrunTotal _ hcanon₂ hm₂ hequal₂
    hkept hsecond hsquare₂ hs₁ hsumXc hstep hm₃ hsumYc hforward hkx hcx hky hcy hrx hry ox oy
    hX hY hU hW => ?_
  dsimp only at hx hy hu hw htt hone hsameX hsameDiffer hopposite hnotOpposite hactive hrise
  dsimp only at htwice hnumerator hux hrun hcanon₁ hm₁ hfirstActive hequal₁ hbase hsquare₁ ht₁
  dsimp only at ht₂ hmiddle hsameM hback hnotBack hsecondActive hgap hdbl htriple
  dsimp only at hnumeratorTotal hrunTotal hcanon₂ hm₂ hequal₂ hkept hsecond hsquare₂ hs₁ hsumXc
  dsimp only at hstep hm₃ hsumYc hforward hkx hcx hky hcy hrx hry ox oy
  rw [← hx] at hX
  rw [← hy] at hY
  rw [← hu] at hU
  rw [← hw] at hW
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hcanon₁
  have hone0 : F.frame.val (F.vectors env) one.expr 0 = true := by rw [hone]; decide
  have hlt : ∀ {a b : Nat}, a = b % prime → a < prime := fun h => h ▸ Nat.mod_lt _ hpos
  have ht₁' := ht₁ hsquare₁.2 hX
  have ht₂' := ht₂ (hlt ht₁') hU
  have hmiddleLt : middle.value F.frame (F.vectors env) < prime := by
    rw [hmiddle]; split
    · exact hlt ht₂'
    · exact hX
  have hdbl' := hdbl hsquare₁.2 hsquare₁.2
  have hkeptLt : kept.value F.frame (F.vectors env) < prime := by
    rw [hkept]; split
    · exact hcanon₁
    · exact hpos
  have hs₁' := hs₁ hsquare₂.2 hmiddleLt
  have hsumXc' := hsumXc (hlt hs₁') hX
  have hrelation := doubleAddRelation_of_flags (eq_decide_of_iff hfinite)
    (eq_decide_of_iff hentry)
    (flag_not (congrFun hsameX 0) hone0 (hapartX.trans (not_congr hxu)))
    (eq_decide_of_iff (hdifferY.trans (not_congr hyw)))
    ((hopposite 0 (by decide)).trans (by rw [hsameDiffer 0 (by decide)]))
    ((hactive 0 (by decide)).trans (by rw [congrFun hnotOpposite 0, hone0, Bool.xor_true]))
    (hrise hW hY) (htwice hY hY) hnumerator (hux hU hX) hrun hcanon₁
    (fun h => hequal₁ (by rw [hfirstActive 0 (by decide)]; exact h)) hbase hsquare₁.1 ht₁'
    ht₂' hmiddle
    ((hback 0 (by decide)).trans (by
      rw [flag_not (congrFun hsameM 0) hone0 (hapartM.trans (not_congr hmx))]))
    ((hsecondActive 0 (by decide)).trans (by rw [congrFun hnotBack 0, hone0, Bool.xor_true]))
    (hgap hX hmiddleLt) hdbl' (htriple hsquare₁.2 (hlt hdbl')) hnumeratorTotal hrunTotal
    hcanon₂ hequal₂ hkept (hsecond hcanon₂ hkeptLt) hsquare₂.1 hs₁' hsumXc'
    (hstep hX (hlt hsumXc')) (hsumYc (hlt hm₃) hY)
    (hkx.trans (by rw [congrFun hforward 0, hone0, Bool.xor_true]))
    (hky.trans (by rw [congrFun hforward 0, hone0, Bool.xor_true])) hcx hcy hrx hry
  obtain ⟨hfirst, htotal, hsum⟩ := doubleAddSum_of_relation hrelation hm₁ hm₂ hm₃
  rw [hx, hy, hu, hw, htt, ← ox, ← oy] at hsum
  exact ⟨_, hfirst, _, htotal, hsum⟩

/-! ## The step as a template -/

/-- Field values whose limbs hold the same bits hold the same number. -/
theorem FieldValue.value_congr {x y : FieldValue} {env env' : Env}
    (h0 : ∀ i < 64, x.low[0].term.eval env i = y.low[0].term.eval env' i)
    (h1 : ∀ i < 64, x.low[1].term.eval env i = y.low[1].term.eval env' i)
    (h2 : ∀ i < 64, x.low[2].term.eval env i = y.low[2].term.eval env' i)
    (h3 : ∀ i < 63, x.top[0].term.eval env i = y.top[0].term.eval env' i) :
    x.value env = y.value env' := by
  have e0 : toWord 64 (x.low[0].term.eval env) = toWord 64 (y.low[0].term.eval env') :=
    toWord_congr h0
  have e1 : toWord 64 (x.low[1].term.eval env) = toWord 64 (y.low[1].term.eval env') :=
    toWord_congr h1
  have e2 : toWord 64 (x.low[2].term.eval env) = toWord 64 (y.low[2].term.eval env') :=
    toWord_congr h2
  have e3 : toWord 63 (x.top[0].term.eval env) = toWord 63 (y.top[0].term.eval env') :=
    toWord_congr h3
  rw [FieldValue.value, FieldValue.value, limbsValue_words, limbsValue_words]
  show (toWord 64 (x.low[0].term.eval env)).toNat +
      2 ^ 64 * (toWord 64 (x.low[1].term.eval env)).toNat +
      2 ^ 128 * (toWord 64 (x.low[2].term.eval env)).toNat +
      2 ^ 192 * (toWord 63 (x.top[0].term.eval env)).toNat = _
  rw [e0, e1, e2, e3]
  rfl

instance : LawfulArgument FieldValue Nat where
  meaning env x := x.value env
  meaning_relocate σ env x :=
    FieldValue.value_congr (x := ⟨x.low.map σ.value, x.top.map σ.value⟩)
      (fun i _ => by simp only [Vector.getElem_map]; exact σ.eval_term env _ i)
      (fun i _ => by simp only [Vector.getElem_map]; exact σ.eval_term env _ i)
      (fun i _ => by simp only [Vector.getElem_map]; exact σ.eval_term env _ i)
      (fun i _ => by simp only [Vector.getElem_map]; exact σ.eval_term env _ i)
  terms_length _ := rfl
  meaning_placeholder σ env n a h := by
    have hat : ∀ j (hj : j < 4), σ.arguments[n + j]? =
        some ([a.low[0].term, a.low[1].term, a.low[2].term, a.top[0].term][j]) := by
      intro j hj
      have := congrArg (·[j]?) h
      simpa [TemplateArgument.count, TemplateArgument.terms, hj] using this
    have hlimb : ∀ (w j : Nat) (hj : j < 4) (i : Nat), i < w →
        (Value.whole w (.privateInput (n + j))).term.eval (σ.pull env) i =
          ([a.low[0].term, a.low[1].term, a.low[2].term, a.top[0].term][j]).eval env i := by
      intro w j hj i hi
      rw [Value.eval_whole _ w _ hi]
      exact congrFun (σ.pull_inr env (by simp only [Relocation.var, hat j hj])) i
    exact FieldValue.value_congr (x := TemplateArgument.placeholder n) (y := a)
      (fun i hi => hlimb 64 0 (by omega) i hi) (fun i hi => hlimb 64 1 (by omega) i hi)
      (fun i hi => hlimb 64 2 (by omega) i hi) (fun i hi => hlimb 63 3 (by omega) i hi)

instance : LawfulArgument PointValue (Nat × Nat) where
  meaning env p := (p.x.value env, p.y.value env)
  meaning_relocate σ env p := by
    show ((Relocatable.relocate σ p.x).value env, (Relocatable.relocate σ p.y).value env) = _
    rw [show (Relocatable.relocate σ p.x).value env = p.x.value (σ.pull env) from
        Meaning.meaning_relocate σ env p.x,
      show (Relocatable.relocate σ p.y).value env = p.y.value (σ.pull env) from
        Meaning.meaning_relocate σ env p.y]
  terms_length p := LawfulArgument.terms_length (δ := Nat × Nat) (p.x, p.y)
  meaning_placeholder σ env n p h :=
    LawfulArgument.meaning_placeholder (δ := Nat × Nat) σ env n (p.x, p.y) h

/-- What the step says of what its arguments and its result mean. -/
def StepRelation (a : (Nat × Nat) × (Nat × Nat) × Nat) (r : Nat × Nat) : Prop :=
  a.1.1 < prime → a.1.2 < prime → a.2.1.1 < prime → a.2.1.2 < prime →
    ∃ first < prime, ∃ total < prime,
      DoubleAddSum prime a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2 first total r.1 r.2

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **Doubling and adding, as a call of the step's template.** From the body's specification:
the body ran once. -/
theorem doubleAndAddOnce_spec (point entry : PointValue) (tangent : FieldValue) :
    Spec (doubleAndAddOnce point entry tangent) (fun r env =>
      point.x.value env < prime → point.y.value env < prime → entry.x.value env < prime →
      entry.y.value env < prime →
        ∃ first < prime, ∃ total < prime, DoubleAddSum prime (point.x.value env)
          (point.y.value env) (entry.x.value env) (entry.y.value env) (tangent.value env) first
          total (r.x.value env) (r.y.value env)) := by
  have hbody : ∀ a : PointValue × PointValue × FieldValue,
      BodySpec (stepBody a.1 a.2.1 a.2.2) fun r _ env =>
        StepRelation (Meaning.meaning env a) (Meaning.meaning env r) :=
    fun a => stepBody_spec a.1 a.2.1 a.2.2
  unfold doubleAndAddOnce
  rw [stepTemplate_eq]
  exact ChipTemplate.call_spec (name := "pallas double and add step") hbody
    (point, entry, tangent)

end Gadgets.DoubleAddStep
