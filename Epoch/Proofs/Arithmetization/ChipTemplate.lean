import Epoch.Arithmetization.ChipTemplate
import Epoch.Proofs.Arithmetization.ChipBody

/-!
# Chip templates, specified (study prototype)

* `Relocation.eval_term`: a relocated term holds, in the program's environment, what the
  template's term holds in the environment pulled back to the template (`Relocation.pull`).
* `Relocation.holdsAll`: where a relocated log holds, the template's log holds in the pulled
  back environment.
* `ChipTemplate.call_spec`, the general lemma: what a body's specification says of its
  arguments' and result's meanings, for every argument, a call of its template satisfies as a
  `Spec`. The body is specified once; no chip is evaluated.
-/

namespace Arithmetization

namespace Relocation

variable (σ : Relocation) (env : Env)

theorem pull_inl {v v' : Var} (h : σ.var v = .inl v') : σ.pull env v = env v' := by
  unfold pull; rw [h]

theorem pull_inr {v : Var} {argument : Term} (h : σ.var v = .inr argument) :
    σ.pull env v = argument.eval env := by
  unfold pull; rw [h]

/-- Placements moved `rows` rows on hold, at a row, what they held `rows` rows before. -/
theorem termsAt_moved {S : Type} (val : S → Bits) (ps : List (Placement S)) (rows row : Nat) :
    termsAt val (ps.map fun q => { q with destinationLow := q.destinationLow + rows }) row =
      (decide (rows ≤ row) && termsAt val ps (row - rows)) := by
  induction ps with
  | nil => simp [termsAt]
  | cons q qs ih =>
    rw [List.map_cons, termsAt_cons, termsAt_cons, ih]
    by_cases h : rows ≤ row
    · have h₁ : (q.destinationLow + rows ≤ row ∧ row < q.destinationLow + rows + q.length) ↔
          (q.destinationLow ≤ row - rows ∧ row - rows < q.destinationLow + q.length) := by omega
      simp only [Placement.bitAt, h, decide_true, Bool.true_and, h₁]
      rw [show row - (q.destinationLow + rows) = row - rows - q.destinationLow by omega]
    · have h₁ : ¬ (q.destinationLow + rows ≤ row ∧
          row < q.destinationLow + rows + q.length) := by omega
      simp [Placement.bitAt, h, h₁]

/-- A relocated placement holds what the placement holds in the pulled back environment. -/
theorem placement_at (p : Placement Var) (row : Nat) :
    (termsAt env (σ.placement p).1 row ^^ (σ.placement p).2.testBit row) =
      p.bitAt (σ.pull env) row := by
  unfold placement
  cases h : σ.var p.source with
  | inl v =>
    simp [termsAt, xorList, Placement.bitAt, pull_inl σ env h]
  | inr argument =>
    simp only [termsAt_moved, termsAt_slice, Placement.bitAt, pull_inr σ env h, Linear.eval,
      Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h₁ : p.destinationLow ≤ row
    · by_cases h₂ : row - p.destinationLow < p.length
      · have h₃ : p.destinationLow ≤ row ∧ row < p.destinationLow + p.length := by omega
        simp [h₁, h₂, h₃, Nat.add_comm]
      · have h₃ : ¬ row < p.destinationLow + p.length := by omega
        simp [h₁, h₂, h₃]
    · simp [h₁]

theorem placements_at (ps : List (Placement Var)) (constant row : Nat) :
    (termsAt env (σ.placements ps constant).1 row ^^
        (σ.placements ps constant).2.testBit row) =
      (termsAt (σ.pull env) ps row ^^ constant.testBit row) := by
  induction ps with
  | nil => simp [placements, termsAt]
  | cons p ps ih =>
    simp only [placements, termsAt_append, termsAt_cons, Nat.testBit_xor]
    rw [Bool.xor_assoc (p.bitAt (σ.pull env) row), ← ih, ← placement_at σ env p row]
    cases termsAt env (σ.placement p).1 row <;> cases (σ.placement p).2.testBit row <;>
      cases termsAt env (σ.placements ps constant).1 row <;>
      cases (σ.placements ps constant).2.testBit row <;> rfl

/-- **A relocated term** holds what the template's term holds in the pulled back
environment. -/
theorem eval_term (t : Term) (row : Nat) :
    (σ.term t).eval env row = t.eval (σ.pull env) row :=
  placements_at σ env t.terms t.constant row

/-- Relocated values passed to a relocated call are the template's values, pulled back. -/
theorem inputsAre (k : Nat) : ∀ {segments : List Segment} (inputs : Values segments),
    InputsAre env (σ.call k) segments (σ.values inputs) →
      InputsAre (σ.pull env) k segments inputs
  | [], (), _ => trivial
  | g :: _, (xs, rest), h => by
    refine ⟨fun i row hrow => ?_, inputsAre k rest h.2⟩
    have hi : env (.call (σ.call k) g.ids[i]) row = (xs.map σ.value)[i].term.eval env row :=
      h.1 i row hrow
    simp only [Fin.getElem_fin, Vector.getElem_map] at hi ⊢
    rw [← eval_term]
    exact hi

mutual
/-- **A relocated entry** that holds makes the template's entry hold in the pulled back
environment. -/
theorem holds : ∀ e : Entry, (σ.entry e).Holds env → e.Holds (σ.pull env)
  | .privateInput .. => fun _ => by simp only [Entry.Holds]
  | .call T k inputs => fun h => by
    simp only [entry, Entry.Holds] at h ⊢
    exact ⟨h.1, inputsAre σ env k inputs h.2⟩
  | .assertZero value => fun h => by
    simp only [entry, Entry.Holds] at h ⊢
    intro row hrow
    rw [← eval_term]
    exact h row hrow
  | .composite _ entries => fun h => by
    simp only [entry, Entry.Holds] at h ⊢
    exact holdsAll entries h

/-- `Relocation.holds`, over a list. -/
theorem holdsAll : ∀ es : List Entry, Entry.HoldsAll env (σ.entries es) →
    Entry.HoldsAll (σ.pull env) es
  | [] => fun _ => by simp
  | e :: es => fun h => by
    simp only [entries, Entry.HoldsAll] at h ⊢
    exact ⟨holds e h.1, holdsAll es h.2⟩
end

end Relocation

/-! ## What arguments and results mean -/

/-- What a result means in an environment, and that relocating it keeps its meaning. -/
class Meaning (α : Type) (δ : outParam Type) [Relocatable α] where
  meaning : Env → α → δ
  meaning_relocate : ∀ (σ : Relocation) (env : Env) (a : α),
    meaning env (Relocatable.relocate σ a) = meaning (σ.pull env) a

/-- Arguments whose placeholders mean, pulled back, what the arguments passed for them mean. -/
class LawfulArgument (α : Type) (δ : outParam Type) [TemplateArgument α] extends Meaning α δ where
  terms_length : ∀ a : α, (TemplateArgument.terms a).length = TemplateArgument.count α
  meaning_placeholder : ∀ (σ : Relocation) (env : Env) (n : Nat) (a : α),
    (σ.arguments.drop n).take (TemplateArgument.count α) = TemplateArgument.terms a →
      meaning (σ.pull env) (TemplateArgument.placeholder n) = meaning env a

open Meaning LawfulArgument

instance {w : Nat} : LawfulArgument (Value w) (BitVec w) where
  meaning env v := wordOf env v
  meaning_relocate σ env v := toWord_congr fun i _ => σ.eval_term env v.term i
  terms_length _ := rfl
  meaning_placeholder σ env n a h := by
    have hn : σ.arguments[n]? = some a.term := by
      have := congrArg (·[0]?) h
      simpa [TemplateArgument.count, TemplateArgument.terms] using this
    refine toWord_congr fun i hi => ?_
    show (Value.whole w (.privateInput n)).term.eval (σ.pull env) i = _
    rw [Value.eval_whole _ w _ hi]
    exact congrFun (σ.pull_inr env (by simp [Relocation.var, hn])) i

instance : LawfulArgument Unit Unit where
  meaning _ _ := ()
  meaning_relocate _ _ _ := rfl
  terms_length _ := rfl
  meaning_placeholder _ _ _ _ _ := rfl

instance {α β δ ε : Type} [Relocatable α] [Relocatable β] [Meaning α δ] [Meaning β ε] :
    Meaning (α × β) (δ × ε) where
  meaning env x := (meaning env x.1, meaning env x.2)
  meaning_relocate σ env x := by
    show (meaning env (Relocatable.relocate σ x.1), meaning env (Relocatable.relocate σ x.2)) = _
    rw [meaning_relocate, meaning_relocate]

instance {α β δ ε : Type} [TemplateArgument α] [TemplateArgument β] [LawfulArgument α δ]
    [LawfulArgument β ε] :
    LawfulArgument (α × β) (δ × ε) where
  terms_length x := by
    show (TemplateArgument.terms x.1 ++ TemplateArgument.terms x.2).length =
      TemplateArgument.count α + TemplateArgument.count β
    rw [List.length_append, LawfulArgument.terms_length (δ := δ),
      LawfulArgument.terms_length (δ := ε)]
  meaning_placeholder σ env n x h := by
    have hlen := LawfulArgument.terms_length (δ := δ) x.1
    have h' : (σ.arguments.drop n).take (TemplateArgument.count α) ++
        ((σ.arguments.drop n).drop (TemplateArgument.count α)).take (TemplateArgument.count β) =
          TemplateArgument.terms x.1 ++ TemplateArgument.terms x.2 := by
      rw [← List.take_add]; exact h
    have hsize := congrArg List.length h
    simp only [TemplateArgument.count, TemplateArgument.terms, List.length_take, List.length_append,
      List.length_drop] at hsize
    obtain ⟨h₁, h₂⟩ := List.append_inj h' (by
      rw [List.length_take, List.length_drop, hlen]; omega)
    rw [List.drop_drop] at h₂
    show (meaning (σ.pull env) (TemplateArgument.placeholder n : α),
      meaning (σ.pull env) (TemplateArgument.placeholder (n + TemplateArgument.count α) : β)) = _
    rw [meaning_placeholder σ env n x.1 h₁, meaning_placeholder σ env _ x.2 h₂]
    rfl

/-! ## What the frame's call passes -/

/-- An entry of a log that holds, holds. -/
theorem holds_of_mem {env : Env} : ∀ {es : List Entry} {e : Entry},
    Entry.HoldsAll env es → e ∈ es → e.Holds env
  | [], _, _, h => by cases h
  | e' :: es, e, hall, h => by
    simp only [Entry.HoldsAll] at hall
    rcases List.mem_cons.mp h with rfl | hmem
    · exact hall.1
    · exact holds_of_mem hall.2 hmem

/-- A materialized vector whose assertion holds, holds its value. -/
theorem Materialized.holds_of_assertion {env : Env} {m : Materialized}
    (h : m.assertion.Holds env) : m.Holds env 0 := by
  intro row hrow
  simp only [Materialized.assertion, Entry.Holds] at h
  have hzero := h row hrow
  simp only [Linear.eval, termsAt_cons, bitAt_whole, hrow, decide_true, Bool.true_and] at hzero
  show env (.call 0 m.id) row = (termsAt env m.term.terms row ^^ m.term.constant.testBit row)
  revert hzero
  cases env (.call 0 m.id) row <;> cases termsAt env m.term.terms row <;>
    cases m.term.constant.testBit row <;> simp

/-- What the frame's call passes for an input with a bound value of its width is that value,
relocated. -/
theorem frameArgument_term {width : Nat → Nat} {binding : Nat → Option Term} (σ : Relocation)
    {n : NamedVector} (next : Nat) {t : Term} (ht : binding n.id = some t)
    (hw : t.width = width n.id) :
    (frameArgument width binding σ n next).term = σ.term t := by
  simp [frameArgument, boundTerm, ht, hw]

/-- Where the frame's call's inputs are what it passes, each input with a bound value of its
width holds that value, relocated. -/
theorem frameArguments_inputsAre {width : Nat → Nat} {binding : Nat → Option Term}
    (σ : Relocation) (env : Env) (k : Nat) : ∀ (inputs : List NamedVector) (next : Nat),
    InputsAre env k (inputs.map fun n => ⟨width n.id, 1, #v[n.id]⟩)
      (frameArguments width binding σ inputs next) →
    ∀ n ∈ inputs, ∀ t, binding n.id = some t → t.width = width n.id →
      ∀ row < width n.id, env (.call k n.id) row = (σ.term t).eval env row
  | [], _, _ => fun _ h => by cases h
  | n :: ns, next, h => fun n' hn' t ht hw row hrow => by
    rcases List.mem_cons.mp hn' with rfl | hmem
    · have hfirst := h.1 0 row hrow
      rw [← frameArgument_term σ next ht hw]
      exact hfirst
    · exact frameArguments_inputsAre σ env k ns _ h.2 n' hmem t ht hw row hrow

/-- Every materialized vector holds its value, if the assertions for those the frame's call
does not give their values hold, and those it does give their values hold them. -/
theorem materialized_hold {width : Nat → Nat} {binding : Nat → Option Term}
    {inputs : List NamedVector} {materialized : List Materialized} {env : Env}
    (hasserted : Entry.HoldsAll env (templateAssertions width binding inputs materialized))
    (hpassed : ∀ m ∈ materialized, m.Passed width binding inputs = true → m.Holds env 0) :
    ∀ m ∈ materialized, m.Holds env 0 := by
  intro m hm
  by_cases hp : m.Passed width binding inputs = true
  · exact hpassed m hm hp
  · refine Materialized.holds_of_assertion (holds_of_mem hasserted ?_)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, by simpa using hp⟩)

/-! ## A call of a template -/

theorem frameChip_of_holds {s : BuildState} {v : Nat → Bits} (h : (frameChip s).Holds v) :
    frameChip s = ({ s with inputs := s.freeVectors, outputs := [] } : BuildState).finish := by
  unfold frameChip at h ⊢
  dsimp only at h ⊢
  split
  · rfl
  · next hfail =>
    simp only [hfail] at h
    exact absurd h (Chip.not_holds_refusing _ _ v)

/-- `ChipTemplate.call_spec`, for a call with the frame's call: where the call's log holds, the
body's frame and log hold in the environment pulled back to the template, and each
materialized vector holds its value, by the frame's call's inputs or by its assertion. -/
theorem ChipTemplate.callWithFrame_spec {α β δ ε : Type} [TemplateArgument α] [Relocatable β]
    [LawfulArgument α δ] [Meaning β ε] {name : String} {body : α → ChipM β}
    {G : δ → ε → Prop}
    (h : ∀ a, BodySpec (body a) fun r _ env => G (meaning env a) (meaning env r))
    (arguments : α) :
    Spec ((chipTemplate name body).callWithFrame arguments)
      (fun r env => G (meaning env arguments) (meaning env r)) := by
  intro c env hlog
  obtain ⟨-, hgrows, -, sem⟩ :=
    h (TemplateArgument.placeholder 0) (templateStart (TemplateArgument.count α)) ⟨rfl, rfl⟩ trivial
  let r := (body (TemplateArgument.placeholder 0)).run (templateStart (TemplateArgument.count α))
  let T := chipTemplate name body
  let σ := T.relocation arguments c
  have hlog : Entry.HoldsAll env
      (framePrivateEntries T.frame.committedWidth T.binding T.frame.inputs c.privateInputs ++
        .call T.typedFrame c.calls
            (frameArguments T.frame.committedWidth T.binding σ T.frame.inputs c.privateInputs) ::
          σ.entries (r.2.log ++ templateAssertions T.frame.committedWidth T.binding
            T.frame.inputs r.2.materialized)) := by
    have hcomposite : Entry.HoldsAll env [.composite name
        (framePrivateEntries T.frame.committedWidth T.binding T.frame.inputs c.privateInputs ++
          .call T.typedFrame c.calls
              (frameArguments T.frame.committedWidth T.binding σ T.frame.inputs
                c.privateInputs) ::
            σ.entries (r.2.log ++ templateAssertions T.frame.committedWidth T.binding
              T.frame.inputs r.2.materialized))] := hlog
    simp only [Entry.HoldsAll, Entry.Holds, and_true] at hcomposite
    exact hcomposite
  have hrest := ((holdsAll_append env _ _).mp hlog).2
  simp only [Entry.HoldsAll, Entry.Holds] at hrest
  obtain ⟨⟨hframe, hinputs⟩, hbody⟩ := hrest
  obtain ⟨hbodyLog, hasserted⟩ := (holdsAll_append _ _ _).mp (σ.holdsAll env _ hbody)
  have hframe : (frameChip r.2.frame).Holds fun id => env (.call c.calls id) := hframe
  have hsound := (frameChip_sound r.2.frame).1
  have hchip := frameChip_of_holds hframe
  rw [hchip] at hframe hsound
  have hreads : r.2.frame.ReadsEarlier :=
    readsEarlier_of_sound { r.2.frame with inputs := r.2.frame.freeVectors, outputs := [] } hsound
  have hvectors : r.2.vectors (σ.pull env) = fun id => env (.call c.calls id) := by
    unfold ChipState.vectors
    rw [hgrows.frameCall]
    rfl
  have hmaterialized : ∀ m ∈ r.2.materialized, m.Holds (σ.pull env) r.2.frameCall := by
    rw [hgrows.frameCall]
    refine materialized_hold hasserted fun m _ hp row hrow => ?_
    simp only [Materialized.Passed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at hp
    obtain ⟨⟨⟨n, hn, hid⟩, hbound⟩, hwidth⟩ := hp
    have hinput := frameArguments_inputsAre σ env c.calls T.frame.inputs c.privateInputs hinputs
      n hn m.term (by rw [hid]; exact hbound) (by rw [hid]; exact hwidth) row
      (by rw [hid, ← hwidth]; exact hrow)
    rw [hid, σ.eval_term] at hinput
    exact hinput
  have hmeaning : G (meaning (σ.pull env) (TemplateArgument.placeholder 0 : α))
      (meaning (σ.pull env) r.1) := sem r.2 (σ.pull env) (bodyLogic.refl _)
    ⟨⟨hreads, hvectors ▸ (holds_finish
      { r.2.frame with inputs := r.2.frame.freeVectors, outputs := [] } _).mp hframe⟩,
      hbodyLog, hmaterialized⟩
  have harguments : (σ.arguments.drop 0).take (TemplateArgument.count α) =
      TemplateArgument.terms arguments := by
    show ((TemplateArgument.terms arguments).drop 0).take (TemplateArgument.count α) = _
    rw [List.drop_zero, ← LawfulArgument.terms_length (δ := δ) arguments, List.take_length]
  rw [meaning_placeholder σ env 0 arguments harguments] at hmeaning
  show G (meaning env arguments) (meaning env (Relocatable.relocate σ r.1))
  rw [meaning_relocate]
  exact hmeaning

/-- A frame with no row holds on any vectors: its build state has no constraint, and it passed
its check. -/
theorem frameChip_of_rows {s : BuildState} (h : (frameChip s).andConstraints = []) :
    s.constraints = [] ∧ frameChip s =
      ({ s with inputs := s.freeVectors, outputs := [] } : BuildState).finish := by
  unfold frameChip at h ⊢
  dsimp only at h ⊢
  split
  · next hpass =>
    simp only [hpass, ↓reduceIte] at h
    exact ⟨by simpa [BuildState.finish] using h, rfl⟩
  · next hfail =>
    simp only [hfail] at h
    simp [Chip.refusing] at h

/-- `ChipTemplate.call_spec`, for a call of a frameless template: the frame has no row, so it
holds on any vectors; it has no input, so every materialized vector has its assertion; and the
relocated log is the whole of the call's. -/
theorem ChipTemplate.callFrameless_spec {α β δ ε : Type} [TemplateArgument α] [Relocatable β]
    [LawfulArgument α δ] [Meaning β ε] {name : String} {body : α → ChipM β}
    {G : δ → ε → Prop}
    (h : ∀ a, BodySpec (body a) fun r _ env => G (meaning env a) (meaning env r))
    (arguments : α) (hframeless : (chipTemplate name body).frameless = true) :
    Spec ((chipTemplate name body).callFrameless arguments)
      (fun r env => G (meaning env arguments) (meaning env r)) := by
  intro c env hlog
  obtain ⟨-, hgrows, -, sem⟩ :=
    h (TemplateArgument.placeholder 0) (templateStart (TemplateArgument.count α)) ⟨rfl, rfl⟩ trivial
  let r := (body (TemplateArgument.placeholder 0)).run (templateStart (TemplateArgument.count α))
  let T := chipTemplate name body
  let σ := T.relocationFrameless arguments c
  have hbody : Entry.HoldsAll env (σ.entries (r.2.log ++
      templateAssertions T.frame.committedWidth T.binding T.frame.inputs r.2.materialized)) := by
    have hcomposite : Entry.HoldsAll env [.composite name (σ.entries (r.2.log ++
        templateAssertions T.frame.committedWidth T.binding T.frame.inputs
          r.2.materialized))] := hlog
    simp only [Entry.HoldsAll, Entry.Holds, and_true] at hcomposite
    exact hcomposite
  obtain ⟨hbodyLog, hasserted⟩ := (holdsAll_append _ _ _).mp (σ.holdsAll env _ hbody)
  have hparts : (T.frame.committedWidths = [] ∧ T.frame.andConstraints = []) ∧
      T.frame.inputs = [] := by
    have := hframeless
    simp only [ChipTemplate.frameless, Bool.and_eq_true, List.isEmpty_iff] at this
    exact this
  obtain ⟨hconstraints, hchip⟩ := frameChip_of_rows (s := r.2.frame) hparts.1.2
  have hsound : (frameChip r.2.frame).Sound = true := (frameChip_sound r.2.frame).1
  rw [hchip] at hsound
  have hreads : r.2.frame.ReadsEarlier :=
    readsEarlier_of_sound { r.2.frame with inputs := r.2.frame.freeVectors, outputs := [] } hsound
  have hsat : r.2.frame.Sat (r.2.vectors (σ.pull env)) := by
    intro constraint hmem
    rw [hconstraints] at hmem
    cases hmem
  have hmaterialized : ∀ m ∈ r.2.materialized, m.Holds (σ.pull env) r.2.frameCall := by
    rw [hgrows.frameCall]
    refine materialized_hold hasserted fun m _ hp => ?_
    have hinputs : T.frame.inputs = [] := hparts.2
    simp [Materialized.Passed, hinputs] at hp
  have hmeaning : G (meaning (σ.pull env) (TemplateArgument.placeholder 0 : α))
      (meaning (σ.pull env) r.1) := sem r.2 (σ.pull env) (bodyLogic.refl _)
    ⟨⟨hreads, hsat⟩, hbodyLog, hmaterialized⟩
  have harguments : (σ.arguments.drop 0).take (TemplateArgument.count α) =
      TemplateArgument.terms arguments := by
    show ((TemplateArgument.terms arguments).drop 0).take (TemplateArgument.count α) = _
    rw [List.drop_zero, ← LawfulArgument.terms_length (δ := δ) arguments, List.take_length]
  rw [meaning_placeholder σ env 0 arguments harguments] at hmeaning
  show G (meaning env arguments) (meaning env (Relocatable.relocate σ r.1))
  rw [meaning_relocate]
  exact hmeaning

/-- **A template's specification from its body's.** If, for every argument, the body's
specification relates what the argument and the result mean, then so does a call of the
template: the body ran once, on placeholders, and where the call's log holds, the body's frame
and log hold in the environment pulled back to the template, in which the placeholders mean
what the arguments passed mean. -/
theorem ChipTemplate.call_spec {α β δ ε : Type} [TemplateArgument α] [Relocatable β]
    [LawfulArgument α δ] [Meaning β ε] {name : String} {body : α → ChipM β}
    {G : δ → ε → Prop}
    (h : ∀ a, BodySpec (body a) fun r _ env => G (meaning env a) (meaning env r))
    (arguments : α) :
    Spec ((chipTemplate name body).call arguments)
      (fun r env => G (meaning env arguments) (meaning env r)) := by
  unfold ChipTemplate.call
  split
  · next hframeless => exact ChipTemplate.callFrameless_spec h arguments hframeless
  · exact ChipTemplate.callWithFrame_spec h arguments

end Arithmetization
