import Epoch.Arithmetization.Builder
import Epoch.Proofs.Arithmetization.Addition
import Epoch.Proofs.Arithmetization.Program

/-!
# Specifications of builder programs

A builder program only ever puts expressions, constraints and named vectors in front of the ones
it has, so the state it ends in extends every state it passes through. A specification
`ChipSpec prog φ` says what a program builds: run from any well-formed state, `φ r F v` holds of
its result `r` in every state `F` the run grows into, for every assignment `v` of the committed
vectors under which `F`'s constraints hold. Values are always read in that final state `F`, so
they never need carrying from one state to the next. Widths are in the vectors' types, so
specifications say nothing about them.

`F` is also assumed to read each expression only from earlier ones (`ReadsEarlier`), which a
finished chip that is sound does (`Chip.Sound`), so specifications need no hypotheses
that the vectors they are given exist.

A chip's proof walks its program with `ChipSpec.step` and `ChipSpec.done` (or `ChipSpec.last`), with
`ChipSpec.ofFnM` for a vector of programs and `ChipSpec.foldlM` for a program run over a list.
-/

namespace Arithmetization

open Builder

/-! ## States -/

/-- The counters of `s` are the lengths of its lists. -/
def BuildState.WF (s : BuildState) : Prop :=
  s.numExpressions = s.expressions.length ∧ s.numCommitted = s.committed.length

/-- The bits of each expression of `s` on committed vectors `v`, by position. -/
def BuildState.val (s : BuildState) (v : Nat → Bits) : Nat → Bits := valueRev v s.expressions

/-- The word of vector `x` in `s`, on committed vectors `v`. -/
abbrev BuildState.word {w : Nat} (s : BuildState) (v : Nat → Bits) (x : Vec w) : BitVec w :=
  toWord w (s.val v x.expr)

/-- Vector `x` of `s` is the input `name`: a committed vector the inputs name. -/
def BuildState.Input {w : Nat} (s : BuildState) (v : Nat → Bits) (name : String) (x : Vec w) :
    Prop :=
  ∃ id, ⟨name, id⟩ ∈ s.inputs ∧ s.val v x.expr = v id

/-- The output `name` of `s` is a committed vector equal to vector `x` below its width. -/
def BuildState.Output {w : Nat} (s : BuildState) (v : Nat → Bits) (name : String) (x : Vec w) :
    Prop :=
  ∃ id, ⟨name, id⟩ ∈ s.outputs ∧ ∀ i < w, v id i = s.val v x.expr i

/-- Every constraint of `s` holds on committed vectors `v`. -/
def BuildState.Sat (s : BuildState) (v : Nat → Bits) : Prop :=
  ∀ c ∈ s.constraints, ∀ i < c.width,
    (s.val v c.a i && s.val v c.b i) = s.val v c.c i

/-- Position `j` of `s` holds expression `e`. -/
def BuildState.At (s : BuildState) (j : Nat) (e : Expression) : Prop :=
  s.expressions.reverse[j]? = some e

/-- Every expression of `s` reads only earlier positions. -/
def BuildState.ReadsEarlier (s : BuildState) : Prop :=
  ∀ j e, s.At j e → e.op.readsBelow j = true

/-! ### The parts of well-formedness -/

section WellFormed

variable {chip : Chip} (h : chip.WellFormed = true)
include h

theorem Chip.WellFormed.readsEarlier : readsEarlierFrom 0 chip.expressions = true := by
  simp only [Chip.WellFormed, Bool.and_eq_true] at h; exact h.1.1.1.1.1

theorem Chip.WellFormed.sourcesReadEarlier :
    sourcesReadEarlierFrom chip.witnessSources 0 0 chip.expressions = true := by
  simp only [Chip.WellFormed, Bool.and_eq_true] at h; exact h.1.1.2

theorem Chip.WellFormed.widthsFit : chip.WidthsFit = true := by
  simp only [Chip.WellFormed, Bool.and_eq_true] at h; exact h.1.2

theorem Chip.WellFormed.inputsPlain : chip.InputsPlain = true := by
  simp only [Chip.WellFormed, Bool.and_eq_true] at h; exact h.2

end WellFormed

section Sound

variable {chip : Chip} (h : chip.Sound = true)
include h

theorem Chip.Sound.readsEarlier : readsEarlierFrom 0 chip.expressions = true := by
  simp only [Chip.Sound, Bool.and_eq_true] at h; exact h.1.1

theorem Chip.Sound.inputsNodup : decide (chip.inputs.map (·.name)).Nodup = true := by
  simp only [Chip.Sound, Bool.and_eq_true] at h; exact h.1.2

theorem Chip.Sound.outputsNodup : decide (chip.outputs.map (·.name)).Nodup = true := by
  simp only [Chip.Sound, Bool.and_eq_true] at h; exact h.2

end Sound

theorem holds_finish (s : BuildState) (v : Nat → Bits) : s.finish.Holds v ↔ s.Sat v := by
  simp [Chip.Holds, BuildState.finish, BuildState.Sat, BuildState.val, value]

/-- A finished state whose chip is sound reads only earlier positions. -/
theorem readsEarlier_of_sound (s : BuildState) (h : s.finish.Sound = true) :
    s.ReadsEarlier := by
  have reads : ∀ (es : List Expression) (j : Nat), readsEarlierFrom j es = true →
      ∀ k (e : Expression), es[k]? = some e → e.op.readsBelow (j + k) = true := by
    intro es
    induction es with
    | nil => intro _ _ k e h; simp at h
    | cons e' es ih =>
      intro j hj k e he
      simp only [readsEarlierFrom, Bool.and_eq_true] at hj
      cases k with
      | zero => simp at he; subst he; simpa using hj.1
      | succ k =>
        have := ih (j + 1) hj.2 k e (by simpa using he)
        rwa [show j + 1 + k = j + (k + 1) from by omega] at this
  intro j e hat
  simpa [BuildState.finish] using reads _ 0 (Chip.Sound.readsEarlier h) j e hat

/-- `t` keeps every expression, constraint and named vector of `s`, with new ones in front, and
keeps the counters right. -/
structure Grows (s t : BuildState) : Prop where
  expressions : ∃ xs, t.expressions = xs ++ s.expressions
  constraints : ∃ ys, t.constraints = ys ++ s.constraints
  inputs      : ∃ zs, t.inputs = zs ++ s.inputs
  outputs     : ∃ zs, t.outputs = zs ++ s.outputs
  wf          : s.WF → t.WF

theorem Grows.refl (s : BuildState) : Grows s s :=
  ⟨⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, id⟩

theorem Grows.trans {s t u : BuildState} (h₁ : Grows s t) (h₂ : Grows t u) : Grows s u := by
  obtain ⟨⟨xs, hx⟩, ⟨ys, hy⟩, ⟨is, hi⟩, ⟨os, ho⟩, hw⟩ := h₁
  obtain ⟨⟨xs', hx'⟩, ⟨ys', hy'⟩, ⟨is', hi'⟩, ⟨os', ho'⟩, hw'⟩ := h₂
  exact ⟨⟨xs' ++ xs, by simp [hx', hx]⟩, ⟨ys' ++ ys, by simp [hy', hy]⟩,
    ⟨is' ++ is, by simp [hi', hi]⟩, ⟨os' ++ os, by simp [ho', ho]⟩, hw' ∘ hw⟩

theorem valueRev_append (v : Nat → Bits) (xs ys : List Expression) {j : Nat}
    (hj : j < ys.length) : valueRev v (xs ++ ys) j = valueRev v ys j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, valueRev]
    have hne : ¬ (j = (xs ++ ys).length) := by simp only [List.length_append]; omega
    simp only [hne, ↓reduceIte, ih]

/-! ## Positions -/

section Positions

variable {F : BuildState} {v : Nat → Bits}

/-- The expressions `ys` pushed onto `s`, last first, sit at the positions after `s`'s. -/
theorem at_block {s t : BuildState} {ys : List Expression} (hs : s.WF)
    (ht : t.expressions = ys ++ s.expressions) (hG : Grows t F) {k : Nat} (hk : k < ys.length) :
    F.At (s.numExpressions + k) (ys.reverse[k]'(by simpa using hk)) := by
  obtain ⟨⟨xs, hx⟩, -, -, -, -⟩ := hG
  simp only [BuildState.At, hx, ht, List.reverse_append, List.append_assoc]
  rw [List.getElem?_append_right (by simp [hs.1])]
  simp only [List.length_reverse, ← hs.1, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hk)]
  exact List.getElem?_eq_getElem _

/-- Positions of `s` hold the same expressions in any state it grows into. -/
theorem at_of_grows {s : BuildState} (hG : Grows s F) {k : Nat} {e : Expression}
    (h : s.At k e) : F.At k e := by
  obtain ⟨⟨xs, hx⟩, -, -, -, -⟩ := hG
  have hk : k < s.expressions.reverse.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [BuildState.At, hx, List.reverse_append]
  rw [List.getElem?_append_left hk]
  exact h

/-- A list whose reverse holds `e` at `j` is some list, then `e`, then `j` more. -/
private theorem split_at_reverse {l : List Expression} {j : Nat} {e : Expression}
    (h : l.reverse[j]? = some e) : ∃ xs rest, l = xs ++ e :: rest ∧ rest.length = j := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨(l.reverse.drop (j + 1)).reverse, (l.reverse.take j).reverse, ?_, ?_⟩
  · have h1 : l.reverse.take j ++ e :: l.reverse.drop (j + 1) = l.reverse := by
      rw [← heq, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    calc l = l.reverse.reverse := (List.reverse_reverse l).symm
      _ = (l.reverse.take j ++ e :: l.reverse.drop (j + 1)).reverse := by rw [h1]
      _ = _ := by simp
  · have := hlt; simp only [List.length_reverse] at this
    simp only [List.length_reverse, List.length_take]; omega

/-- An operation reads the same on two expression lists that agree below `j`. -/
theorem Op.eval_congr {op : Op} {j : Nat} (h : op.readsBelow j = true) (v : Nat → Bits)
    {p q : Nat → Bits} (hpq : ∀ a < j, p a = q a) (w : Nat) :
    op.eval v p w = op.eval v q w := by
  cases op with
  | committed _ | constant _ => rfl
  | xor a b =>
    simp only [Op.readsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Op.eval, hpq a h.1, hpq b h.2]
  | rotateRight x _ | shiftLeft x _ | broadcast x | slice x _ | place x _ _ | linear x _ =>
    simp only [Op.readsBelow, decide_eq_true_eq] at h
    simp only [Op.eval, hpq x h]

/-- The value at a position is its expression's operation on the values of the state. -/
theorem val_at (hR : F.ReadsEarlier) {j : Nat} {e : Expression} (h : F.At j e) :
    F.val v j = e.op.eval v (F.val v) e.width := by
  obtain ⟨xs, rest, hsplit, hlen⟩ := split_at_reverse h
  have prior : ∀ a < j, valueRev v rest a = F.val v a := fun a ha => by
    rw [BuildState.val, hsplit, ← List.singleton_append, ← List.append_assoc,
      valueRev_append _ _ _ (by omega)]
  have hj : F.val v j = e.op.eval v (valueRev v rest) e.width := by
    rw [BuildState.val, hsplit, valueRev_append _ _ _ (by simp; omega)]
    simp only [valueRev, hlen, ↓reduceIte]
  rw [hj]
  exact Op.eval_congr (hR j e h) v prior e.width

end Positions

/-! ## Specifications -/

/-- The chip builder's states, as specifications see them: a finished state holds on committed
vectors `v` when it reads only earlier positions and its constraints hold on `v`. -/
def chipLogic : Logic BuildState (Nat → Bits) where
  WF    := BuildState.WF
  Grows := Grows
  refl  := Grows.refl
  trans := Grows.trans
  Holds := fun F v => F.ReadsEarlier ∧ F.Sat v

/-- A specification of chip program `prog` (see `Logic.Spec`): `φ r F v` holds of its result `r`
in every state `F` the run grows into that reads only earlier positions and whose constraints hold
on `v`. -/
abbrev ChipSpec {α : Type} (prog : BuilderM α) (φ : α → BuildState → (Nat → Bits) → Prop) : Prop :=
  chipLogic.Spec (fun _ => True) prog (fun _ _ _ => True) φ

namespace ChipSpec

variable {α β γ : Type}

/-- A specification from a proof about one run: it grows the state, and `φ` holds in every state
it grows into that reads only earlier positions and holds. -/
theorem ofRun {prog : BuilderM α} {φ : α → BuildState → (Nat → Bits) → Prop}
    (h : ∀ s : BuildState, s.WF → Grows s (prog.run s).2 ∧
      ∀ F v, Grows (prog.run s).2 F → F.ReadsEarlier → F.Sat v → φ (prog.run s).1 F v) :
    ChipSpec prog φ := fun s hs _ =>
  let ⟨g, sem⟩ := h s hs
  ⟨g.wf hs, g, trivial, fun F v hG ⟨hR, hS⟩ => sem F v hG hR hS⟩

/-- Say less of the result. -/
theorem mono {prog : BuilderM α} {φ φ' : α → BuildState → (Nat → Bits) → Prop} (h : ChipSpec prog φ)
    (hφ : ∀ r F v, φ r F v → φ' r F v) : ChipSpec prog φ' :=
  Logic.mono h (fun _ h => h) (fun _ _ _ h => h) hφ

/-- `Logic.step` for a chip program, which has no precondition and no start relation. -/
theorem step {x : BuilderM α} {f : α → BuilderM β} {φx : α → BuildState → (Nat → Bits) → Prop}
    {s : BuildState} {R : β → BuildState → Prop} {Γ : List (BuildState → (Nat → Bits) → Prop)}
    {φ : β → BuildState → (Nat → Bits) → Prop} (hx : ChipSpec x φx) (hs : s.WF)
    (k : ∀ a t, t.WF → chipLogic.Post t R (φx a :: Γ) φ ((f a).run t)) :
    chipLogic.Post s R Γ φ ((x >>= f).run s) :=
  Logic.step hx hs trivial fun a t w _ _ => k a t w

/-- `Logic.last` for a chip program. -/
theorem last {x : BuilderM α} {φx : α → BuildState → (Nat → Bits) → Prop} {s : BuildState}
    {Γ : List (BuildState → (Nat → Bits) → Prop)} {φ : α → BuildState → (Nat → Bits) → Prop}
    (hx : ChipSpec x φx)
    (hs : s.WF) (k : ∀ a F v, Logic.Assuming (φx a :: Γ) F v (φ a F v)) :
    chipLogic.Post s (fun _ _ => True) Γ φ (x.run s) :=
  Logic.last hx hs trivial fun a _ _ _ _ => ⟨trivial, fun F v _ _ => k a F v⟩

/-- `Logic.done` for a chip program. -/
theorem done {t : BuildState} {b : β} {Γ : List (BuildState → (Nat → Bits) → Prop)}
    {φ : β → BuildState → (Nat → Bits) → Prop} (hw : t.WF)
    (hsem : ∀ F v, Logic.Assuming Γ F v (φ b F v)) :
    chipLogic.Post t (fun _ _ => True) Γ φ ((Pure.pure b : BuilderM β).run t) :=
  Logic.done hw trivial fun F v _ _ => hsem F v

/-- A vector of programs, run in order. -/
theorem ofFnM {n : Nat} {f : Fin n → BuilderM α} {φ : Fin n → α → BuildState → (Nat → Bits) → Prop}
    (h : ∀ i, ChipSpec (f i) (φ i)) :
    ChipSpec (Vector.ofFnM f) (fun r F v => ∀ i, φ i r[i] F v) :=
  Logic.ofFnM (fun _ => True) h

/-- A program run over a list, from an initial result: if each step moves the meaning `μ` of its
result by `step`, the whole run moves it by `step` over the list. -/
theorem foldlM {δ : Type} {f : β → γ → BuilderM β}
    (μ : β → BuildState → (Nat → Bits) → δ) (step : BuildState → (Nat → Bits) → δ → γ → δ)
    (h : ∀ acc x, ChipSpec (f acc x) (fun r F v => μ r F v = step F v (μ acc F v) x)) :
    ∀ (xs : List γ) (init : β),
      ChipSpec (xs.foldlM f init) (fun r F v => μ r F v = xs.foldl (step F v) (μ init F v)) :=
  fun xs init => Logic.foldlM (fun _ => True) xs μ step
    (fun acc i _ => h acc xs[i]) init

end ChipSpec

/-! ## Primitive operations -/

section Primitives

variable {w : Nat}

theorem run_addExpression (op : Op) (width : Nat) (s : BuildState) :
    (addExpression op width).run s =
      (⟨s.numExpressions⟩,
       { s with expressions := ⟨width, op⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1 }) := rfl

/-- A new expression is its operation on the values before it. -/
theorem addExpression_spec (op : Op) (w : Nat) :
    ChipSpec (addExpression op w) (fun r F v => F.val v r.expr = op.eval v (F.val v) w) := by
  refine ChipSpec.ofRun fun s hs => ?_
  rw [run_addExpression]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], h.2⟩⟩,
    fun F v hG hR _ => ?_⟩
  exact val_at hR (at_block (ys := [⟨w, op⟩]) hs rfl hG (k := 0) (by simp))

theorem xor_spec (a b : Vec w) :
    ChipSpec (xor a b)
      (fun r F v => F.val v r.expr = fun i => F.val v a.expr i ^^ F.val v b.expr i) :=
  addExpression_spec _ _

theorem rotateRight_spec (a : Vec w) (n : Nat) :
    ChipSpec (rotateRight a n)
      (fun r F v => F.val v r.expr = fun i => F.val v a.expr ((i + n) % w)) :=
  addExpression_spec _ _

theorem constant_spec (w c : Nat) :
    ChipSpec (constant w c) (fun r F v => F.val v r.expr = fun i => c.testBit i) :=
  addExpression_spec _ _

theorem broadcast_spec (a : Vec 1) (w : Nat) :
    ChipSpec (broadcast a w) (fun r F v => F.val v r.expr = fun _ => F.val v a.expr 0) :=
  addExpression_spec _ _

theorem shiftLeft_spec (a : Vec w) (n : Nat) :
    ChipSpec (shiftLeft a n)
      (fun r F v => F.val v r.expr = fun i => if n ≤ i then F.val v a.expr (i - n) else false) :=
  addExpression_spec _ _

theorem slice_spec (a : Vec w) (low width : Nat) :
    ChipSpec (slice a low width)
      (fun r F v => F.val v r.expr = fun i => F.val v a.expr (i + low)) :=
  addExpression_spec _ _

theorem linear_spec (a : Vec w) (masks : List Nat) (width : Nat) :
    ChipSpec (linear a masks width)
      (fun r F v => F.val v r.expr = fun i =>
        maskedParity (F.val v a.expr) (masks.getD i 0) 64) :=
  addExpression_spec _ _

theorem place_spec (a : Vec w) (low width : Nat) :
    ChipSpec (place a low width)
      (fun r F v => F.val v r.expr = fun i =>
        decide (low ≤ i ∧ i < low + w) && F.val v a.expr (i - low)) :=
  addExpression_spec _ _

theorem run_addCommitted (w : Nat) (source : WitnessSource) (s : BuildState) :
    (addCommitted w source).run s =
      (⟨s.numExpressions⟩,
       { s with expressions := ⟨w, .committed s.numCommitted⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1,
                committed := w :: s.committed,
                numCommitted := s.numCommitted + 1,
                sources := source :: s.sources }) := rfl

/-- A new committed vector; what it holds is up to the constraints. -/
theorem addCommitted_spec (w : Nat) (source : WitnessSource) :
    ChipSpec (addCommitted w source) (fun _ _ _ => True) := by
  refine ChipSpec.ofRun fun s _ => ?_
  rw [run_addCommitted]
  exact ⟨⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩,
    fun _ _ _ _ _ => trivial⟩

/-- A hinted vector is free: its run says nothing of its bits. -/
theorem hint_spec (w : Nat) (op : HintOp) (arguments : List (List (Nat × Nat))) (low : Nat) :
    ChipSpec (hint w op arguments low) (fun _ _ _ => True) :=
  addCommitted_spec w _

theorem run_input (name : String) (w : Nat) (s : BuildState) :
    (input name w).run s =
      (⟨s.numExpressions⟩,
       { s with expressions := ⟨w, .committed s.numCommitted⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1,
                committed := w :: s.committed,
                numCommitted := s.numCommitted + 1,
                sources := .input :: s.sources,
                inputs := ⟨name, s.numCommitted⟩ :: s.inputs }) := rfl

/-- A committed vector, input `name`, is the committed vector the inputs name. -/
theorem input_spec (name : String) (w : Nat) :
    ChipSpec (input name w) (fun r F v => F.Input v name r) := by
  refine ChipSpec.ofRun fun s hs => ?_
  rw [run_input]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩,
    fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩, fun F v hG hR _ => ?_⟩
  refine ⟨s.numCommitted, ?_, ?_⟩
  · obtain ⟨-, -, ⟨zs, hz⟩, -, -⟩ := hG
    simp [hz]
  · exact val_at hR (at_block (ys := [⟨w, .committed s.numCommitted⟩]) hs rfl hG (k := 0)
      (by simp))

/-- `n` inputs named `name_0` onward. -/
theorem inputs_spec (name : String) (n w : Nat) :
    ChipSpec (inputs name n w)
      (fun r F v => ∀ i : Fin n, F.Input v (name ++ "_" ++ toString i.val) r[i]) :=
  ChipSpec.ofFnM fun _ => input_spec _ w

theorem run_and (x y : Vec w) (s : BuildState) :
    (and x y).run s =
      (⟨s.numExpressions⟩,
       { s with expressions := ⟨w, .committed s.numCommitted⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1,
                committed := w :: s.committed,
                numCommitted := s.numCommitted + 1,
                sources := .and x.expr y.expr :: s.sources,
                constraints := ⟨x.expr, y.expr, s.numExpressions, w⟩ :: s.constraints }) :=
  rfl

/-- `and x y` commits a vector that the constraint makes `x ∧ y` bit by bit. -/
theorem and_spec (x y : Vec w) :
    ChipSpec (and x y)
      (fun r F v => ∀ i < w, F.val v r.expr i = (F.val v x.expr i && F.val v y.expr i)) := by
  refine ChipSpec.ofRun fun s hs => ?_
  rw [run_and]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
    fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩, fun F v hG _ hS i hi => ?_⟩
  obtain ⟨-, ⟨ys, hy⟩, -, -, -⟩ := hG
  exact (hS ⟨x.expr, y.expr, s.numExpressions, w⟩ (by rw [hy]; simp) i hi).symm

theorem run_pushConstraint (a b c : Vec w) (s : BuildState) :
    (pushConstraint a b c).run s =
      ((), { s with constraints := ⟨a.expr, b.expr, c.expr, w⟩ :: s.constraints }) := rfl

/-- A constraint holds on each of its rows. -/
theorem pushConstraint_spec (a b c : Vec w) :
    ChipSpec (pushConstraint a b c)
      (fun _ F v => ∀ i < w, (F.val v a.expr i && F.val v b.expr i) = F.val v c.expr i) := by
  refine ChipSpec.ofRun fun s _ => ?_
  rw [run_pushConstraint]
  refine ⟨⟨⟨[], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => h⟩, fun F v hG _ hS i hi => ?_⟩
  obtain ⟨-, ⟨ys, hy⟩, -, -, -⟩ := hG
  exact hS ⟨a.expr, b.expr, c.expr, w⟩ (by rw [hy]; simp) i hi

theorem run_assertAndZero (x y : Vec w) (s : BuildState) :
    (assertAndZero x y).run s =
      ((), { s with
        expressions := ⟨w, .constant 0⟩ :: s.expressions
        numExpressions := s.numExpressions + 1
        constraints := ⟨x.expr, y.expr, s.numExpressions, w⟩ :: s.constraints
        assertions := ⟨x.expr, y.expr, s.numExpressions, w⟩ :: s.assertions }) := rfl

/-- No bit is set in both `x` and `y`. -/
theorem assertAndZero_spec (x y : Vec w) :
    ChipSpec (assertAndZero x y)
      (fun _ F v => ∀ i < w, (F.val v x.expr i && F.val v y.expr i) = false) := by
  refine ChipSpec.ofRun fun s hs => ?_
  rw [run_assertAndZero]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
    fun h => ⟨by simp [h.1], h.2⟩⟩, fun F v hG hR hS i hi => ?_⟩
  have v₀ := val_at (v := v) hR
    (at_block (ys := [⟨w, .constant 0⟩]) hs rfl hG (k := 0) (by simp))
  obtain ⟨-, ⟨ys, hy⟩, -, -, -⟩ := hG
  have row := hS ⟨x.expr, y.expr, s.numExpressions, w⟩ (by rw [hy]; simp) i hi
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.getElem_cons_zero,
    Nat.add_zero, Op.eval] at v₀
  rw [row, v₀]; simp

theorem run_output_committed (name : String) (value : Vec w) (s : BuildState) {id : Nat}
    (h : committedId? s value = some id) :
    (output name value).run s = ((), { s with outputs := ⟨name, id⟩ :: s.outputs }) := by
  show (match committedId? s value with
    | some id => _ | none => _ : BuilderM Unit).run s = _
  rw [h]; rfl

theorem run_output_new (name : String) (value : Vec w) (s : BuildState)
    (h : committedId? s value = none) :
    (output name value).run s =
      ((), { s with
        expressions := ⟨w, .constant 0⟩ ::
          ⟨w, .constant (2 ^ w - 1)⟩ ::
          ⟨w, .xor s.numExpressions value.expr⟩ ::
          ⟨w, .committed s.numCommitted⟩ :: s.expressions
        numExpressions := s.numExpressions + 4
        committed := w :: s.committed
        numCommitted := s.numCommitted + 1
        sources := .expression value.expr :: s.sources
        constraints := ⟨s.numExpressions + 1, s.numExpressions + 2, s.numExpressions + 3,
          w⟩ :: s.constraints
        outputs := ⟨name, s.numCommitted⟩ :: s.outputs }) := by
  show (match committedId? s value with
    | some id => _ | none => _ : BuilderM Unit).run s = _
  rw [h]; rfl

/-- `output name value` names a committed vector equal to `value` below its width. -/
theorem output_spec (name : String) (value : Vec w) :
    ChipSpec (output name value) (fun _ F v => F.Output v name value) := by
  refine ChipSpec.ofRun fun s hs => ?_
  cases hc : committedId? s value with
  | some id =>
    -- `value` is committed vector `id` already.
    obtain ⟨e, he, hop⟩ : ∃ e, s.At value.expr e ∧ e.op = .committed id := by
      unfold committedId? at hc
      revert hc
      cases h : s.expressions.reverse[value.expr]? with
      | none => simp
      | some e => cases hop : e.op <;> simp [BuildState.At, h, hop]
    rw [run_output_committed name value s hc]
    refine ⟨⟨⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩, fun h => h⟩,
      fun F v hG hR _ => ⟨id, ?_, fun i _ => ?_⟩⟩
    · obtain ⟨-, -, -, ⟨zs, hz⟩, -⟩ := hG
      simp [hz]
    · rw [val_at hR (at_of_grows hG he), hop]; rfl
  | none =>
    -- Commit `value`, and constrain the committed vector XOR it to zero.
    rw [run_output_new name value s hc]
    refine ⟨⟨⟨[_, _, _, _], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩,
      fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩,
      fun F v hG hR hS => ⟨s.numCommitted, ?_, fun i hi => ?_⟩⟩
    · obtain ⟨-, -, -, ⟨zs, hz⟩, -⟩ := hG
      simp [hz]
    have hat := fun k (hk : k < 4) =>
      at_block (ys := [⟨w, .constant 0⟩, ⟨w, .constant (2 ^ w - 1)⟩,
        ⟨w, .xor s.numExpressions value.expr⟩, ⟨w, .committed s.numCommitted⟩]) hs rfl hG
        (k := k) (by simpa using hk)
    have v₀ := val_at (v := v) hR (hat 0 (by omega))
    have v₁ := val_at (v := v) hR (hat 1 (by omega))
    have v₂ := val_at (v := v) hR (hat 2 (by omega))
    have v₃ := val_at (v := v) hR (hat 3 (by omega))
    obtain ⟨-, ⟨ys, hy⟩, -, -, -⟩ := hG
    have row := hS ⟨s.numExpressions + 1, s.numExpressions + 2, s.numExpressions + 3, w⟩
      (by rw [hy]; simp) i hi
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero, Op.eval] at v₀ v₁ v₂ v₃ row
    rw [v₁, v₂, v₃, v₀] at row
    simp only [Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true,
      Nat.zero_testBit] at row
    cases h : v s.numCommitted i <;> cases h' : F.val v value.expr i <;> simp_all

end Primitives

/-! ## Addition -/

theorem run_pushAdditionRows {w : Nat} (x y sum : Vec w) (s : BuildState) :
    (pushAdditionRows x y sum).run s =
      ((⟨s.numExpressions⟩, ⟨s.numExpressions + 2⟩),
       { s with
         expressions :=
           [⟨w, .xor (s.numExpressions + 5) (s.numExpressions + 7)⟩,
            ⟨w, .rotateRight (s.numExpressions + 6) 1⟩,
            ⟨w, .shiftLeft x.expr 1⟩,
            ⟨w, .rotateRight (s.numExpressions + 1) 1⟩,
            ⟨w, .rotateRight (s.numExpressions + 3) 1⟩,
            ⟨w, .shiftLeft (s.numExpressions + 2) 1⟩,
            ⟨w, .xor y.expr sum.expr⟩,
            ⟨w, .xor s.numExpressions sum.expr⟩,
            ⟨w, .xor x.expr y.expr⟩] ++ s.expressions
         numExpressions := s.numExpressions + 9
         constraints := ⟨s.numExpressions, s.numExpressions + 4, s.numExpressions + 8,
           w⟩ :: s.constraints }) := rfl

/-- If the addition rows of `sum = x + y` hold, `sum` is the sum. -/
theorem pushAdditionRows_spec {w : Nat} (x y sum : Vec w) (hw : 2 ≤ w) :
    ChipSpec (pushAdditionRows x y sum)
      (fun _ F v => ∀ i < w, F.val v sum.expr i = (F.word v x + F.word v y).getLsbD i) := by
  refine ChipSpec.ofRun fun s hs => ?_
  rw [run_pushAdditionRows]
  refine ⟨⟨⟨_, rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], h.2⟩⟩,
    fun F v hG hR hS => ?_⟩
  have hat := fun k (hk : k < 9) => at_block (F := F) hs rfl hG (k := k) (by simpa using hk)
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hat
  have v0 := val_at (v := v) hR (hat 0 (by omega))
  have v1 := val_at (v := v) hR (hat 1 (by omega))
  have v2 := val_at (v := v) hR (hat 2 (by omega))
  have v3 := val_at (v := v) hR (hat 3 (by omega))
  have v4 := val_at (v := v) hR (hat 4 (by omega))
  have v5 := val_at (v := v) hR (hat 5 (by omega))
  have v6 := val_at (v := v) hR (hat 6 (by omega))
  have v7 := val_at (v := v) hR (hat 7 (by omega))
  have v8 := val_at (v := v) hR (hat 8 (by omega))
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, Op.eval]
    at v0 v1 v2 v3 v4 v5 v6 v7 v8
  obtain ⟨-, ⟨ys, hys⟩, -, -, -⟩ := hG
  have rows := hS ⟨s.numExpressions, s.numExpressions + 4, s.numExpressions + 8, w⟩
    (by rw [hys]; simp)
  have hrows : AdditionRows w (F.val v x.expr) (F.val v y.expr) (F.val v sum.expr) := by
    intro i hi
    have r := rows i hi
    simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8] at r
    by_cases htop : i < w - 1
    · have hm : (i + 1) % w = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm, htop, ite_true, Nat.le_add_left, Nat.add_sub_cancel] at r ⊢
      simpa [Bool.xor_assoc] using r
    · have hm : (i + 1) % w = 0 := by
        rw [show i + 1 = w from by omega, Nat.mod_self]
      simp only [hm, htop, ite_false, Nat.le_zero, Nat.one_ne_zero] at r ⊢
      simpa [Bool.xor_assoc] using r
  exact (additionRows_iff hw _ _ _).mp hrows

/-! ## Names -/

/-- The entry named `name` in a list whose names are distinct. -/
theorem NamedVector.lookup_of_mem {l : List NamedVector} {name : String} {id : Nat}
    (hnodup : (l.map (·.name)).Nodup) (h : ⟨name, id⟩ ∈ l) : NamedVector.lookup l name = id := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [NamedVector.lookup]
    · have hne : (e.name == name) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun he => hnodup.1 ⟨_, h, he.symm⟩
      have := ih hnodup.2 h
      simp only [NamedVector.lookup, List.find?_cons, hne] at this ⊢
      exact this

/-- In a sound finished state, input `name` is the chip's input of that name. -/
theorem BuildState.Input.val_eq {w : Nat} {s : BuildState} {v : Nat → Bits} {name : String}
    {x : Vec w}
    (h : s.Input v name x) (hsound : s.finish.Sound = true) :
    s.val v x.expr = v (s.finish.input name) := by
  obtain ⟨id, hmem, hval⟩ := h
  rw [hval, Chip.input,
    NamedVector.lookup_of_mem (of_decide_eq_true (Chip.Sound.inputsNodup hsound))
    (by simpa [BuildState.finish] using hmem)]

/-- In a sound finished state, output `name` is the chip's output of that name. -/
theorem BuildState.Output.val_eq {w : Nat} {s : BuildState} {v : Nat → Bits} {name : String}
    {x : Vec w} (h : s.Output v name x) (hsound : s.finish.Sound = true) :
    ∀ i < w, v (s.finish.output name) i = s.val v x.expr i := by
  obtain ⟨id, hmem, hval⟩ := h
  rw [Chip.output, NamedVector.lookup_of_mem (of_decide_eq_true (Chip.Sound.outputsNodup hsound))
    (by simpa [BuildState.finish] using hmem)]
  exact hval

/-! ## Words -/

theorem toWord_xor (w : Nat) (f g : Bits) :
    toWord w (fun i => f i ^^ g i) = toWord w f ^^^ toWord w g :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]

theorem toWord_rotateRight {w n : Nat} (hn : n < w) (f : Bits) :
    toWord w (fun i => f ((i + n) % w)) = (toWord w f).rotateRight n :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hn]
    by_cases h : i < w - n
    · simp only [h, ↓reduceIte, getLsbD_toWord, hi, show n + i < w from by omega, decide_true,
        Bool.true_and]
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · have hmod : (i + n) % w = i - (w - n) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [h, ↓reduceIte, getLsbD_toWord, hi, hmod, show i - (w - n) < w from by omega,
        decide_true, Bool.true_and]

theorem toWord_and (w : Nat) (f g : Bits) :
    toWord w (fun i => f i && g i) = toWord w f &&& toWord w g :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]

theorem toWord_ofNat (w c : Nat) : toWord w (fun i => c.testBit i) = BitVec.ofNat w c :=
  BitVec.eq_of_getLsbD_eq fun i _ => by rw [getLsbD_toWord, BitVec.getLsbD_ofNat]

/-! ## A chip's theorem from its program's -/

/-- The refusing chip holds on no assignment. -/
theorem Chip.not_holds_refusing (widths : List Nat) (inputs : List NamedVector) (v : Nat → Bits) :
    ¬ (Chip.refusing widths inputs).Holds v := by
  intro h
  have := h ⟨0, 0, 1, 2⟩ (by simp [Chip.refusing]) 0 (by decide)
  simp [Chip.refusing, value, valueRev, Op.eval] at this

/-- The refusing chip is not well formed. -/
theorem Chip.not_wellFormed_refusing (widths : List Nat) (inputs : List NamedVector) :
    (Chip.refusing widths inputs).WellFormed = false := by
  have : (Chip.refusing widths inputs).WidthsFit = false := by
    simp [Chip.WidthsFit, Chip.refusing, packWidths, packedWidth]
  simp [Chip.WellFormed, this]

/-- A checked chip is the chip checked, or the refusing chip. -/
theorem Chip.checked_eq_or (chip declared : Chip) : chip.checked declared = chip ∨
    chip.checked declared = Chip.refusing declared.committedWidths declared.inputs := by
  unfold Chip.checked
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A checked chip that holds on some assignment passed its check: it is the chip checked. -/
theorem Chip.checked_of_holds {chip declared : Chip} {v : Nat → Bits}
    (h : (chip.checked declared).Holds v) : chip.checked declared = chip := by
  rcases Chip.checked_eq_or chip declared with hpass | hrefused
  · exact hpass
  · rw [hrefused] at h
    exact absurd h (Chip.not_holds_refusing _ _ v)

/-- A checked chip that is well formed passed its check: it is the chip checked. -/
theorem Chip.checked_of_wellFormed {chip declared : Chip}
    (h : (chip.checked declared).WellFormed = true) : chip.checked declared = chip := by
  rcases Chip.checked_eq_or chip declared with hpass | hrefused
  · exact hpass
  · rw [hrefused, Chip.not_wellFormed_refusing] at h
    cases h

/-- A chip built in two parts is its whole program's, checked against what the first declares. -/
theorem build_bind {α : Type} (declare : BuilderM α) (body : α → BuilderM Unit) :
    build declare body =
      ((declare >>= body).run {}).2.finish.checked (declare.run {}).2.finish := rfl

/-- A chip built in one part is its program's, checked against itself. -/
theorem build_eq (prog : BuilderM Unit) :
    build prog = (prog.run {}).2.finish.checked (prog.run {}).2.finish := rfl

/-- **A chip satisfies its program's specification.** If `chip` is the chip of `prog`, checked,
and is sound, then whenever its constraints hold on `v`, the specification of `prog` holds of a
result in a state that finishes as `chip`: a chip that holds passed its check. -/
theorem ChipSpec.holds_checked {α : Type} {prog : BuilderM α}
    {φ : α → BuildState → (Nat → Bits) → Prop} (h : ChipSpec prog φ) {declared chip : Chip}
    (hchip : (prog.run {}).2.finish.checked declared = chip)
    (hsound : chip.Sound = true) (v : Nat → Bits) (hv : chip.Holds v) :
    ∃ (r : α) (F : BuildState), F.finish = chip ∧ φ r F v := by
  obtain ⟨-, -, -, sem⟩ := h {} ⟨rfl, rfl⟩ trivial
  -- The result and final state, kept opaque so that nothing evaluates the builder program.
  generalize (prog.run {}).1 = r at sem
  generalize (prog.run {}).2 = F at sem hchip
  subst hchip
  have hpass := Chip.checked_of_holds hv
  rw [hpass] at hv hsound ⊢
  exact ⟨r, F, rfl, sem F v (Grows.refl _)
    ⟨readsEarlier_of_sound F hsound, (holds_finish F v).mp hv⟩⟩

/-- `ChipSpec.holds_checked`, of the chip a program builds in one part. -/
theorem ChipSpec.holds {prog : BuilderM Unit} {φ : Unit → BuildState → (Nat → Bits) → Prop}
    (h : ChipSpec prog φ) {chip : Chip} (hchip : build prog = chip)
    (hsound : chip.Sound = true) (v : Nat → Bits) (hv : chip.Holds v) :
    ∃ (r : Unit) (F : BuildState), F.finish = chip ∧ φ r F v :=
  h.holds_checked ((build_eq prog).symm.trans hchip) hsound v hv

/-- `ChipSpec.holds_checked`, of the chip built from a declaration and a body. -/
theorem ChipSpec.holds_declared {α : Type} {declare : BuilderM α} {body : α → BuilderM Unit}
    {φ : Unit → BuildState → (Nat → Bits) → Prop} (h : ChipSpec (declare >>= body) φ)
    {chip : Chip} (hchip : build declare body = chip)
    (hsound : chip.Sound = true) (v : Nat → Bits) (hv : chip.Holds v) :
    ∃ (r : Unit) (F : BuildState), F.finish = chip ∧ φ r F v :=
  h.holds_checked ((build_bind declare body).symm.trans hchip) hsound v hv

section Names

variable {F : BuildState} {chip : Chip} {v : Nat → Bits} {w : Nat}

/-- An input of the state a chip finishes as: its word is the chip's input's. -/
theorem BuildState.Input.word {name : String} {x : Vec w} (h : F.Input v name x)
    (hF : F.finish = chip) (hsound : chip.Sound = true) :
    F.word v x = toWord w (v (chip.input name)) := by
  show toWord w (F.val v x.expr) = _
  rw [h.val_eq (hF ▸ hsound), hF]

/-- A one-bit input of the state a chip finishes as: its bit is the chip's input's. -/
theorem BuildState.Input.bit {name : String} {x : Vec 1} (h : F.Input v name x)
    (hF : F.finish = chip) (hsound : chip.Sound = true) :
    F.val v x.expr 0 = v (chip.input name) 0 := by
  rw [h.val_eq (hF ▸ hsound), hF]

/-- Inputs `name_0` onward of the state a chip finishes as: their words are the chip's
inputs'. -/
theorem BuildState.words_of_inputs {n : Nat} {name : String} {xs : Vector (Vec w) n}
    (h : ∀ k : Fin n, F.Input v (name ++ "_" ++ toString k.val) xs[k]) (hF : F.finish = chip)
    (hsound : chip.Sound = true) :
    (Vector.ofFn fun k : Fin n => F.word v xs[k]) =
      Vector.ofFn fun k : Fin n => toWord w (v (chip.input (name ++ "_" ++ toString k.val))) := by
  apply Vector.ext; intro k hk
  simp only [Vector.getElem_ofFn]
  exact (h ⟨k, hk⟩).word hF hsound

/-- An output of the state a chip finishes as: the chip's output's word is its. -/
theorem BuildState.Output.word {name : String} {x : Vec w} (h : F.Output v name x)
    (hF : F.finish = chip) (hsound : chip.Sound = true) :
    toWord w (v (chip.output name)) = F.word v x := by
  have e := h.val_eq (hF ▸ hsound)
  rw [hF] at e
  exact toWord_congr fun i hi => e i hi

end Names

/-! ## Additions -/

/-- `wrappingAdd x y` is `x + y` modulo `2 ^ w`. -/
theorem wrappingAdd_spec {w : Nat} (x y : Vec w) (hw : 2 ≤ w) :
    ChipSpec (wrappingAdd x y) (fun r F v => F.word v r = F.word v x + F.word v y) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (addCommitted_spec _ _) wf fun sum s wf => ?_
  refine ChipSpec.step (pushAdditionRows_spec x y sum hw) wf fun _ s wf => ?_
  exact ChipSpec.done wf fun _ _ _ hadd => (toWord_eq_iff _ _).mpr hadd

/-- `wrappingAddXor x y mask` is `x + y` and `(x + y) ⊕ mask` modulo `2 ^ w`. -/
theorem wrappingAddXor_spec {w : Nat} (x y mask : Vec w) (hw : 2 ≤ w) :
    ChipSpec (wrappingAddXor x y mask)
      (fun r F v => F.word v r.1 = F.word v x + F.word v y ∧
        F.word v r.2 = (F.word v x + F.word v y) ^^^ F.word v mask) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (addCommitted_spec _ _) wf fun stored s wf => ?_
  refine ChipSpec.step (xor_spec stored mask) wf fun sum s wf => ?_
  refine ChipSpec.step (pushAdditionRows_spec x y sum hw) wf fun _ s wf => ?_
  refine ChipSpec.done wf fun F v _ hsum hadd => ?_
  have e := (toWord_eq_iff _ _).mpr hadd
  refine ⟨e, ?_⟩
  -- The sum is the stored vector XOR the mask, so the stored vector is the sum XOR it.
  show toWord w (F.val v stored.expr) = _
  rw [← e, hsum, toWord_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ## Guarded equality and additions with carries -/

/-- `assertEqualWhere guard x y` makes `x` and `y` equal where `guard` is 1. -/
theorem assertEqualWhere_spec {w : Nat} (guard : Vec 1) (x y : Vec w) :
    ChipSpec (assertEqualWhere guard x y)
      (fun _ F v => F.val v guard.expr 0 = true →
        ∀ i < w, F.val v x.expr i = F.val v y.expr i) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold assertEqualWhere
  refine ChipSpec.step (broadcast_spec guard w) wf fun spread s wf => ?_
  refine ChipSpec.step (xor_spec x y) wf fun difference s wf => ?_
  refine ChipSpec.last (assertAndZero_spec spread difference) wf
    fun _ F v hspread hdiff hzero hg i hi => ?_
  have := hzero i hi
  simp only [hspread, hdiff, hg, Bool.true_and] at this
  revert this
  cases F.val v x.expr i <;> cases F.val v y.expr i <;> simp

/-- `clearTopBit v` is `v` below its top bit, and 0 at it. -/
theorem clearTopBit_spec {w : Nat} (a : Vec w) :
    ChipSpec (clearTopBit a)
      (fun r F v => ∀ i < w, F.val v r.expr i = if i < w - 1 then F.val v a.expr i else false) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold clearTopBit
  refine ChipSpec.step (shiftLeft_spec a 1) wf fun shifted s wf => ?_
  refine ChipSpec.last (rotateRight_spec shifted 1) wf fun r F v hshift hrot i hi => ?_
  rw [hrot, hshift]
  by_cases htop : i < w - 1
  · simp only [Nat.mod_eq_of_lt (show i + 1 < w by omega), htop, ↓reduceIte,
      show 1 ≤ i + 1 by omega, Nat.add_sub_cancel]
  · have : (i + 1) % w = 0 := by rw [show i + 1 = w by omega, Nat.mod_self]
    simp [this, htop]

/-- The rows of `pushCarryAdditionRows` are the addition rows with the carry in. -/
theorem pushCarryAdditionRows_spec {w : Nat} (x y sum : Vec w) (carryIn : Vec 1) :
    ChipSpec (pushCarryAdditionRows x y sum carryIn)
      (fun r F v => AdditionRowsCarry w (F.val v x.expr) (F.val v y.expr) (F.val v sum.expr)
          (F.val v carryIn.expr 0) ∧
        F.val v r.1.expr = (fun i => F.val v x.expr i ^^ F.val v y.expr i) ∧
        F.val v r.2.expr = (fun i => F.val v y.expr i ^^ F.val v sum.expr i)) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold pushCarryAdditionRows additionSides
  simp only [bind_assoc, pure_bind]
  refine ChipSpec.step (xor_spec x y) wf fun xY s wf => ?_
  refine ChipSpec.step (xor_spec xY sum) wf fun carry s wf => ?_
  refine ChipSpec.step (xor_spec y sum) wf fun ySum s wf => ?_
  refine ChipSpec.step (clearTopBit_spec ySum) wf fun bSide s wf => ?_
  refine ChipSpec.step (rotateRight_spec carry 1) wf fun next s wf => ?_
  refine ChipSpec.step (clearTopBit_spec x) wf fun xBelowTop s wf => ?_
  refine ChipSpec.step (xor_spec next xBelowTop) wf fun cSide s wf => ?_
  refine ChipSpec.step (broadcast_spec carryIn w) wf fun spread s wf => ?_
  refine ChipSpec.step (shiftLeft_spec spread (w - 1)) wf fun atTop s wf => ?_
  refine ChipSpec.step (xor_spec cSide atTop) wf fun cSideCarry s wf => ?_
  refine ChipSpec.step (pushConstraint_spec xY bSide cSideCarry) wf fun _ s wf => ?_
  refine ChipSpec.done wf fun F v hxY hcarry hySum hb hnext hxb hc hspread hat hcc hrows => ?_
  refine ⟨fun i hi => ?_, hxY, hySum⟩
  have row := hrows i hi
  simp only [hxY, hb i hi, hcc, hc, hnext, hcarry, hxb i hi, hat, hspread, hySum] at row
  rw [row]
  by_cases htop : i < w - 1
  · simp only [htop, ↓reduceIte, show ¬ (w - 1 ≤ i) by omega, Bool.xor_false]
  · simp only [htop, ↓reduceIte, show w - 1 ≤ i by omega]
    cases F.val v x.expr ((i + 1) % w) <;> cases F.val v y.expr ((i + 1) % w) <;>
      cases F.val v sum.expr ((i + 1) % w) <;> rfl

/-- `addWithCarry x y c` is `x + y + c` modulo `2 ^ w`. -/
theorem addWithCarry_spec {w : Nat} (x y : Vec w) (carryIn : Vec 1) (hw : 2 ≤ w) :
    ChipSpec (addWithCarry x y carryIn)
      (fun r F v => (F.word v r).toNat =
        ((F.word v x).toNat + (F.word v y).toNat + (F.val v carryIn.expr 0).toNat) % 2 ^ w) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold addWithCarry
  refine ChipSpec.step (addCommitted_spec _ _) wf fun sum s wf => ?_
  refine ChipSpec.step (pushCarryAdditionRows_spec x y sum carryIn) wf fun _ s wf => ?_
  refine ChipSpec.done wf fun F v _ ⟨hrows, _, _⟩ => ?_
  have h := toNat_of_additionRowsCarry hw _ _ _ _ hrows
  have hlt := (toWord w (F.val v sum.expr)).isLt
  show (toWord w (F.val v sum.expr)).toNat = _
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- `addWithCarryOut x y c` is `x + y + c` modulo `2 ^ w`, and the carry out of it: together
they make up `x + y + c`. -/
theorem addWithCarryOut_spec {w : Nat} (x y : Vec w) (carryIn : Vec 1) (hw : 2 ≤ w) :
    ChipSpec (addWithCarryOut x y carryIn)
      (fun r F v => (F.word v r.1).toNat + 2 ^ w * (F.val v r.2.expr 0).toNat =
        (F.word v x).toNat + (F.word v y).toNat + (F.val v carryIn.expr 0).toNat) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold addWithCarryOut
  refine ChipSpec.step (addCommitted_spec _ _) wf fun sum s wf => ?_
  refine ChipSpec.step (pushCarryAdditionRows_spec x y sum carryIn) wf fun r s wf => ?_
  refine ChipSpec.step (addCommitted_spec _ _) wf fun carryOut s wf => ?_
  refine ChipSpec.step (slice_spec r.1 (w - 1) 1) wf fun a s wf => ?_
  refine ChipSpec.step (slice_spec r.2 (w - 1) 1) wf fun b s wf => ?_
  refine ChipSpec.step (slice_spec x (w - 1) 1) wf fun xTop s wf => ?_
  refine ChipSpec.step (xor_spec carryOut xTop) wf fun c s wf => ?_
  refine ChipSpec.step (pushConstraint_spec a b c) wf fun _ s wf => ?_
  refine ChipSpec.done wf fun F v _ ⟨hrows, hxY, hySum⟩ _ ha hb hxTop hc hrow => ?_
  have h := toNat_of_additionRowsCarry hw _ _ _ _ hrows
  have hcs := carries_of_additionRowsCarry hw _ _ _ _ hrows (w - 1) (by omega)
  -- The carry row: the carry out is the carry out of the top position.
  have row := hrow 0 (by decide)
  simp only [ha, hb, hc, hxY, hySum, hxTop, Nat.zero_add] at row
  have hsucc := BitVec.carry_succ (w - 1) (toWord w (F.val v x.expr))
    (toWord w (F.val v y.expr)) (F.val v carryIn.expr 0)
  rw [Nat.sub_add_cancel (show 1 ≤ w by omega)] at hsucc
  have hk : F.val v carryOut.expr 0 = BitVec.carry w (toWord w (F.val v x.expr))
      (toWord w (F.val v y.expr)) (F.val v carryIn.expr 0) := by
    rw [hsucc, ← hcs]
    simp only [getLsbD_toWord, show w - 1 < w by omega, decide_true, Bool.true_and]
    revert row
    cases F.val v carryOut.expr 0 <;> cases F.val v x.expr (w - 1) <;>
      cases F.val v y.expr (w - 1) <;> cases F.val v sum.expr (w - 1) <;> decide
  show (toWord w (F.val v sum.expr)).toNat + 2 ^ w * (F.val v carryOut.expr 0).toNat = _
  rw [hk, h]

end Arithmetization
