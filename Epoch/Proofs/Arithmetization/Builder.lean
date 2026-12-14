import Epoch.Arithmetization.Builder
import Epoch.Proofs.Arithmetization.Addition
import Epoch.Proofs.Arithmetization.Program

/-!
# Specifications of builder programs

A builder program only ever puts expressions, constraints and named vectors in front of the ones
it has, so the state it ends in extends every state it passes through. A specification
`Spec prog P φ` says what a program builds: run from any well-formed state, its result `r`
satisfies `P r`, a fact about the result alone such as its width, and `φ r F v` holds in every
state `F` the run grows into, for every assignment `v` of the committed vectors under which `F`'s
constraints hold. Values are always read in that final state `F`, so they never need carrying
from one state to the next.

`F` is also assumed to read each expression only from earlier ones (`ReadsEarlier`). The kernel
checks this once on a finished chip (`Chip.WellFormed`), so specifications need no hypotheses
that the vectors they are given exist.

Specifications compose: `Spec.bind` for one program after another, `Spec.ofFnM` for a vector of
programs and `Spec.foldlM` for a program run over a list. A chip's proof is a chain of these.
-/

namespace Arithmetization

open Builder

/-! ## States -/

/-- The counters of `s` are the lengths of its lists. -/
def BuildState.WF (s : BuildState) : Prop :=
  s.numExpressions = s.expressions.length ∧ s.numCommitted = s.committed.length

/-- The bits of each expression of `s` on committed vectors `v`, by position. -/
def BuildState.val (s : BuildState) (v : Nat → Bits) : Nat → Bits := valueRev v s.expressions

/-- The `w`-bit word of vector `x` in `s`, on committed vectors `v`. -/
abbrev BuildState.word (s : BuildState) (v : Nat → Bits) (w : Nat) (x : Vec) : BitVec w :=
  toWord w (s.val v x.expr)

/-- Vector `x` of `s` is the input `name`: a committed vector the inputs name. -/
def BuildState.Input (s : BuildState) (v : Nat → Bits) (name : String) (x : Vec) : Prop :=
  ∃ id, ⟨name, id⟩ ∈ s.inputs ∧ s.val v x.expr = v id

/-- The output `name` of `s` is a committed vector equal to vector `x` below its width. -/
def BuildState.Output (s : BuildState) (v : Nat → Bits) (name : String) (x : Vec) : Prop :=
  ∃ id, ⟨name, id⟩ ∈ s.outputs ∧ ∀ i < x.width, v id i = s.val v x.expr i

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

theorem holds_finish (s : BuildState) (v : Nat → Bits) : s.finish.Holds v ↔ s.Sat v := by
  simp [Chip.Holds, BuildState.finish, BuildState.Sat, BuildState.val, value]

/-- A finished state whose chip is well formed reads only earlier positions. -/
theorem readsEarlier_of_wellFormed (s : BuildState) (h : s.finish.WellFormed = true) :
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
  simp only [Chip.WellFormed, BuildState.finish, Bool.and_eq_true] at h
  simpa using reads _ 0 h.1.1 j e hat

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
  | rotateRight x _ | shiftLeft x _ | broadcast x | slice x _ =>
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

/-- A specification of chip program `prog` (see `Logic.Spec`): its result `r` satisfies `P r`, a
fact about the result alone such as its width, and `φ r F v` holds in every state `F` the run
grows into that reads only earlier positions and whose constraints hold on `v`. -/
abbrev Spec {α : Type} (prog : BuilderM α) (P : α → Prop)
    (φ : α → BuildState → (Nat → Bits) → Prop) : Prop :=
  chipLogic.Spec (fun _ => True) prog (fun _ r _ => P r) φ

namespace Spec

variable {α β γ : Type}

/-- A specification from a proof about one run: it grows the state, its result satisfies `P`,
and `φ` holds in every state it grows into that reads only earlier positions and holds. -/
theorem ofRun {prog : BuilderM α} {P : α → Prop} {φ : α → BuildState → (Nat → Bits) → Prop}
    (h : ∀ s : BuildState, s.WF → Grows s (prog.run s).2 ∧ P (prog.run s).1 ∧
      ∀ F v, Grows (prog.run s).2 F → F.ReadsEarlier → F.Sat v → φ (prog.run s).1 F v) :
    Spec prog P φ := fun s hs _ =>
  let ⟨g, p, sem⟩ := h s hs
  ⟨g.wf hs, g, p, fun F v hG ⟨hR, hS⟩ => sem F v hG hR hS⟩

theorem pure {a : α} {P : α → Prop} {φ : α → BuildState → (Nat → Bits) → Prop} (hP : P a)
    (hφ : ∀ F v, φ a F v) : Spec (Pure.pure a) P φ :=
  Logic.mono (Logic.pure a) (fun _ h => h) (fun _ _ _ _ _ ⟨h, _⟩ => h ▸ hP)
    (fun _ _ F v _ _ _ h => h ▸ hφ F v)

/-- Returning `a` gives `a`, and says nothing about values. -/
theorem pure_eq (a : α) : Spec (Pure.pure a) (· = a) (fun _ _ _ => True) :=
  pure rfl fun _ _ => trivial

/-- Weaken what a specification says. -/
theorem mono {prog : BuilderM α} {P P' : α → Prop} {φ φ' : α → BuildState → (Nat → Bits) → Prop}
    (h : Spec prog P φ) (hP : ∀ r, P r → P' r) (hφ : ∀ r F v, P r → φ r F v → φ' r F v) :
    Spec prog P' φ' :=
  Logic.mono h (fun _ h => h) (fun _ _ _ _ _ h => hP _ h)
    (fun _ _ F v _ hr _ h => hφ _ F v hr h)

/-- One program after another: the second may rely on the first's result facts, and the
values of both hold at the end. -/
theorem bind {x : BuilderM α} {f : α → BuilderM β} {P : α → Prop}
    {φ : α → BuildState → (Nat → Bits) → Prop} {Q : α → β → Prop}
    {ψ : α → β → BuildState → (Nat → Bits) → Prop}
    (hx : Spec x P φ) (hf : ∀ a, P a → Spec (f a) (Q a) (ψ a)) :
    Spec (x >>= f) (fun b => ∃ a, P a ∧ Q a b)
      (fun b F v => ∃ a, P a ∧ Q a b ∧ φ a F v ∧ ψ a b F v) := by
  refine Logic.mono (Logic.bindP P hx (fun _ _ _ _ h => h) fun a ha =>
    Logic.mono (φ' := fun b F v => Q a b ∧ ψ a b F v) (hf a ha) (fun _ _ => trivial)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ hQ _ h => ⟨hQ, h⟩)) (fun _ h => h) ?_ ?_
  · rintro s b u - - ⟨a, t, ha, hb⟩; exact ⟨a, ha, hb⟩
  · rintro s b F v - - - ⟨a, ha, hφ, hQ, hψ⟩; exact ⟨a, ha, hQ, hφ, hψ⟩

/-- A vector of programs, run in order. -/
theorem ofFnM {n : Nat} {f : Fin n → BuilderM α} {P : Fin n → α → Prop}
    {φ : Fin n → α → BuildState → (Nat → Bits) → Prop} (h : ∀ i, Spec (f i) (P i) (φ i)) :
    Spec (Builder.ofFnM n f) (fun r => ∀ i, P i r[i]) (fun r F v => ∀ i, φ i r[i] F v) := by
  induction n with
  | zero => exact pure (fun i => i.elim0) (fun _ _ i => i.elim0)
  | succ n ih =>
    refine mono (bind (ih (fun i => h i.castSucc)) fun first _ =>
      bind (h (Fin.last n)) fun last _ => pure_eq (first.push last)) ?_ ?_
    · rintro r ⟨first, hfirst, last, hlast, rfl⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hlast
      · simpa using hfirst j
    · rintro r F v - ⟨first, hfirst, -, sfirst, last, hlast, rfl, slast, -⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using slast
      · simpa using sfirst j

/-- A program run over a list, from an initial result: if each step keeps the invariant `I` and
moves the meaning `μ` of its result by `step`, the whole run moves it by `step` over the list. -/
theorem foldlM {δ : Type} {f : β → γ → BuilderM β} (I : β → Prop)
    (μ : β → BuildState → (Nat → Bits) → δ) (step : BuildState → (Nat → Bits) → δ → γ → δ)
    (h : ∀ acc x, I acc → Spec (f acc x) I (fun r F v => μ r F v = step F v (μ acc F v) x)) :
    ∀ (xs : List γ) (init : β), I init →
      Spec (xs.foldlM f init) I (fun r F v => μ r F v = xs.foldl (step F v) (μ init F v)) :=
  fun xs init hI => Logic.mono (Logic.foldlM (fun _ => True) I xs μ step
    (fun acc x _ hacc => Logic.mono (h acc x hacc) (fun _ _ => trivial)
      (fun _ _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ _ _ _ _ _ h => h)) init hI)
    (fun _ h => h) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ _ _ _ h => h)

end Spec

/-! ## Primitive operations -/

section Primitives

theorem run_addExpression (op : Op) (width : Nat) (s : BuildState) :
    (addExpression op width).run s =
      (⟨s.numExpressions, width⟩,
       { s with expressions := ⟨width, op⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1 }) := rfl

/-- A new expression is its operation on the values before it. -/
theorem addExpression_spec (op : Op) (w : Nat) :
    Spec (addExpression op w) (fun r => r.width = w)
      (fun r F v => F.val v r.expr = op.eval v (F.val v) w) := by
  refine Spec.ofRun fun s hs => ?_
  rw [run_addExpression]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], h.2⟩⟩, rfl,
    fun F v hG hR _ => ?_⟩
  exact val_at hR (at_block (ys := [⟨w, op⟩]) hs rfl hG (k := 0) (by simp))

theorem xor_spec (a b : Vec) :
    Spec (xor a b) (fun r => r.width = a.width)
      (fun r F v => F.val v r.expr = fun i => F.val v a.expr i ^^ F.val v b.expr i) :=
  addExpression_spec _ _

theorem rotateRight_spec (a : Vec) (n : Nat) :
    Spec (rotateRight a n) (fun r => r.width = a.width)
      (fun r F v => F.val v r.expr = fun i => F.val v a.expr ((i + n) % a.width)) :=
  addExpression_spec _ _

theorem constant_spec (w c : Nat) :
    Spec (constant w c) (fun r => r.width = w)
      (fun r F v => F.val v r.expr = fun i => c.testBit i) :=
  addExpression_spec _ _

theorem broadcast_spec (a : Vec) (w : Nat) :
    Spec (broadcast a w) (fun r => r.width = w)
      (fun r F v => F.val v r.expr = fun _ => F.val v a.expr 0) :=
  addExpression_spec _ _

theorem run_addCommitted (w : Nat) (s : BuildState) :
    (addCommitted w).run s =
      (⟨s.numExpressions, w⟩,
       { s with expressions := ⟨w, .committed s.numCommitted⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1,
                committed := w :: s.committed,
                numCommitted := s.numCommitted + 1 }) := rfl

/-- A new committed vector has width `w`; what it holds is up to the constraints. -/
theorem addCommitted_spec (w : Nat) :
    Spec (addCommitted w) (fun r => r.width = w) (fun _ _ _ => True) := by
  refine Spec.ofRun fun s _ => ?_
  rw [run_addCommitted]
  exact ⟨⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩,
    rfl, fun _ _ _ _ _ => trivial⟩

theorem run_input (name : String) (w : Nat) (s : BuildState) :
    (input name w).run s =
      (⟨s.numExpressions, w⟩,
       { s with expressions := ⟨w, .committed s.numCommitted⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1,
                committed := w :: s.committed,
                numCommitted := s.numCommitted + 1,
                inputs := ⟨name, s.numCommitted⟩ :: s.inputs }) := rfl

/-- A committed vector, input `name`, is the committed vector the inputs name. -/
theorem input_spec (name : String) (w : Nat) :
    Spec (input name w) (fun r => r.width = w)
      (fun r F v => F.Input v name r) := by
  refine Spec.ofRun fun s hs => ?_
  rw [run_input]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩,
    fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩, rfl, fun F v hG hR _ => ?_⟩
  refine ⟨s.numCommitted, ?_, ?_⟩
  · obtain ⟨-, -, ⟨zs, hz⟩, -, -⟩ := hG
    simp [hz]
  · exact val_at hR (at_block (ys := [⟨w, .committed s.numCommitted⟩]) hs rfl hG (k := 0)
      (by simp))

/-- `n` inputs named `name_0` onward. -/
theorem inputs_spec (name : String) (n w : Nat) :
    Spec (inputs name n w) (fun (r : Vector Vec n) => ∀ i : Fin n, r[i].width = w)
      (fun r F v => ∀ i : Fin n, F.Input v (name ++ "_" ++ toString i.val) r[i]) :=
  Spec.ofFnM fun _ => input_spec _ w

theorem run_and (x y : Vec) (s : BuildState) :
    (and x y).run s =
      (⟨s.numExpressions, x.width⟩,
       { s with expressions := ⟨x.width, .committed s.numCommitted⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1,
                committed := x.width :: s.committed,
                numCommitted := s.numCommitted + 1,
                constraints := ⟨x.expr, y.expr, s.numExpressions, x.width⟩ :: s.constraints }) :=
  rfl

/-- `and x y` commits a vector that the constraint makes `x ∧ y` bit by bit. -/
theorem and_spec (x y : Vec) :
    Spec (and x y) (fun r => r.width = x.width)
      (fun r F v => ∀ i < x.width, F.val v r.expr i = (F.val v x.expr i && F.val v y.expr i)) := by
  refine Spec.ofRun fun s hs => ?_
  rw [run_and]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
    fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩, rfl, fun F v hG _ hS i hi => ?_⟩
  obtain ⟨-, ⟨ys, hy⟩, -, -, -⟩ := hG
  exact (hS ⟨x.expr, y.expr, s.numExpressions, x.width⟩ (by rw [hy]; simp) i hi).symm

theorem run_assertZero (d : Vec) (s : BuildState) :
    (assertZero d).run s =
      ((), { s with
        expressions := ⟨d.width, .constant 0⟩ :: ⟨d.width, .constant (2 ^ d.width - 1)⟩ ::
          s.expressions
        numExpressions := s.numExpressions + 2
        constraints := ⟨d.expr, s.numExpressions, s.numExpressions + 1, d.width⟩ ::
          s.constraints }) := rfl

/-- `assertZero d` makes every bit of `d` below its width zero. -/
theorem assertZero_spec (d : Vec) :
    Spec (assertZero d) (fun _ => True)
      (fun _ F v => ∀ i < d.width, F.val v d.expr i = false) := by
  refine Spec.ofRun fun s hs => ?_
  rw [run_assertZero]
  refine ⟨⟨⟨[_, _], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
    fun h => ⟨by simp [h.1], h.2⟩⟩, trivial, fun F v hG hR hS i hi => ?_⟩
  have hat := fun k (hk : k < 2) =>
    at_block (ys := [⟨d.width, .constant 0⟩, ⟨d.width, .constant (2 ^ d.width - 1)⟩]) hs rfl hG
      (k := k) (by simpa using hk)
  have v₀ := val_at (v := v) hR (hat 0 (by omega))
  have v₁ := val_at (v := v) hR (hat 1 (by omega))
  obtain ⟨-, ⟨ys, hy⟩, -, -, -⟩ := hG
  have row := hS ⟨d.expr, s.numExpressions, s.numExpressions + 1, d.width⟩ (by rw [hy]; simp) i hi
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero, Op.eval] at v₀ v₁ row
  rw [v₀, v₁] at row
  simpa [Nat.testBit_two_pow_sub_one, hi] using row

theorem run_output_committed (name : String) (value : Vec) (s : BuildState) {id : Nat}
    (h : committedId? s value = some id) :
    (output name value).run s = ((), { s with outputs := ⟨name, id⟩ :: s.outputs }) := by
  show (match committedId? s value with
    | some id => _ | none => _ : BuilderM Unit).run s = _
  rw [h]; rfl

theorem run_output_new (name : String) (value : Vec) (s : BuildState)
    (h : committedId? s value = none) :
    (output name value).run s =
      ((), { s with
        expressions := ⟨value.width, .constant 0⟩ ::
          ⟨value.width, .constant (2 ^ value.width - 1)⟩ ::
          ⟨value.width, .xor s.numExpressions value.expr⟩ ::
          ⟨value.width, .committed s.numCommitted⟩ :: s.expressions
        numExpressions := s.numExpressions + 4
        committed := value.width :: s.committed
        numCommitted := s.numCommitted + 1
        constraints := ⟨s.numExpressions + 1, s.numExpressions + 2, s.numExpressions + 3,
          value.width⟩ :: s.constraints
        outputs := ⟨name, s.numCommitted⟩ :: s.outputs }) := by
  show (match committedId? s value with
    | some id => _ | none => _ : BuilderM Unit).run s = _
  rw [h]; rfl

/-- `output name value` names a committed vector equal to `value` below its width. -/
theorem output_spec (name : String) (value : Vec) :
    Spec (output name value) (fun _ => True) (fun _ F v => F.Output v name value) := by
  refine Spec.ofRun fun s hs => ?_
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
    refine ⟨⟨⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩, fun h => h⟩, trivial,
      fun F v hG hR _ => ⟨id, ?_, fun i _ => ?_⟩⟩
    · obtain ⟨-, -, -, ⟨zs, hz⟩, -⟩ := hG
      simp [hz]
    · rw [val_at hR (at_of_grows hG he), hop]; rfl
  | none =>
    -- Commit `value`, and constrain the committed vector XOR it to zero.
    rw [run_output_new name value s hc]
    refine ⟨⟨⟨[_, _, _, _], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩,
      fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩, trivial,
      fun F v hG hR hS => ⟨s.numCommitted, ?_, fun i hi => ?_⟩⟩
    · obtain ⟨-, -, -, ⟨zs, hz⟩, -⟩ := hG
      simp [hz]
    have hat := fun k (hk : k < 4) =>
      at_block (ys := [⟨value.width, .constant 0⟩,
        ⟨value.width, .constant (2 ^ value.width - 1)⟩,
        ⟨value.width, .xor s.numExpressions value.expr⟩,
        ⟨value.width, .committed s.numCommitted⟩]) hs rfl hG (k := k) (by simpa using hk)
    have v₀ := val_at (v := v) hR (hat 0 (by omega))
    have v₁ := val_at (v := v) hR (hat 1 (by omega))
    have v₂ := val_at (v := v) hR (hat 2 (by omega))
    have v₃ := val_at (v := v) hR (hat 3 (by omega))
    obtain ⟨-, ⟨ys, hy⟩, -, -, -⟩ := hG
    have row := hS ⟨s.numExpressions + 1, s.numExpressions + 2, s.numExpressions + 3,
      value.width⟩ (by rw [hy]; simp) i hi
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero, Op.eval] at v₀ v₁ v₂ v₃ row
    rw [v₁, v₂, v₃, v₀] at row
    simp only [Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true,
      Nat.zero_testBit] at row
    cases h : v s.numCommitted i <;> cases h' : F.val v value.expr i <;> simp_all

end Primitives

/-! ## Addition -/

theorem run_pushAdditionRows (x y sum : Vec) (s : BuildState) :
    (pushAdditionRows x y sum).run s =
      ((⟨s.numExpressions, x.width⟩, ⟨s.numExpressions + 2, y.width⟩),
       { s with
         expressions :=
           [⟨x.width, .xor (s.numExpressions + 5) (s.numExpressions + 7)⟩,
            ⟨x.width, .rotateRight (s.numExpressions + 6) 1⟩,
            ⟨x.width, .shiftLeft x.expr 1⟩,
            ⟨x.width, .rotateRight (s.numExpressions + 1) 1⟩,
            ⟨y.width, .rotateRight (s.numExpressions + 3) 1⟩,
            ⟨y.width, .shiftLeft (s.numExpressions + 2) 1⟩,
            ⟨y.width, .xor y.expr sum.expr⟩,
            ⟨x.width, .xor s.numExpressions sum.expr⟩,
            ⟨x.width, .xor x.expr y.expr⟩] ++ s.expressions
         numExpressions := s.numExpressions + 9
         constraints := ⟨s.numExpressions, s.numExpressions + 4, s.numExpressions + 8,
           x.width⟩ :: s.constraints }) := rfl

/-- If the addition rows of `sum = x + y` hold, `sum` is the sum. -/
theorem pushAdditionRows_spec (x y sum : Vec) (w : Nat) (hx : x.width = w) (hy : y.width = w)
    (hw : 2 ≤ w) :
    Spec (pushAdditionRows x y sum) (fun _ => True)
      (fun _ F v => ∀ i < w, F.val v sum.expr i =
        (F.word v w x + F.word v w y).getLsbD i) := by
  refine Spec.ofRun fun s hs => ?_
  rw [run_pushAdditionRows]
  refine ⟨⟨⟨_, rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], h.2⟩⟩, trivial,
    fun F v hG hR hS => ?_⟩
  subst hx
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
  have rows := hS ⟨s.numExpressions, s.numExpressions + 4, s.numExpressions + 8, x.width⟩
    (by rw [hys]; simp)
  have hrows : AdditionRows x.width (F.val v x.expr) (F.val v y.expr) (F.val v sum.expr) := by
    intro i hi
    have r := rows i hi
    simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, hy] at r
    by_cases htop : i < x.width - 1
    · have hm : (i + 1) % x.width = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm, htop, ite_true, Nat.le_add_left, Nat.add_sub_cancel] at r ⊢
      simpa [Bool.xor_assoc] using r
    · have hm : (i + 1) % x.width = 0 := by
        rw [show i + 1 = x.width from by omega, Nat.mod_self]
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

/-- In a well-formed finished state, input `name` is the chip's input of that name. -/
theorem BuildState.Input.val_eq {s : BuildState} {v : Nat → Bits} {name : String} {x : Vec}
    (h : s.Input v name x) (hwf : s.finish.WellFormed = true) :
    s.val v x.expr = v (s.finish.input name) := by
  obtain ⟨id, hmem, hval⟩ := h
  simp only [Chip.WellFormed, Bool.and_eq_true] at hwf
  rw [hval, Chip.input, NamedVector.lookup_of_mem (of_decide_eq_true hwf.1.2)
    (by simpa [BuildState.finish] using hmem)]

/-- In a well-formed finished state, output `name` is the chip's output of that name. -/
theorem BuildState.Output.val_eq {s : BuildState} {v : Nat → Bits} {name : String} {x : Vec}
    (h : s.Output v name x) (hwf : s.finish.WellFormed = true) :
    ∀ i < x.width, v (s.finish.output name) i = s.val v x.expr i := by
  obtain ⟨id, hmem, hval⟩ := h
  simp only [Chip.WellFormed, Bool.and_eq_true] at hwf
  rw [Chip.output, NamedVector.lookup_of_mem (of_decide_eq_true hwf.2)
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

theorem toWord_of_bits {w : Nat} {f : Bits} {x : BitVec w} (h : ∀ i < w, f i = x.getLsbD i) :
    toWord w f = x :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, h i hi]

theorem toWord_and (w : Nat) (f g : Bits) :
    toWord w (fun i => f i && g i) = toWord w f &&& toWord w g :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]

theorem toWord_ofNat (w c : Nat) : toWord w (fun i => c.testBit i) = BitVec.ofNat w c :=
  BitVec.eq_of_getLsbD_eq fun i _ => by rw [getLsbD_toWord, BitVec.getLsbD_ofNat]

/-! ## Additions -/

/-- `wrappingAdd x y` is `x + y` modulo `2 ^ w`. -/
theorem wrappingAdd_spec (x y : Vec) (w : Nat) (hx : x.width = w) (hy : y.width = w)
    (hw : 2 ≤ w) :
    Spec (wrappingAdd x y) (fun r => r.width = w)
      (fun r F v => F.word v w r = F.word v w x + F.word v w y) := by
  refine Spec.mono (Spec.bind (addCommitted_spec x.width) fun sum _ =>
    Spec.bind (pushAdditionRows_spec x y sum w hx hy hw) fun _ _ =>
      Spec.pure_eq sum) ?_ ?_
  · rintro r ⟨sum, hsum, -, -, rfl⟩; rw [hsum, hx]
  · rintro r F v - ⟨sum, -, -, -, -, -, rfl, hadd, -⟩
    exact toWord_of_bits hadd

/-- `wrappingAddXor x y mask` is `x + y` and `(x + y) ⊕ mask` modulo `2 ^ w`. -/
theorem wrappingAddXor_spec (x y mask : Vec) (w : Nat) (hx : x.width = w) (hy : y.width = w)
    (hw : 2 ≤ w) :
    Spec (wrappingAddXor x y mask) (fun r => r.1.width = w ∧ r.2.width = w)
      (fun r F v => F.word v w r.1 = F.word v w x + F.word v w y ∧
        F.word v w r.2 = (F.word v w x + F.word v w y) ^^^ F.word v w mask) := by
  refine Spec.mono (Spec.bind (addCommitted_spec x.width) fun stored _ =>
    Spec.bind (xor_spec stored mask) fun sum _ =>
      Spec.bind (pushAdditionRows_spec x y sum w hx hy hw) fun _ _ =>
        Spec.pure_eq (sum, stored)) ?_ ?_
  · rintro r ⟨stored, hstored, sum, hsum, -, -, rfl⟩
    exact ⟨by rw [hsum, hstored, hx], by rw [hstored, hx]⟩
  · rintro r F v - ⟨stored, -, -, -, sum, -, -, hsum, -, -, rfl, hadd, -⟩
    have e := toWord_of_bits (w := w) hadd
    refine ⟨e, ?_⟩
    -- The sum is the stored vector XOR the mask, so the stored vector is the sum XOR it.
    show toWord w (F.val v stored.expr) = _
    rw [← e, hsum, toWord_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end Arithmetization
