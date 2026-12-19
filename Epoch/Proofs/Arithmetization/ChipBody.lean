import Epoch.Arithmetization.ChipBody
import Epoch.Proofs.Arithmetization.Builder
import Epoch.Proofs.Arithmetization.Log

/-!
# Chip bodies, specified (study prototype)

`BodySpec`, the program logic of chip bodies: the logic of `Program.lean` over a body's state,
with an environment of the log as the assignment. A finished state holds in an environment when
the frame's rows hold on the vectors of the frame's call, the body's log holds, and each
materialized vector holds its value.

* `BodySpec.rows`: a chip builder program's `ChipSpec` is its specification as a body's line,
  read on the frame and the vectors of the frame's call. Every lemma about a leaf chip's
  operations is a lemma about a body's.
* `BodySpec.calls`: a circuit program's `Spec` is its specification as a body's line. Every
  lemma about a composite's operations is a lemma about a body's.
* `exportVector_spec`, `materialize_spec`: the value and the vector hold the same bits.

What runs a body shows that its finished state holds (`ChipTemplate.call_spec`).
-/

namespace Arithmetization

/-- The committed vectors of the frame, in environment `env`: those of the frame's call. -/
def ChipState.vectors (F : ChipState) (env : Env) : Nat → Bits :=
  fun id => env (.call F.frameCall id)

/-- `t` keeps the frame, the frame's call, the log and what was materialized of `s`, with new
parts after them. -/
structure ChipState.Grows (s t : ChipState) : Prop where
  frame        : Arithmetization.Grows s.frame t.frame
  frameCall    : t.frameCall = s.frameCall
  log          : ∃ entries, t.log = s.log ++ entries
  materialized : ∀ m ∈ s.materialized, m ∈ t.materialized

/-- Materialized vector `m` holds its value: the frame's vector, of the frame's call `k`, holds
the term's bits below the term's width. -/
def Materialized.Holds (env : Env) (k : Nat) (m : Materialized) : Prop :=
  ∀ row < m.term.width, env (.call k m.id) row = m.term.eval env row

/-- A body's states, as specifications see them: a finished state holds in `env` when its
frame reads only earlier positions, the frame's rows hold on the vectors of its call, the log
holds, and each materialized vector holds its value. -/
def bodyLogic : Logic ChipState Env where
  WF    := fun s => s.frame.WF
  Grows := ChipState.Grows
  refl  := fun s => ⟨Grows.refl _, rfl, ⟨[], by simp⟩, fun _ h => h⟩
  trans := fun h₁ h₂ => ⟨h₁.frame.trans h₂.frame, h₂.frameCall.trans h₁.frameCall, by
    obtain ⟨l₁, e₁⟩ := h₁.log
    obtain ⟨l₂, e₂⟩ := h₂.log
    exact ⟨l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc]⟩,
    fun m h => h₂.materialized m (h₁.materialized m h)⟩
  Holds := fun F env =>
    (F.frame.ReadsEarlier ∧ F.frame.Sat (F.vectors env)) ∧ Entry.HoldsAll env F.log ∧
      ∀ m ∈ F.materialized, m.Holds env F.frameCall

/-- A specification of chip body `prog` (see `Logic.Spec`): `φ r F env` holds of its result `r`
in every state `F` the run grows into and every environment `env` in which `F`'s frame and log
hold. -/
abbrev BodySpec {α : Type} (prog : ChipM α) (φ : α → ChipState → Env → Prop) : Prop :=
  bodyLogic.Spec (fun _ => True) prog (fun _ _ _ => True) φ

namespace BodySpec

variable {α β : Type}

/-- `Logic.step` for a chip body. -/
theorem step {x : ChipM α} {f : α → ChipM β} {φx : α → ChipState → Env → Prop}
    {s : ChipState} {R : β → ChipState → Prop} {Γ : List (ChipState → Env → Prop)}
    {φ : β → ChipState → Env → Prop} (hx : BodySpec x φx) (hs : s.frame.WF)
    (k : ∀ a t, t.frame.WF → bodyLogic.Post t R (φx a :: Γ) φ ((f a).run t)) :
    bodyLogic.Post s R Γ φ ((x >>= f).run s) :=
  Logic.step hx hs trivial fun a t w _ _ => k a t w

/-- `Logic.done` for a chip body. -/
theorem done {t : ChipState} {b : β} {Γ : List (ChipState → Env → Prop)}
    {φ : β → ChipState → Env → Prop} (hw : t.frame.WF)
    (hsem : ∀ F env, Logic.Assuming Γ F env (φ b F env)) :
    bodyLogic.Post t (fun _ _ => True) Γ φ ((Pure.pure b : ChipM β).run t) :=
  Logic.done hw trivial fun F env _ _ => hsem F env

/-- `Logic.last` for a chip body. -/
theorem last {x : ChipM α} {φx : α → ChipState → Env → Prop} {s : ChipState}
    {Γ : List (ChipState → Env → Prop)} {φ : α → ChipState → Env → Prop} (hx : BodySpec x φx)
    (hs : s.frame.WF) (k : ∀ a F env, Logic.Assuming (φx a :: Γ) F env (φ a F env)) :
    bodyLogic.Post s (fun _ _ => True) Γ φ (x.run s) :=
  Logic.last hx hs trivial fun a _ _ _ _ => ⟨trivial, fun F env _ _ => k a F env⟩

/-- A line that runs a chip builder program on the frame and makes its result into the line's
with `result`: what the program's specification gives on the frame, the line's specification may
assume. -/
theorem ofFrame {γ : Type} {prog : BuilderM γ} {φ : γ → BuildState → (Nat → Bits) → Prop}
    (h : ChipSpec prog φ) (result : ChipState → γ → α) {ψ : α → ChipState → Env → Prop}
    (hψ : ∀ s c F env, F.frameCall = s.frameCall → φ c F.frame (F.vectors env) →
      ψ (result s c) F env) :
    BodySpec (fun s =>
      let r := prog.run s.frame
      (result s r.1, { s with frame := r.2 })) ψ := by
  intro s hs _
  obtain ⟨wf, grows, -, sem⟩ := h s.frame hs trivial
  exact ⟨wf, ⟨grows, rfl, ⟨[], (List.append_nil _).symm⟩, fun _ h => h⟩, trivial, fun F env hG hH =>
    hψ s _ F env hG.frameCall (sem F.frame _ hG.frame hH.1)⟩

/-- **Rows in a body.** A chip builder program's specification is its specification as a line
of a body, on the frame and the vectors of the frame's call. -/
theorem rows {prog : BuilderM α} {φ : α → BuildState → (Nat → Bits) → Prop}
    (h : ChipSpec prog φ) :
    BodySpec (ChipM.rows prog) (fun a F env => φ a F.frame (F.vectors env)) :=
  ofFrame h (fun _ a => a) fun _ _ _ _ _ hφ => hφ

/-- **Calls in a body.** A circuit program's specification is its specification as a line of a
body. -/
theorem calls {prog : CircuitM α} {φ : α → Env → Prop} (h : Arithmetization.Spec prog φ) :
    BodySpec (ChipM.calls prog) (fun a _ env => φ a env) := by
  intro s hs _
  refine ⟨hs, ⟨Grows.refl _, rfl, ⟨_, rfl⟩, fun _ h => h⟩, trivial, fun F env hG hH => ?_⟩
  obtain ⟨rest, hrest⟩ := hG.log
  have hlog := hH.2.1
  rw [hrest] at hlog
  exact h s.counters env ((holdsAll_append env _ _).mp ((holdsAll_append env _ _).mp hlog).1).2

end BodySpec

/-! ## Between the frame and the log -/

section Primitives

open Builder

variable {w : Nat}

theorem run_committedVector_committed (value : Vec w) (s : BuildState) {id : Nat}
    (h : committedId? s value = some id) : (committedVector value).run s = (id, s) := by
  show (match committedId? s value with
    | some id => _ | none => _ : BuilderM Nat).run s = _
  rw [h]; rfl

theorem run_committedVector_new (value : Vec w) (s : BuildState)
    (h : committedId? s value = none) :
    (committedVector value).run s =
      (s.numCommitted, { s with
        expressions := ⟨w, .constant 0⟩ ::
          ⟨w, .constant (2 ^ w - 1)⟩ ::
          ⟨w, .xor s.numExpressions value.expr⟩ ::
          ⟨w, .committed s.numCommitted⟩ :: s.expressions
        numExpressions := s.numExpressions + 4
        committed := w :: s.committed
        numCommitted := s.numCommitted + 1
        sources := .expression value.expr :: s.sources
        constraints := ⟨s.numExpressions + 1, s.numExpressions + 2, s.numExpressions + 3,
          w⟩ :: s.constraints }) := by
  show (match committedId? s value with
    | some id => _ | none => _ : BuilderM Nat).run s = _
  rw [h]; rfl

/-- The committed vector of `value` equals `value` below its width. The proof is
`output_spec`'s, without the name. -/
theorem committedVector_spec (value : Vec w) :
    ChipSpec (committedVector value) (fun id F v => ∀ i < w, v id i = F.val v value.expr i) := by
  refine ChipSpec.ofRun fun s hs => ?_
  cases hc : committedId? s value with
  | some id =>
    obtain ⟨e, he, hop⟩ : ∃ e, s.At value.expr e ∧ e.op = .committed id := by
      unfold committedId? at hc
      revert hc
      cases h : s.expressions.reverse[value.expr]? with
      | none => simp
      | some e => cases hop : e.op <;> simp [BuildState.At, h, hop]
    rw [run_committedVector_committed value s hc]
    refine ⟨Grows.refl _, fun F v hG hR _ i _ => ?_⟩
    rw [val_at hR (at_of_grows hG he), hop]; rfl
  | none =>
    rw [run_committedVector_new value s hc]
    refine ⟨⟨⟨[_, _, _, _], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
      fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩, fun F v hG hR hS i hi => ?_⟩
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

theorem run_freeVector (w : Nat) (s : BuildState) :
    (freeVector w).run s =
      ((⟨s.numExpressions⟩, s.numCommitted),
       { s with expressions := ⟨w, .committed s.numCommitted⟩ :: s.expressions,
                numExpressions := s.numExpressions + 1,
                committed := w :: s.committed,
                numCommitted := s.numCommitted + 1,
                sources := .input :: s.sources }) := rfl

/-- A free vector is the committed vector of its id. -/
theorem freeVector_spec (w : Nat) :
    ChipSpec (freeVector w) (fun r F v => F.val v r.1.expr = v r.2) := by
  refine ChipSpec.ofRun fun s hs => ?_
  rw [run_freeVector]
  refine ⟨⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
    fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩, fun F v hG hR _ => ?_⟩
  exact val_at hR (at_block (ys := [⟨w, .committed s.numCommitted⟩]) hs rfl hG (k := 0)
    (by simp))

/-- **Exporting a vector.** The value holds the vector's bits. -/
theorem exportVector_spec (x : Vec w) :
    BodySpec (exportVector x) (fun value F env =>
      ∀ i < w, value.term.eval env i = F.frame.val (F.vectors env) x.expr i) :=
  BodySpec.ofFrame (committedVector_spec x)
    (fun s id => Value.whole w (.call s.frameCall id))
    fun s id F env hcall h i hi => by
      rw [Value.eval_whole env w _ hi, ← hcall]
      exact h i hi

/-- **Materializing a value.** The vector holds the value's bits. -/
theorem materialize_spec (value : Value w) :
    BodySpec (materialize value) (fun x F env =>
      ∀ i < w, F.frame.val (F.vectors env) x.expr i = value.term.eval env i) := by
  intro s hs _
  obtain ⟨wf, grows, -, sem⟩ := freeVector_spec w s.frame hs trivial
  refine ⟨wf, ⟨grows, rfl, ⟨[], (List.append_nil _).symm⟩,
    fun m h => List.mem_cons_of_mem _ h⟩, trivial, fun F env hG hH i hi => ?_⟩
  have hfree := sem F.frame (F.vectors env) hG.frame hH.1
  have hheld := hH.2.2 _ (hG.materialized _ List.mem_cons_self) i
    (by rw [value.width_eq]; exact hi)
  exact (congrFun hfree i).trans hheld

end Primitives

end Arithmetization
