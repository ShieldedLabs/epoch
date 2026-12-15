/-!
# Specifications of builder programs

The chip builder and the statement builder are both programs over a state that only grows: each
operation puts new parts after the ones there are, and keeps those. What a program builds can
then be read in any state it grows into, and specifications compose.

A `Logic` names a builder's states: which are well formed, how one grows into another, and when a
finished state holds on an assignment `ε`. `L.Spec pre prog R φ` says: run from a well-formed
state meeting `pre`, `prog` ends in a well-formed state that grows from it, `R` relates its start
state, result and end state, and `φ` holds of the result in every state the run grows into that
holds on an assignment. `R` carries what depends on the start, such as which inputs a program
adds; `φ` what the result means.

The steps and the combinators (`mono`, `foldlM` over a list, `ofFnM` over a vector) are proved
here once, for both builders.

A program's proof walks the program: `Spec.intro`, then one `step` for each part with a
specification, then `done` (or `last`). Each step names its result and end state, and adds its
part's fact to a list; the end receives every fact, in program order, in the state where they are
all read, as a verification-condition generator would give them. Adding a line to a program adds
one step to its proof and one name to that list, and changes nothing else.
-/

namespace Arithmetization

/-- A builder's states, as specifications see them. -/
structure Logic (σ ε : Type) where
  WF    : σ → Prop
  Grows : σ → σ → Prop
  refl  : ∀ s, Grows s s
  trans : ∀ {s t u}, Grows s t → Grows t u → Grows s u
  Holds : σ → ε → Prop

namespace Logic

variable {σ ε α β γ δ : Type} (L : Logic σ ε)

/-- A specification of `prog`. -/
def Spec (pre : σ → Prop) (prog : StateM σ α) (R : σ → α → σ → Prop) (φ : α → σ → ε → Prop) :
    Prop :=
  ∀ s, L.WF s → pre s →
    L.WF (prog.run s).2 ∧ L.Grows s (prog.run s).2 ∧ R s (prog.run s).1 (prog.run s).2 ∧
      ∀ F e, L.Grows (prog.run s).2 F → L.Holds F e → φ (prog.run s).1 F e

/-- `P`, assuming each of the facts `Γ` at state `F` and assignment `e`. `Γ` lists the facts
latest first, as the steps of a proof put them on; unfolding moves each into the conclusion, so
they are assumed in program order, and each unfolding is one step on a list literal. -/
def Assuming : List (σ → ε → Prop) → σ → ε → Prop → Prop
  | [], _, _, P => P
  | φ :: Γ, F, e, P => Assuming Γ F e (φ F e → P)

/-- What a program's proof shows of its run `p` from `s`: the end state is well formed, grows
from `s`, and with the result satisfies `R`; and in every state `F` it grows into that holds on
an assignment `e`, `φ` of the result holds, assuming the facts `Γ` of the steps proved so far. -/
def Post (s : σ) (R : α → σ → Prop) (Γ : List (σ → ε → Prop)) (φ : α → σ → ε → Prop)
    (p : α × σ) : Prop :=
  L.WF p.2 ∧ L.Grows s p.2 ∧ R p.1 p.2 ∧
    ∀ F e, L.Grows p.2 F → L.Holds F e → Assuming Γ F e (φ p.1 F e)

variable {L}

theorem assuming_mono {F : σ} {e : ε} :
    ∀ {Γ : List (σ → ε → Prop)} {P Q : Prop}, (P → Q) → Assuming Γ F e P → Assuming Γ F e Q
  | [], _, _, h => h
  | φ :: _, P, Q, h =>
    assuming_mono (P := φ F e → P) (Q := φ F e → Q) fun hP hφ => h (hP hφ)

/-- **A program's proof starts here**: a specification is a proof of `Post`, with no facts yet,
from each well-formed start meeting `pre`. -/
theorem Spec.intro {pre : σ → Prop} {prog : StateM σ α} {R : σ → α → σ → Prop}
    {φ : α → σ → ε → Prop} (h : ∀ s, L.WF s → pre s → L.Post s (R s) [] φ (prog.run s)) :
    L.Spec pre prog R φ :=
  fun s hs hp => let ⟨w, g, r, m⟩ := h s hs hp; ⟨w, g, r, m⟩

/-- **One step of a program's proof**, for a program `x >>= f` whose first part `x` has a
specification: for its result `a` and end state `t`, well formed, grown from `s` and related to
it by `x`'s `R`, prove the rest, with `x`'s fact about `a` added to the facts. Each step names its
result, so adding a step to a program adds one step to its proof and changes no other. -/
theorem step {pre : σ → Prop} {x : StateM σ α} {f : α → StateM σ β} {Rx : σ → α → σ → Prop}
    {φx : α → σ → ε → Prop} {s : σ} {R : β → σ → Prop} {Γ : List (σ → ε → Prop)}
    {φ : β → σ → ε → Prop} (hx : L.Spec pre x Rx φx) (hs : L.WF s) (hp : pre s)
    (k : ∀ a t, L.WF t → L.Grows s t → Rx s a t → L.Post t R (φx a :: Γ) φ ((f a).run t)) :
    L.Post s R Γ φ ((x >>= f).run s) := by
  obtain ⟨w₁, g₁, r₁, m₁⟩ := hx s hs hp
  obtain ⟨w₂, g₂, r₂, m₂⟩ := k _ _ w₁ g₁ r₁
  exact ⟨w₂, L.trans g₁ g₂, r₂, fun F e hG hH =>
    assuming_mono (fun h => h (m₁ F e (L.trans g₂ hG) hH)) (m₂ F e hG hH)⟩

/-- **A program's proof ends here**, at `pure b`: the end state is well formed and satisfies `R`
with `b`, and `φ` of `b` holds in every later state, assuming the facts of the steps. -/
theorem done {t : σ} {b : β} {R : β → σ → Prop} {Γ : List (σ → ε → Prop)}
    {φ : β → σ → ε → Prop} (hw : L.WF t) (hr : R b t)
    (hsem : ∀ F e, L.Grows t F → L.Holds F e → Assuming Γ F e (φ b F e)) :
    L.Post t R Γ φ ((Pure.pure b : StateM σ β).run t) :=
  ⟨hw, L.refl t, hr, hsem⟩

/-- **A program's proof ends here**, at a last part `x` with a specification: as `step`, then
`done`. -/
theorem last {pre : σ → Prop} {x : StateM σ α} {Rx : σ → α → σ → Prop} {φx : α → σ → ε → Prop}
    {s : σ} {R : α → σ → Prop} {Γ : List (σ → ε → Prop)} {φ : α → σ → ε → Prop}
    (hx : L.Spec pre x Rx φx) (hs : L.WF s) (hp : pre s)
    (k : ∀ a t, L.WF t → L.Grows s t → Rx s a t → R a t ∧
      ∀ F e, L.Grows t F → L.Holds F e → Assuming (φx a :: Γ) F e (φ a F e)) :
    L.Post s R Γ φ (x.run s) := by
  obtain ⟨w₁, g₁, r₁, m₁⟩ := hx s hs hp
  obtain ⟨r₂, m₂⟩ := k _ _ w₁ g₁ r₁
  exact ⟨w₁, g₁, r₂, fun F e hG hH => assuming_mono (fun h => h (m₁ F e hG hH)) (m₂ F e hG hH)⟩

/-- Ask less of the start, and say less of the run. -/
theorem mono {pre pre' : σ → Prop} {prog : StateM σ α} {R R' : σ → α → σ → Prop}
    {φ φ' : α → σ → ε → Prop} (h : L.Spec pre prog R φ) (hpre : ∀ s, pre' s → pre s)
    (hR : ∀ s r t, pre' s → L.Grows s t → R s r t → R' s r t)
    (hφ : ∀ s r F e, pre' s → R s r (prog.run s).2 → r = (prog.run s).1 → φ r F e → φ' r F e) :
    L.Spec pre' prog R' φ' := fun s hs hp =>
  let ⟨w, g, rel, sem⟩ := h s hs (hpre s hp)
  ⟨w, g, hR _ _ _ hp g rel, fun F e hG hH => hφ s _ F e hp rel rfl (sem F e hG hH)⟩

/-- A program run over a list, from an initial result, with invariant `I i` of the state before
step `i`: if step `i` moves the meaning `μ` of its result by `next`, from `I i` to `I (i + 1)`,
the run moves it by `next` over the list, from `I 0` to `I xs.length`. The invariant depends on
the step, so a loop can add to the statement as it goes, such as public values; a loop that
keeps the state's shape passes `fun _ => I`. -/
theorem foldlM {f : β → γ → StateM σ β} (I : Nat → σ → Prop) (xs : List γ) (μ : β → σ → ε → δ)
    (next : σ → ε → δ → γ → δ)
    (h : ∀ acc i (hi : i < xs.length), L.Spec (I i) (f acc xs[i]) (fun _ _ t => I (i + 1) t)
      (fun r F e => μ r F e = next F e (μ acc F e) xs[i])) :
    ∀ init, L.Spec (I 0) (xs.foldlM f init) (fun _ _ t => I xs.length t)
      (fun r F e => μ r F e = xs.foldl (next F e) (μ init F e)) := by
  induction xs generalizing I with
  | nil => exact fun init => Spec.intro fun s wf hI => done wf hI fun _ _ _ _ => rfl
  | cons x xs ih =>
    intro init
    refine Spec.intro fun s wf hI => ?_
    rw [List.foldlM_cons]
    refine Logic.step (h init 0 (by simp)) wf hI fun acc t wf _ hI => ?_
    refine Logic.last (ih (fun i => I (i + 1))
      (fun acc i hi => h acc (i + 1) (by simpa using hi)) acc) wf hI
      fun r t wf _ hI => ⟨hI, fun F e _ _ e₁ e₂ => ?_⟩
    rw [e₂, e₁, List.foldl_cons]
    rfl

/-- A vector of programs, run in order, each with its own specification, with invariant `I i`
of the state before program `i`: from `I 0` to `I n`. As in `foldlM`, a program that keeps the
state's shape passes `fun _ => I`. -/
theorem ofFnM {n : Nat} {f : Fin n → StateM σ α} (I : Nat → σ → Prop)
    {φ : Fin n → α → σ → ε → Prop}
    (h : ∀ i : Fin n, L.Spec (I i) (f i) (fun _ _ t => I (i + 1) t) (φ i)) :
    L.Spec (I 0) (Vector.ofFnM f) (fun _ _ t => I n t) (fun r F e => ∀ i, φ i r[i] F e) := by
  induction n with
  | zero =>
    refine Spec.intro fun s wf hI => ?_
    rw [Vector.ofFnM_zero]
    exact done wf hI fun _ _ _ _ i => i.elim0
  | succ n ih =>
    refine Spec.intro fun s wf hI => ?_
    rw [Vector.ofFnM_succ]
    refine Logic.step (ih fun i => h i.castSucc) wf hI fun first t wf _ hI => ?_
    refine Logic.step (h (Fin.last n)) wf hI fun last t wf _ hI => ?_
    refine done wf hI fun _ _ _ _ hfirst hlast i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hlast
    · simpa using hfirst j

/-- Introduce, at the end of a program's proof, the later state, the assignment, the growth and
holding facts and each step's fact, in program order, with the named ones and the goal
beta-reduced: a fact arrives as its specification applied to the step's result. -/
syntax "intro_facts" (ppSpace colGt Lean.binderIdent)* : tactic

macro_rules
  | `(tactic| intro_facts $xs*) => do
    let terms ← xs.mapM fun x => match x with
      | `(Lean.binderIdent| $i:ident) => `($i)
      | _ => `(_)
    let names := xs.filterMap fun x => match x with
      | `(Lean.binderIdent| $i:ident) => some i
      | _ => none
    `(tactic| (intro $terms*; dsimp -failIfUnchanged only at $names* ⊢))

end Logic

end Arithmetization
