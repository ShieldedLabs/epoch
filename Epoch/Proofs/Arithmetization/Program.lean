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

The combinators (`pure`, `mono`, `bind`, `bindP`, `foldlM`, `mapM`, `ofFnM`) are proved here
once, for both builders.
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

variable {L}

/-- Returning `a` changes nothing. -/
theorem pure {pre : σ → Prop} (a : α) :
    L.Spec pre (Pure.pure a) (fun s r t => r = a ∧ t = s) (fun r _ _ => r = a) :=
  fun s hs _ => ⟨hs, L.refl s, ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩

/-- Ask less of the start, and say less of the run. -/
theorem mono {pre pre' : σ → Prop} {prog : StateM σ α} {R R' : σ → α → σ → Prop}
    {φ φ' : α → σ → ε → Prop} (h : L.Spec pre prog R φ) (hpre : ∀ s, pre' s → pre s)
    (hR : ∀ s r t, pre' s → L.Grows s t → R s r t → R' s r t)
    (hφ : ∀ s r F e, pre' s → R s r (prog.run s).2 → r = (prog.run s).1 → φ r F e → φ' r F e) :
    L.Spec pre' prog R' φ' := fun s hs hp =>
  let ⟨w, g, rel, sem⟩ := h s hs (hpre s hp)
  ⟨w, g, hR _ _ _ hp g rel, fun F e hG hH => hφ s _ F e hp rel rfl (sem F e hG hH)⟩

/-- One program after another, where the second may rely on a fact `Q` about the first's result
that the first's `R` guarantees, such as its width. The second starts from a state that grows
from one meeting `pre` and is related to it by the first's `R`. -/
theorem bindP {pre : σ → Prop} {x : StateM σ α} {f : α → StateM σ β} {Rx : σ → α → σ → Prop}
    {φx : α → σ → ε → Prop} {Rf : α → σ → β → σ → Prop} {ψ : α → β → σ → ε → Prop}
    (Q : α → Prop) (hx : L.Spec pre x Rx φx) (hQ : ∀ s a t, pre s → Rx s a t → Q a)
    (hf : ∀ a, Q a → L.Spec (fun t => ∃ s, pre s ∧ L.Grows s t ∧ Rx s a t) (f a) (Rf a) (ψ a)) :
    L.Spec pre (x >>= f) (fun s b u => ∃ a t, Rx s a t ∧ Rf a t b u)
      (fun b F e => ∃ a, Q a ∧ φx a F e ∧ ψ a b F e) := by
  intro s hs hp
  obtain ⟨w₁, g₁, r₁, sem₁⟩ := hx s hs hp
  obtain ⟨w₂, g₂, r₂, sem₂⟩ := hf (x.run s).1 (hQ _ _ _ hp r₁) (x.run s).2 w₁ ⟨s, hp, g₁, r₁⟩
  exact ⟨w₂, L.trans g₁ g₂, ⟨_, _, r₁, r₂⟩, fun F e hG hH =>
    ⟨_, hQ _ _ _ hp r₁, sem₁ F e (L.trans g₂ hG) hH, sem₂ F e hG hH⟩⟩

/-- One program after another. -/
theorem bind {pre : σ → Prop} {x : StateM σ α} {f : α → StateM σ β} {Rx : σ → α → σ → Prop}
    {φx : α → σ → ε → Prop} {Rf : α → σ → β → σ → Prop} {ψ : α → β → σ → ε → Prop}
    (hx : L.Spec pre x Rx φx)
    (hf : ∀ a, L.Spec (fun t => ∃ s, pre s ∧ L.Grows s t ∧ Rx s a t) (f a) (Rf a) (ψ a)) :
    L.Spec pre (x >>= f) (fun s b u => ∃ a t, Rx s a t ∧ Rf a t b u)
      (fun b F e => ∃ a, φx a F e ∧ ψ a b F e) :=
  mono (bindP (fun _ => True) hx (fun _ _ _ _ _ => trivial) fun a _ => hf a) (fun _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨a, _, h₁, h₂⟩ => ⟨a, h₁, h₂⟩)

/-- A program run over a list, from an initial result, keeping invariant `I` of the state and
`J` of the result: if each step, on an element of the list, moves the meaning `μ` of its result
by `step`, the run moves it by `step` over the list. -/
theorem foldlM {f : β → γ → StateM σ β} (I : σ → Prop) (J : β → Prop) (xs : List γ)
    (μ : β → σ → ε → δ) (step : σ → ε → δ → γ → δ)
    (h : ∀ acc, ∀ x ∈ xs, J acc → L.Spec I (f acc x) (fun _ r t => I t ∧ J r)
      (fun r F e => μ r F e = step F e (μ acc F e) x)) :
    ∀ init, J init → L.Spec I (xs.foldlM f init) (fun _ r t => I t ∧ J r)
      (fun r F e => μ r F e = xs.foldl (step F e) (μ init F e)) := by
  induction xs with
  | nil => intro init hJ s hs hI; exact ⟨hs, L.refl s, ⟨hI, hJ⟩, fun _ _ _ _ => rfl⟩
  | cons x xs ih =>
    intro init hJ
    rw [List.foldlM_cons]
    refine mono (bindP (Rf := fun _ _ r t => I t ∧ J r)
      (ψ := fun acc r F e => μ r F e = xs.foldl (step F e) (μ acc F e)) J
      (h init x List.mem_cons_self hJ) (fun _ _ _ _ h => h.2) fun acc hacc => ?_)
      (fun _ h => h) ?_ ?_
    · intro t hwf ⟨_, _, _, hIt, _⟩
      exact ih (fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)) acc hacc t hwf hIt
    · rintro s r u - - ⟨_, _, _, hu⟩; exact hu
    · rintro s r F e - - - ⟨acc, -, e₁, e₂⟩
      rw [e₂, e₁, List.foldl_cons]

/-- A program run on each element of a list, keeping invariant `I`: if each run's result
satisfies `Q` of its element, the results do too, one per element. -/
theorem mapM {f : γ → StateM σ β} (I : σ → Prop) (Q : γ → β → Prop) (xs : List γ)
    (h : ∀ x ∈ xs, L.Spec I (f x) (fun _ b t => I t ∧ Q x b) (fun _ _ _ => True)) :
    L.Spec I (xs.mapM f)
      (fun _ bs t => I t ∧ bs.length = xs.length ∧
        ∀ k (h₁ : k < bs.length) (h₂ : k < xs.length), Q xs[k] bs[k])
      (fun _ _ _ => True) := by
  induction xs with
  | nil =>
    intro s hs hI
    have : (([] : List γ).mapM f).run s = ([], s) := rfl
    rw [this]
    exact ⟨hs, L.refl s, ⟨hI, rfl, fun _ h => absurd h (by simp)⟩, fun _ _ _ _ => trivial⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine mono (bind (h x List.mem_cons_self) fun b =>
      bind (mono (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
        (fun t ⟨_, _, _, ht, _⟩ => ht) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h))
      fun bs => pure (pre := _) (b :: bs)) (fun _ h => h) ?_ ?_
    · rintro s r u - - ⟨b, t, ⟨-, hq⟩, bs, u', ⟨hu, hlen, hqs⟩, rfl, rfl⟩
      refine ⟨hu, by simp [hlen], fun k h₁ h₂ => ?_⟩
      cases k with
      | zero => simpa using hq
      | succ k => simpa using hqs k (by simpa using h₁) (by simpa using h₂)
    · intros; trivial

/-- A vector of programs, run in order, each with its own specification and a common invariant
`I`. -/
theorem ofFnM {n : Nat} {f : Fin n → StateM σ α} (I : σ → Prop) {P : Fin n → α → Prop}
    {φ : Fin n → α → σ → ε → Prop}
    (h : ∀ i, L.Spec I (f i) (fun _ r t => I t ∧ P i r) (φ i)) :
    L.Spec I (Vector.ofFnM f) (fun _ r t => I t ∧ ∀ i, P i r[i])
      (fun r F e => ∀ i, φ i r[i] F e) := by
  induction n with
  | zero =>
    intro s hs hI
    simp only [Vector.ofFnM_zero]
    exact ⟨hs, L.refl s, ⟨hI, fun i => i.elim0⟩, fun _ _ _ _ i => i.elim0⟩
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    refine mono (bind (ih fun i => h i.castSucc) fun first =>
      bind (mono (h (Fin.last n)) (fun t ⟨_, _, _, ht, _⟩ => ht) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ _ _ _ h => h)) fun last => pure (pre := _) (first.push last))
      (fun _ h => h) ?_ ?_
    · rintro s r u - - ⟨first, t, ⟨-, hfirst⟩, last, u', ⟨hu, hlast⟩, rfl, rfl⟩
      refine ⟨hu, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hlast
      · simpa using hfirst j
    · rintro s r F e - - - ⟨first, sfirst, last, slast, rfl⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using slast
      · simpa using sfirst j

end Logic

end Arithmetization
