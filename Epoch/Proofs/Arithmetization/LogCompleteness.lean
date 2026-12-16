import Epoch.Proofs.Arithmetization.Log
import Epoch.Proofs.Arithmetization.Widths

/-!
# A log holds in the environment witness generation computes

From any bits for the private inputs, witness generation computes an environment call by call:
each call's vectors are what its chip computes (`Chip.compute`) from the values passed. If every
chip the log calls is complete, holding on what it computes from any inputs (`TypedChip.Complete`),
the log holds in that environment (`holdsAll_computedEnv`): a call's inputs read only earlier
calls and private inputs, which later calls leave alone, and a chip's computed inputs are what
the call passes, its inputs being plain (`Chip.InputsPlain`).

Which chips a program calls is a property of its log, so `CallsComplete` states it of a program
and composes as specifications do, with nothing evaluated.
-/

namespace Arithmetization

/-! ## Complete chips -/

/-- Chip `T` holds on what it computes from any inputs: it asserts nothing its sources do not
compute, as with a chip whose program adds no assertions (`CompleteSpec.holds_compute`). -/
def TypedChip.Complete (T : TypedChip) : Prop := ∀ inputs, T.chip.Holds (T.chip.compute inputs)

mutual
/-- Every chip entry `e` calls is complete. -/
def Entry.CallsComplete : Entry → Prop
  | .privateInput .. => True
  | .call T _ _ => T.Complete
  | .composite _ entries => Entry.CallsCompleteAll entries

/-- Every chip `entries` call is complete. -/
def Entry.CallsCompleteAll : List Entry → Prop
  | [] => True
  | e :: es => e.CallsComplete ∧ Entry.CallsCompleteAll es
end

theorem callsCompleteAll_append :
    ∀ (l₁ l₂ : List Entry), Entry.CallsCompleteAll (l₁ ++ l₂) ↔
      Entry.CallsCompleteAll l₁ ∧ Entry.CallsCompleteAll l₂
  | [], _ => by simp [Entry.CallsCompleteAll]
  | e :: es, l₂ => by
    simp only [List.cons_append, Entry.CallsCompleteAll, callsCompleteAll_append es l₂,
      and_assoc]

/-- Every chip program `prog` calls, from any counters, is complete. -/
def CallsComplete {α : Type} (prog : CircuitM α) : Prop :=
  ∀ c, Entry.CallsCompleteAll (prog c).2.2

namespace CallsComplete

theorem pure {α : Type} (a : α) : CallsComplete (Pure.pure a : CircuitM α) :=
  fun _ => by simp [Entry.CallsCompleteAll]

theorem bind {α β : Type} {m : CircuitM α} {f : α → CircuitM β} (hm : CallsComplete m)
    (hf : ∀ a, CallsComplete (f a)) : CallsComplete (m >>= f) := fun c => by
  rw [run_bind, callsCompleteAll_append]
  exact ⟨hm c, hf _ _⟩

theorem callTyped {T : TypedChip} (hT : T.Complete) (inputs : Values T.interface.inputs) :
    CallsComplete (callTyped T inputs) :=
  fun _ => ⟨hT, trivial⟩

theorem privateInput (w : Nat) : CallsComplete (privateInput w) :=
  fun _ => ⟨trivial, trivial⟩

theorem composite {α : Type} {name : String} {body : CircuitM α} (h : CallsComplete body) :
    CallsComplete (composite name body) :=
  fun c => ⟨h c, trivial⟩

theorem foldlM {β γ : Type} {f : β → γ → CircuitM β} (h : ∀ acc x, CallsComplete (f acc x)) :
    ∀ (xs : List γ) (init : β), CallsComplete (xs.foldlM f init)
  | [], _ => pure _
  | x :: xs, init => by
    rw [List.foldlM_cons]
    exact bind (h init x) fun acc => foldlM h xs acc

theorem ofFnM {α : Type} : ∀ {n : Nat} {f : Fin n → CircuitM α},
    (∀ i, CallsComplete (f i)) → CallsComplete (Vector.ofFnM f)
  | 0, _, _ => by rw [Vector.ofFnM_zero]; exact pure _
  | n + 1, f, h => by
    rw [Vector.ofFnM_succ]
    exact bind (ofFnM fun i => h i.castSucc) fun _ => bind (h (Fin.last n)) fun _ => pure _

theorem privateInputs (n w : Nat) : CallsComplete (privateInputs n w) :=
  ofFnM fun _ => privateInput w

end CallsComplete

/-! ## The computed environment -/

/-- The bits a call with `inputs` passes for its input vector `id`, in `env`. -/
def inputBits (env : Env) (segments : List Segment) (inputs : Values segments) : Nat → Bits :=
  fun id => match ((Segment.flatten segments).zip inputs.terms).find? (·.1.1 == id) with
    | some (_, t) => t.eval env
    | none => fun _ => false

mutual
/-- `env` after entry `e`: a call's vectors are what its chip computes from what it passes. -/
def Entry.compute (env : Env) : Entry → Env
  | .privateInput .. => env
  | .call T k inputs => fun
    | .call k' id =>
      if k' = k then T.chip.compute (inputBits env T.interface.inputs inputs) id
      else env (.call k' id)
    | .privateInput id => env (.privateInput id)
  | .composite _ entries => Entry.computeAll env entries

/-- `env` after `entries`, in order. -/
def Entry.computeAll (env : Env) : List Entry → Env
  | [] => env
  | e :: es => Entry.computeAll (e.compute env) es
end

/-- The environment of private inputs `privates`, with no calls yet. -/
def privatesEnv (privates : Nat → Bits) : Env
  | .privateInput id => privates id
  | .call .. => fun _ => false

/-- The environment witness generation computes for program `program` from private inputs
`privates`. -/
def computedEnv {α : Type} (program : CircuitM α) (privates : Nat → Bits) : Env :=
  Entry.computeAll (privatesEnv privates) (program {}).2.2

/-! ## The computed environment holds -/

/-- The term a call passes for input `id`, found among distinct ids. -/
theorem find?_of_nodup : ∀ (l : List ((Nat × Nat) × Term)), (l.map (·.1.1)).Nodup →
    ∀ (i : Nat) (h : i < l.length),
      l.find? (·.1.1 == l[i].1.1) = some l[i]
  | [], _, _, h => absurd h (by simp)
  | x :: xs, hnd, i, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp
    | succ i =>
      have hne : ¬ (x.1.1 == (x :: xs)[i + 1].1.1) = true := by
        simp only [List.getElem_cons_succ, beq_iff_eq]
        intro he
        exact hnd.1 (he ▸ List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
      have ih := find?_of_nodup xs hnd.2 i (by simpa using h)
      simp only [List.getElem_cons_succ] at hne ih ⊢
      simp only [List.find?_cons, Bool.not_eq_true] at hne ⊢
      rw [hne]; exact ih

/-- Two environments that agree on what a term reads give it the same bits. -/
theorem Term.eval_congr {env env' : Env} {t : Term}
    (h : ∀ p ∈ t.terms, env p.source = env' p.source) : t.eval env = t.eval env' := by
  funext row
  simp only [Term.eval, termsAt_congr (val := env) (val' := env') h]

theorem numbered_calls_le' : ∀ (e : Entry), (∀ (c c' : Counters), e.numbered c = some c' →
    c.calls ≤ c'.calls) := by
  intro e
  induction e using Entry.rec (motive_2 := fun es => ∀ c c', Entry.numberedAll c es = some c' →
    c.calls ≤ c'.calls) with
  | privateInput id w =>
    intro c c' h
    simp only [Entry.numbered] at h
    split at h
    · cases h; exact Nat.le_refl _
    · cases h
  | call T k inputs =>
    intro c c' h
    simp only [Entry.numbered] at h
    split at h
    · next hk => cases h; simp; omega
    · cases h
  | composite name es ih => exact ih
  | nil => rename_i h; cases h; exact Nat.le_refl _
  | cons e es ihe ihes =>
    rename_i c c' h
    simp only [Entry.numberedAll] at h
    cases he : e.numbered c with
    | none => simp [he] at h
    | some c₁ =>
      simp only [he, Option.bind_some] at h
      exact Nat.le_trans (ihe c c₁ he) (ihes c₁ c' h)

theorem numbered_calls_le (e : Entry) (c c' : Counters) (h : e.numbered c = some c') :
    c.calls ≤ c'.calls := numbered_calls_le' e c c' h

theorem numberedAll_calls_le (es : List Entry) (c c' : Counters)
    (h : Entry.numberedAll c es = some c') : c.calls ≤ c'.calls :=
  numbered_calls_le' (.composite "" es) c c' h

mutual
/-- An entry numbered from `c` to `c'` changes only its own calls' vectors. -/
theorem compute_frame : ∀ (e : Entry) (c c' : Counters) (env : Env), e.numbered c = some c' →
    ∀ v, (∀ k id, v = .call k id → k < c.calls ∨ c'.calls ≤ k) → e.compute env v = env v
  | .privateInput .., _, _, _, _, _, _ => rfl
  | .call T k inputs, c, c', env, h, v, hv => by
    simp only [Entry.numbered] at h
    split at h
    · next hk =>
      cases h
      cases v with
      | privateInput id => rfl
      | call k' id =>
        have := hv k' id rfl
        simp only [Entry.compute]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp at this; omega))]
    · cases h
  | .composite _ entries, c, c', env, h, v, hv => computeAll_frame entries c c' env h v hv

/-- Entries numbered from `c` to `c'` change only their calls' vectors. -/
theorem computeAll_frame : ∀ (es : List Entry) (c c' : Counters) (env : Env),
    Entry.numberedAll c es = some c' →
    ∀ v, (∀ k id, v = .call k id → k < c.calls ∨ c'.calls ≤ k) → Entry.computeAll env es v = env v
  | [], _, _, _, _, _, _ => rfl
  | e :: es, c, c', env, h, v, hv => by
    simp only [Entry.numberedAll] at h
    cases he : e.numbered c with
    | none => simp [he] at h
    | some c₁ =>
      simp only [he, Option.bind_some] at h
      have h₁ := numbered_calls_le e c c₁ he
      have h₂ := numberedAll_calls_le es c₁ c' h
      simp only [Entry.computeAll]
      rw [computeAll_frame es c₁ c' _ h v fun k id hk => by have := hv k id hk; omega,
        compute_frame e c c₁ env he v fun k id hk => by have := hv k id hk; omega]
end

/-- A call's computed input vectors are the values it passes. -/
theorem compute_inputs {T : TypedChip} {env envF : Env} {k : Nat} {c : Counters}
    (inputs : Values T.interface.inputs)
    (hreads : inputs.terms.all (·.Reads c.calls c.privateInputs) = true)
    (hcalls : ∀ k' id, k' < c.calls → envF (.call k' id) = env (.call k' id))
    (hprivates : ∀ id, envF (.privateInput id) = env (.privateInput id))
    (hk : ∀ id, envF (.call k id) = T.chip.compute (inputBits env T.interface.inputs inputs) id) :
    InputsAre envF k T.interface.inputs inputs := by
  have hwf := T.checks.2.1
  have hplain := Chip.WellFormed.inputsPlain hwf
  simp only [Chip.InputsPlain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hplain
  have hof := T.checks.1.1
  have hflatIds : (Segment.flatten T.interface.inputs).map (·.1) = T.chip.inputs.map (·.id) := by
    rw [← hof, List.map_map]; rfl
  have hlen : (Segment.flatten T.interface.inputs).length = inputs.terms.length := by
    have := congrArg List.length (widths_terms inputs)
    simpa using this.symm
  refine inputsAre_of_flatten envF k inputs (forall₂_of_getElem hlen fun i h₁ h₂ row hrow => ?_)
  -- The input's vector, which the chip computes as what the call passes.
  have hmem : (Segment.flatten T.interface.inputs)[i].1 ∈ T.chip.inputs.map (·.id) := by
    rw [← hflatIds]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  obtain ⟨n, hn, hid⟩ := List.mem_map.mp hmem
  have hsource : T.chip.witnessSources.getD (Segment.flatten T.interface.inputs)[i].1 .input =
      .input := by rw [← hid]; exact hplain.2 n hn
  rw [hk, Chip.compute_input _ _ hsource]
  -- What the call passes for it is its term, the ids being distinct.
  let l := (Segment.flatten T.interface.inputs).zip inputs.terms
  have hl : i < l.length := by simp only [l, List.length_zip]; omega
  have hnd : (l.map (·.1.1)).Nodup := by
    have h1 : l.map Prod.fst = Segment.flatten T.interface.inputs :=
      List.map_fst_zip (Nat.le_of_eq hlen)
    have : l.map (·.1.1) = (Segment.flatten T.interface.inputs).map (·.1) := by
      rw [← h1, List.map_map]; rfl
    rw [this, hflatIds]; exact hplain.1
  have hfind := find?_of_nodup l hnd i hl
  have hli : l[i] = ((Segment.flatten T.interface.inputs)[i], inputs.terms[i]) := by
    simp [l]
  simp only [inputBits]
  rw [show (Segment.flatten T.interface.inputs)[i].1 = l[i].1.1 by rw [hli], hfind, hli]
  dsimp only
  -- The term reads only earlier calls and private inputs, where the environments agree.
  rw [Term.eval_congr (env := env) (env' := envF) fun p hp => ?_]
  have hr := List.all_eq_true.mp hreads _ (List.getElem_mem h₂)
  have := List.all_eq_true.mp hr p hp
  cases hsrc : p.source with
  | call k' id =>
    rw [hsrc] at this; simp only [decide_eq_true_eq] at this
    exact (hcalls k' id this).symm
  | privateInput id => exact (hprivates id).symm

mutual
/-- **An entry holds in the computed environment**: in every environment that agrees with
it on the calls so far and on the private inputs, if every chip it calls is complete. -/
theorem compute_holds : ∀ (e : Entry) (c c' : Counters) (env envF : Env),
    e.numbered c = some c' → e.CallsComplete →
    (∀ k id, k < c'.calls → envF (.call k id) = e.compute env (.call k id)) →
    (∀ id, envF (.privateInput id) = env (.privateInput id)) → e.Holds envF
  | .privateInput .., _, _, _, _, _, _, _, _ => trivial
  | .call T k inputs, c, c', env, envF, h, hT, hcalls, hprivates => by
    simp only [Entry.numbered] at h
    split at h
    · next hk =>
      cases h
      have hk' : ∀ id, envF (.call k id) =
          T.chip.compute (inputBits env T.interface.inputs inputs) id := fun id => by
        rw [hcalls k id (by simp)]; simp [Entry.compute]
      refine ⟨?_, compute_inputs (c := c) inputs hk.2 (fun k' id hk'' => ?_) hprivates hk'⟩
      · have : (fun id => envF (.call k id)) =
            T.chip.compute (inputBits env T.interface.inputs inputs) := funext hk'
        rw [this]; exact hT _
      · rw [hcalls k' id (by simp; omega)]
        simp only [Entry.compute]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    · cases h
  | .composite _ entries, c, c', env, envF, h, hT, hcalls, hprivates =>
    computeAll_holds entries c c' env envF h hT hcalls hprivates

/-- **Entries hold in the computed environment.** -/
theorem computeAll_holds : ∀ (es : List Entry) (c c' : Counters) (env envF : Env),
    Entry.numberedAll c es = some c' → Entry.CallsCompleteAll es →
    (∀ k id, k < c'.calls → envF (.call k id) = Entry.computeAll env es (.call k id)) →
    (∀ id, envF (.privateInput id) = env (.privateInput id)) → Entry.HoldsAll envF es
  | [], _, _, _, _, _, _, _, _ => trivial
  | e :: es, c, c', env, envF, h, hT, hcalls, hprivates => by
    simp only [Entry.numberedAll] at h
    cases he : e.numbered c with
    | none => simp [he] at h
    | some c₁ =>
      simp only [he, Option.bind_some] at h
      have h₂ := numberedAll_calls_le es c₁ c' h
      refine ⟨compute_holds e c c₁ env envF he hT.1 (fun k id hk => ?_) hprivates,
        computeAll_holds es c₁ c' (e.compute env) envF h hT.2 hcalls (fun id => ?_)⟩
      · rw [hcalls k id (by omega)]
        exact computeAll_frame es c₁ c' _ h _ fun k' id' hv => by cases hv; omega
      · rw [hprivates id]
        exact (compute_frame e c c₁ env he _ fun _ _ hv => by cases hv).symm
end

/-- **A program's log holds in the environment witness generation computes**, from any private
inputs, if every chip it calls is complete and the log is numbered as lowering checks. -/
theorem holdsAll_computedEnv {α : Type} {program : CircuitM α} {c : Counters}
    (hnum : Entry.numberedAll {} (program {}).2.2 = some c) (hT : CallsComplete program)
    (privates : Nat → Bits) :
    Entry.HoldsAll (computedEnv program privates) (program {}).2.2 :=
  computeAll_holds _ {} c _ _ hnum (hT {}) (fun _ _ _ => rfl) fun _ => by
    exact computeAll_frame _ {} c _ hnum _ fun _ _ hv => by cases hv

end Arithmetization
