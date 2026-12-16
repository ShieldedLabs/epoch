import Epoch.Proofs.Arithmetization.Log
import Epoch.Proofs.Arithmetization.Widths
import Epoch.Arithmetization.Encoding

/-!
# A log holds in the environment witness generation computes

From any bits for the private inputs, witness generation computes an environment call by call:
each call's vectors are what its chip computes (`Chip.compute`) from the values passed. If each
call's chip holds on what it computes from what the call passes (`Entry.CallsHoldAll`), the log
holds in that environment (`holdsAll_computedEnv`): a call's inputs read only earlier calls and
private inputs, which later calls leave alone, and a chip's computed inputs are what the call
passes, its inputs being plain (`Chip.InputsPlain`).

That obligation is the chips': a chip with no assertions holds on what it computes from any
inputs (`TypedChip.Complete`), and a chip with assertions on inputs that meet them
(`TypedChip.CompleteOn`, from `CompleteSpec.holds_compute_of`), which the statement's relation
must give. `CallsComplete` states of a program that every chip it calls is complete outright,
which discharges the obligation in every environment (`callsHoldAll_of_complete`);
`CallsHoldIn` states it of a program under a condition on the environment, for chips complete
only on some inputs. Both compose as specifications do, with nothing evaluated.
-/

namespace Arithmetization

/-! ## Complete chips -/

/-- Chip `T` holds on what it computes from any inputs: it asserts nothing its sources do not
compute, as with a chip whose program adds no assertions (`CompleteSpec.holds_compute`). -/
def TypedChip.Complete (T : TypedChip) : Prop := ∀ inputs, T.chip.Holds (T.chip.compute inputs)

/-- Chip `T` holds on what it computes from inputs that meet `P`: for a chip with assertions,
`P` says its assertions hold on what it computes (`CompleteSpec.holds_compute_of`). -/
def TypedChip.CompleteOn (T : TypedChip) (P : (Nat → Bits) → Prop) : Prop :=
  ∀ inputs, P inputs → T.chip.Holds (T.chip.compute inputs)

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

mutual
/-- Entry `e`'s calls' chips hold in `env` on what they compute from what the calls pass. -/
def Entry.CallsHold (env : Env) : Entry → Prop
  | .privateInput .. => True
  | .call T _ inputs => T.chip.Holds (T.chip.compute (inputBits env T.interface.inputs inputs))
  | .composite _ entries => Entry.CallsHoldAll env entries

/-- `Entry.CallsHold`, over a list. -/
def Entry.CallsHoldAll (env : Env) : List Entry → Prop
  | [] => True
  | e :: es => e.CallsHold env ∧ Entry.CallsHoldAll env es
end

theorem callsHoldAll_append (env : Env) :
    ∀ (l₁ l₂ : List Entry), Entry.CallsHoldAll env (l₁ ++ l₂) ↔
      Entry.CallsHoldAll env l₁ ∧ Entry.CallsHoldAll env l₂
  | [], _ => by simp [Entry.CallsHoldAll]
  | e :: es, l₂ => by
    simp only [List.cons_append, Entry.CallsHoldAll, callsHoldAll_append env es l₂, and_assoc]

mutual
/-- Complete chips hold on what they compute, in any environment. -/
theorem callsHold_of_complete (env : Env) : ∀ e : Entry, e.CallsComplete → e.CallsHold env
  | .privateInput .., _ => trivial
  | .call _ _ _, h => h _
  | .composite _ entries, h => callsHoldAll_of_complete env entries h

/-- `callsHold_of_complete`, over a list. -/
theorem callsHoldAll_of_complete (env : Env) : ∀ es : List Entry, Entry.CallsCompleteAll es →
    Entry.CallsHoldAll env es
  | [], _ => trivial
  | e :: es, h => ⟨callsHold_of_complete env e h.1, callsHoldAll_of_complete env es h.2⟩
end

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

/-- In every environment that meets `P`, each chip program `prog` calls, from any counters,
holds on what it computes from what the call passes: for a program that calls chips complete
only on some inputs, `P` carries what the statement's relation says of those inputs. -/
def CallsHoldIn {α : Type} (prog : CircuitM α) (P : Env → Prop) : Prop :=
  ∀ c env, P env → Entry.CallsHoldAll env (prog c).2.2

namespace CallsHoldIn

variable {P : Env → Prop}

theorem of_complete {α : Type} {prog : CircuitM α} (h : CallsComplete prog) :
    CallsHoldIn prog P :=
  fun c env _ => callsHoldAll_of_complete env _ (h c)

theorem pure {α : Type} (a : α) : CallsHoldIn (Pure.pure a : CircuitM α) P :=
  fun _ _ _ => by simp [Entry.CallsHoldAll]

theorem bind {α β : Type} {m : CircuitM α} {f : α → CircuitM β} (hm : CallsHoldIn m P)
    (hf : ∀ a, CallsHoldIn (f a) P) : CallsHoldIn (m >>= f) P := fun c env hp => by
  rw [run_bind, callsHoldAll_append]
  exact ⟨hm c env hp, hf _ _ env hp⟩

/-- A call of a chip complete on inputs meeting `Q`, whose inputs meet it wherever `P` holds. -/
theorem callTyped {T : TypedChip} {Q : (Nat → Bits) → Prop} (hT : T.CompleteOn Q)
    (inputs : Values T.interface.inputs)
    (h : ∀ env, P env → Q (inputBits env T.interface.inputs inputs)) :
    CallsHoldIn (callTyped T inputs) P :=
  fun _ env hp => ⟨hT _ (h env hp), trivial⟩

theorem composite {α : Type} {name : String} {body : CircuitM α} (h : CallsHoldIn body P) :
    CallsHoldIn (composite name body) P :=
  fun c env hp => ⟨h c env hp, trivial⟩

theorem foldlM {β γ : Type} {f : β → γ → CircuitM β} (h : ∀ acc x, CallsHoldIn (f acc x) P) :
    ∀ (xs : List γ) (init : β), CallsHoldIn (xs.foldlM f init) P
  | [], _ => pure _
  | x :: xs, init => by
    rw [List.foldlM_cons]
    exact bind (h init x) fun acc => foldlM h xs acc

theorem ofFnM {α : Type} : ∀ {n : Nat} {f : Fin n → CircuitM α},
    (∀ i, CallsHoldIn (f i) P) → CallsHoldIn (Vector.ofFnM f) P
  | 0, _, _ => by rw [Vector.ofFnM_zero]; exact pure _
  | n + 1, f, h => by
    rw [Vector.ofFnM_succ]
    exact bind (ofFnM fun i => h i.castSucc) fun _ => bind (h (Fin.last n)) fun _ => pure _

end CallsHoldIn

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

/-- A term that reads only calls before `c.calls` and any private input means the same in two
environments that agree on those. -/
theorem eval_agree {T : TypedChip} {env envF : Env} {c : Counters}
    {inputs : Values T.interface.inputs}
    (hreads : inputs.terms.all (·.Reads c.calls c.privateInputs) = true) {t : Term}
    (ht : t ∈ inputs.terms)
    (hcalls : ∀ k' id, k' < c.calls → envF (.call k' id) = env (.call k' id))
    (hprivates : ∀ id, envF (.privateInput id) = env (.privateInput id)) :
    t.eval envF = t.eval env := by
  refine Term.eval_congr fun p hp => ?_
  have := List.all_eq_true.mp (List.all_eq_true.mp hreads t ht) p hp
  cases hsrc : p.source with
  | call k' id =>
    rw [hsrc] at this; simp only [decide_eq_true_eq] at this
    exact hcalls k' id this
  | privateInput id => exact hprivates id

/-- What a call passes is the same in two environments that give its terms the same bits. -/
theorem inputBits_congr {segments : List Segment} {env env' : Env} (inputs : Values segments)
    (h : ∀ t ∈ inputs.terms, t.eval env = t.eval env') :
    inputBits env segments inputs = inputBits env' segments inputs := by
  funext id
  simp only [inputBits]
  cases hf : ((Segment.flatten segments).zip inputs.terms).find? (·.1.1 == id) with
  | none => rfl
  | some x =>
    obtain ⟨p, t⟩ := x
    exact h t (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2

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
it on the calls so far and on the private inputs, if each call's chip holds there on what it
computes from what the call passes. -/
theorem compute_holds : ∀ (e : Entry) (c c' : Counters) (env envF : Env),
    e.numbered c = some c' → e.CallsHold envF →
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
        rw [this, inputBits_congr inputs fun t ht => (eval_agree (c := c) hk.2 ht
          (fun k' id hk'' => ?_) hprivates).symm]
        · exact hT
        · rw [hcalls k' id (by simp; omega)]
          simp only [Entry.compute]
          rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      · rw [hcalls k' id (by simp; omega)]
        simp only [Entry.compute]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    · cases h
  | .composite _ entries, c, c', env, envF, h, hT, hcalls, hprivates =>
    computeAll_holds entries c c' env envF h hT hcalls hprivates

/-- **Entries hold in the computed environment.** -/
theorem computeAll_holds : ∀ (es : List Entry) (c c' : Counters) (env envF : Env),
    Entry.numberedAll c es = some c' → Entry.CallsHoldAll envF es →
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

/-- **A program's log holds in the environment witness generation computes**, from private
inputs `privates`, if each call's chip holds there on what it computes from what the call passes
and the log is numbered as lowering checks. -/
theorem holdsAll_computedEnv {α : Type} {program : CircuitM α} {c : Counters}
    (hnum : Entry.numberedAll {} (program {}).2.2 = some c) (privates : Nat → Bits)
    (hcalls : Entry.CallsHoldAll (computedEnv program privates) (program {}).2.2) :
    Entry.HoldsAll (computedEnv program privates) (program {}).2.2 :=
  computeAll_holds _ {} c _ _ hnum hcalls (fun _ _ _ => rfl) fun _ => by
    exact computeAll_frame _ {} c _ hnum _ fun _ _ hv => by cases hv

end Arithmetization
