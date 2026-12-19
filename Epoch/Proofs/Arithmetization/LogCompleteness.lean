import Epoch.Proofs.Arithmetization.Log
import Epoch.Proofs.Arithmetization.Widths
import Epoch.Arithmetization.Encoding

/-!
# A log holds in the environment witness generation computes

From any bits for the private inputs and the public values, witness generation computes an
environment call by call: each call's vectors are what its chip computes (`Chip.compute`) from the
values passed. If each call's chip holds on what it computes from what the call passes
(`Entry.CallsHoldAll`), the log holds in that environment (`holdsAll_computedEnv`): a call's inputs
read only earlier calls, private inputs and public values, which later calls leave alone, and a
chip's computed inputs are what the call passes, its inputs being plain (`Chip.InputsPlain`).

That obligation is the chips' and the assertions': a chip with no assertions holds on what it
computes from any inputs (`TypedChip.Complete`). `CallsComplete` states of a program that every
chip it calls is complete and that it asserts nothing, which discharges the obligation in every
environment (`callsHoldAll_of_complete`), and composes as specifications do, with nothing
evaluated. A chip with assertions holds only on inputs that meet them, and an assertion only where
its value is zero, so a program that calls such a chip or asserts discharges the obligation from
what the statement's relation says.
-/

namespace Arithmetization

/-! ## Complete chips -/

/-- Chip `T` is well formed, and holds on what it computes from any inputs: it asserts nothing
its sources do not compute, as with a chip whose program adds no assertions
(`CompleteSpec.holds_compute`). -/
def TypedChip.Complete (T : TypedChip) : Prop :=
  T.chip.WellFormed = true ∧ ∀ inputs, T.chip.Holds (T.chip.compute inputs)

mutual
/-- Every chip entry `e` calls is complete, and it asserts nothing, since an assertion holds only
where its value is zero. -/
def Entry.CallsComplete : Entry → Prop
  | .privateInput .. => True
  | .call T _ _ => T.Complete
  | .assertZero _ => False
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
/-- Entry `e`'s calls' chips hold in `env` on what they compute from what the calls pass, and its
assertions hold in `env`. -/
def Entry.CallsHold (env : Env) : Entry → Prop
  | .privateInput .. => True
  | .call T _ inputs => T.chip.Holds (T.chip.compute (inputBits env T.interface.inputs inputs))
  | .assertZero value => ∀ row < value.width, value.eval env row = false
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
  | .call _ _ _, h => h.2 _
  | .assertZero _, h => h.elim
  | .composite _ entries, h => callsHoldAll_of_complete env entries h

/-- `callsHold_of_complete`, over a list. -/
theorem callsHoldAll_of_complete (env : Env) : ∀ es : List Entry, Entry.CallsCompleteAll es →
    Entry.CallsHoldAll env es
  | [], _ => trivial
  | e :: es, h => ⟨callsHold_of_complete env e h.1, callsHoldAll_of_complete env es h.2⟩
end

mutual
/-- Complete chips are well formed. -/
theorem chipsSatisfy_of_complete : ∀ e : Entry, e.CallsComplete →
    e.ChipsSatisfy (·.WellFormed = true)
  | .privateInput .., _ => trivial
  | .call _ _ _, h => h.1
  | .assertZero _, _ => trivial
  | .composite _ entries, h => chipsSatisfyAll_of_complete entries h

/-- `chipsSatisfy_of_complete`, over a list. -/
theorem chipsSatisfyAll_of_complete : ∀ es : List Entry, Entry.CallsCompleteAll es →
    Entry.ChipsSatisfyAll (·.WellFormed = true) es
  | [], _ => trivial
  | e :: es, h => ⟨chipsSatisfy_of_complete e h.1, chipsSatisfyAll_of_complete es h.2⟩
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

/-! ## The computed environment holds -/

/-- Two environments that agree on what a term reads give it the same bits. -/
theorem Linear.eval_congr {env env' : Env} {t : Term}
    (h : ∀ p ∈ t.terms, env p.source = env' p.source) : t.eval env = t.eval env' := by
  funext row
  simp only [Linear.eval, termsAt_congr (val := env) (val' := env')
    fun p hp b _ => congrFun (h p hp) b]

mutual
/-- Numbering only counts up: an entry numbered from `c` to `c'` leaves at least as many calls
and private inputs. -/
theorem numbered_le : ∀ (e : Entry) (c c' : Counters), e.numbered c = some c' →
    c.calls ≤ c'.calls ∧ c.privateInputs ≤ c'.privateInputs
  | .privateInput .., c, c', h => by
    simp only [Entry.numbered] at h
    split at h
    · cases h; simp; omega
    · cases h
  | .call .., c, c', h => by
    simp only [Entry.numbered] at h
    split at h
    · next hk => cases h; simp; omega
    · cases h
  | .assertZero _, c, c', h => by
    simp only [Entry.numbered] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · cases h
  | .composite _ entries, c, c', h => numberedAll_le entries c c' h

/-- `numbered_le`, over a list. -/
theorem numberedAll_le : ∀ (es : List Entry) (c c' : Counters),
    Entry.numberedAll c es = some c' → c.calls ≤ c'.calls ∧ c.privateInputs ≤ c'.privateInputs
  | [], c, c', h => by
    simp only [Entry.numberedAll, Option.some.injEq] at h
    subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | e :: es, c, c', h => by
    simp only [Entry.numberedAll] at h
    cases he : e.numbered c with
    | none => simp [he] at h
    | some c₁ =>
      simp only [he, Option.bind_some] at h
      have h₁ := numbered_le e c c₁ he
      have h₂ := numberedAll_le es c₁ c' h
      exact ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩
end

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
      | privateInput id | publicValue id => rfl
      | call k' id =>
        have := hv k' id rfl
        simp only [Entry.compute]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp at this; omega))]
    · cases h
  | .assertZero _, _, _, _, _, _, _ => rfl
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
      have h₁ := (numbered_le e c c₁ he).1
      have h₂ := (numberedAll_le es c₁ c' h).1
      simp only [Entry.computeAll]
      rw [computeAll_frame es c₁ c' _ h v fun k id hk => by have := hv k id hk; omega,
        compute_frame e c c₁ env he v fun k id hk => by have := hv k id hk; omega]
end

/-- A term that reads only calls before `c.calls`, and any private input or public value, means
the same in two environments that agree on those. -/
theorem eval_agree {T : TypedChip} {env envF : Env} {c : Counters}
    {inputs : Values T.interface.inputs}
    (hreads : inputs.terms.all (·.Reads c.calls c.privateInputs) = true) {t : Term}
    (ht : t ∈ inputs.terms)
    (hcalls : ∀ k' id, k' < c.calls → envF (.call k' id) = env (.call k' id))
    (hprivates : ∀ id, envF (.privateInput id) = env (.privateInput id))
    (hpublics : ∀ id, envF (.publicValue id) = env (.publicValue id)) :
    t.eval envF = t.eval env := by
  refine Linear.eval_congr fun p hp => ?_
  have := List.all_eq_true.mp (List.all_eq_true.mp hreads t ht) p hp
  cases hsrc : p.source with
  | call k' id =>
    rw [hsrc] at this; simp only [decide_eq_true_eq] at this
    exact hcalls k' id this
  | privateInput id => exact hprivates id
  | publicValue id => exact hpublics id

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
theorem compute_inputs {T : TypedChip} (hwf : T.chip.WellFormed = true) {env envF : Env}
    {k : Nat} {c : Counters} (inputs : Values T.interface.inputs)
    (hreads : inputs.terms.all (·.Reads c.calls c.privateInputs) = true)
    (hcalls : ∀ k' id, k' < c.calls → envF (.call k' id) = env (.call k' id))
    (hprivates : ∀ id, envF (.privateInput id) = env (.privateInput id))
    (hpublics : ∀ id, envF (.publicValue id) = env (.publicValue id))
    (hk : ∀ id, envF (.call k id) = T.chip.compute (inputBits env T.interface.inputs inputs) id) :
    InputsAre envF k T.interface.inputs inputs := by
  have hplain := Chip.WellFormed.inputsPlain hwf
  simp only [Chip.InputsPlain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hplain
  have hof := T.inputs_flatten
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
  have hfind := find?_of_nodup (·.1.1) l hnd i hl
  have hli : l[i] = ((Segment.flatten T.interface.inputs)[i], inputs.terms[i]) := by
    simp [l]
  simp only [inputBits]
  rw [show (Segment.flatten T.interface.inputs)[i].1 = l[i].1.1 by rw [hli], hfind, hli]
  dsimp only
  -- The term reads only earlier calls and private inputs, where the environments agree.
  rw [eval_agree hreads (List.getElem_mem h₂) hcalls hprivates hpublics]

mutual
/-- **An entry holds in the computed environment**: in every environment that agrees with
it on the calls so far, the private inputs and the public values, if each call's chip holds there
on what it computes from what the call passes and each value it asserts is zero there, and the
chips it calls are well formed. -/
theorem compute_holds : ∀ (e : Entry) (c c' : Counters) (env envF : Env),
    e.numbered c = some c' → e.ChipsSatisfy (·.WellFormed = true) → e.CallsHold envF →
    (∀ k id, k < c'.calls → envF (.call k id) = e.compute env (.call k id)) →
    (∀ id, envF (.privateInput id) = env (.privateInput id)) →
    (∀ id, envF (.publicValue id) = env (.publicValue id)) → e.Holds envF
  | .privateInput .., _, _, _, _, _, _, _, _, _, _ => trivial
  | .call T k inputs, c, c', env, envF, h, hwf, hT, hcalls, hprivates, hpublics => by
    simp only [Entry.numbered] at h
    split at h
    · next hk =>
      cases h
      have hk' : ∀ id, envF (.call k id) =
          T.chip.compute (inputBits env T.interface.inputs inputs) id := fun id => by
        rw [hcalls k id (by simp)]; simp [Entry.compute]
      refine ⟨?_, compute_inputs hwf (c := c) inputs hk.2 (fun k' id hk'' => ?_) hprivates hpublics
        hk'⟩
      · have : (fun id => envF (.call k id)) =
            T.chip.compute (inputBits env T.interface.inputs inputs) := funext hk'
        rw [this, inputBits_congr inputs fun t ht => (eval_agree (c := c) hk.2 ht
          (fun k' id hk'' => ?_) hprivates hpublics).symm]
        · exact hT
        · rw [hcalls k' id (by simp; omega)]
          simp only [Entry.compute]
          rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      · rw [hcalls k' id (by simp; omega)]
        simp only [Entry.compute]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    · cases h
  | .assertZero _, _, _, _, _, _, _, hT, _, _, _ => hT
  | .composite _ entries, c, c', env, envF, h, hwf, hT, hcalls, hprivates, hpublics =>
    computeAll_holds entries c c' env envF h hwf hT hcalls hprivates hpublics

/-- **Entries hold in the computed environment.** -/
theorem computeAll_holds : ∀ (es : List Entry) (c c' : Counters) (env envF : Env),
    Entry.numberedAll c es = some c' → Entry.ChipsSatisfyAll (·.WellFormed = true) es →
    Entry.CallsHoldAll envF es →
    (∀ k id, k < c'.calls → envF (.call k id) = Entry.computeAll env es (.call k id)) →
    (∀ id, envF (.privateInput id) = env (.privateInput id)) →
    (∀ id, envF (.publicValue id) = env (.publicValue id)) → Entry.HoldsAll envF es
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | e :: es, c, c', env, envF, h, hwf, hT, hcalls, hprivates, hpublics => by
    simp only [Entry.numberedAll] at h
    cases he : e.numbered c with
    | none => simp [he] at h
    | some c₁ =>
      simp only [he, Option.bind_some] at h
      have h₂ := (numberedAll_le es c₁ c' h).1
      refine ⟨compute_holds e c c₁ env envF he hwf.1 hT.1 (fun k id hk => ?_) hprivates hpublics,
        computeAll_holds es c₁ c' (e.compute env) envF h hwf.2 hT.2 hcalls (fun id => ?_)
          (fun id => ?_)⟩
      · rw [hcalls k id (by omega)]
        exact computeAll_frame es c₁ c' _ h _ fun k' id' hv => by cases hv; omega
      · rw [hprivates id]
        exact (compute_frame e c c₁ env he _ fun _ _ hv => by cases hv).symm
      · rw [hpublics id]
        exact (compute_frame e c c₁ env he _ fun _ _ hv => by cases hv).symm
end

/-- The environment witness generation computes, from private inputs `privates`, gives each
private input its bits there. -/
theorem computedEnv_privateInput {α : Type} {program : CircuitM α} {c : Counters}
    (hnum : Entry.numberedAll {} (program {}).2.2 = some c) (privates publicValues : Nat → Bits)
    (id : Nat) : computedEnv program privates publicValues (.privateInput id) = privates id :=
  computeAll_frame _ {} c _ hnum _ fun _ _ hv => by cases hv

/-- The environment witness generation computes, from public values `publicValues`, gives each
public value its bits there. -/
theorem computedEnv_publicValue {α : Type} {program : CircuitM α} {c : Counters}
    (hnum : Entry.numberedAll {} (program {}).2.2 = some c) (privates publicValues : Nat → Bits)
    (id : Nat) : computedEnv program privates publicValues (.publicValue id) = publicValues id :=
  computeAll_frame _ {} c _ hnum _ fun _ _ hv => by cases hv

/-- **A program's log holds in the environment witness generation computes**, from private
inputs `privates` and public values `publicValues`, if each call's chip holds there on what it
computes from what the call passes, and each value it asserts zero is zero there, the chips it
calls are well formed, and the log is numbered as lowering checks. -/
theorem holdsAll_computedEnv {α : Type} {program : CircuitM α} {c : Counters}
    (hnum : Entry.numberedAll {} (program {}).2.2 = some c) (privates publicValues : Nat → Bits)
    (hchips : Entry.ChipsSatisfyAll (·.WellFormed = true) (program {}).2.2)
    (hcalls : Entry.CallsHoldAll (computedEnv program privates publicValues) (program {}).2.2) :
    Entry.HoldsAll (computedEnv program privates publicValues) (program {}).2.2 :=
  computeAll_holds _ {} c _ _ hnum hchips hcalls (fun _ _ _ => rfl)
    (computedEnv_privateInput hnum privates publicValues)
    (computedEnv_publicValue hnum privates publicValues)

/-! ## Computing each value once -/

theorem Memo.bits_of (f : Bits) : (Memo.of f).bits = f := by
  funext i
  by_cases h : i < 64 <;> simp [Memo.bits, Memo.of, h]

/-- A source's word holds what it computes, below its width and 64. -/
theorem WitnessSource.getLsbD_word (val : Nat → Bits) (w : Nat) (input : Bits)
    (source : WitnessSource) {i : Nat} (h : i < 64) (hw : i < w) :
    (source.word val w input).getLsbD i = source.compute val w input i := by
  cases source with
  | carryOut x y c width =>
    simp only [WitnessSource.word, WitnessSource.compute]
    split <;> rename_i ht <;> simp [ht]
  | hint op args low =>
    simp only [WitnessSource.word, WitnessSource.compute, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, h, hw, decide_true, Bool.true_and]
  | _ => simp [WitnessSource.word, WitnessSource.compute, h, hw]

/-- A table whose entries hold `f`: looking it up is `f`. -/
theorem Memo.lookup_eq {table : Array Memo} {f : Nat → Bits} {default : Bits} {i : Nat}
    (h : ∀ i (hi : i < table.size), table[i].bits = f i)
    (hd : table.size ≤ i → default = f i) :
    Memo.lookup table i default = f i := by
  unfold Memo.lookup
  by_cases hi : i < table.size
  · rw [Array.getElem?_eq_getElem hi]; exact h i hi
  · rw [Array.getElem?_eq_none (by omega)]; exact hd (by omega)

/-- An operation other than reading a committed vector reads none. -/
theorem Op.eval_committed_irrelevant {op : Op} (h : ∀ id, op ≠ .committed id)
    (v v' : Nat → Bits) (prior : Nat → Bits) (w : Nat) :
    op.eval v prior w = op.eval v' prior w := by
  cases op with
  | committed id => exact absurd rfl (h id)
  | _ => rfl

/-- **The table of a chip's positions is `computeRev`.** -/
theorem computeTableRev_spec (sources : List WitnessSource) (widths : List Nat)
    (inputs : Nat → Bits) : ∀ l : List Expression,
    (computeTableRev sources.toArray widths.toArray inputs l).size = l.length ∧
      ∀ j, Memo.lookup (computeTableRev sources.toArray widths.toArray inputs l) j
        (fun _ => false) = computeRev sources widths inputs l j
  | [] => ⟨rfl, fun j => rfl⟩
  | e :: rest => by
    obtain ⟨hsize, hlook⟩ := computeTableRev_spec sources widths inputs rest
    have hprior : (fun j => Memo.lookup (computeTableRev sources.toArray widths.toArray inputs
        rest) j fun _ => false) = computeRev sources widths inputs rest := funext hlook
    -- The entry added: its word holds the position's bits below its width, and its rest the
    -- position's bits.
    obtain ⟨m, hm, hrest, hword⟩ : ∃ m : Memo,
        computeTableRev sources.toArray widths.toArray inputs (e :: rest) =
          (computeTableRev sources.toArray widths.toArray inputs rest).push m ∧
        m.rest = computeRev sources widths inputs (e :: rest) rest.length ∧
        ∀ i, i < m.width → i < 64 →
          m.word.getLsbD i = computeRev sources widths inputs (e :: rest) rest.length i := by
      simp only [computeTableRev]
      rw [hprior]
      split
      · next id hop =>
        refine ⟨_, rfl, rfl, fun i hw h64 => ?_⟩
        dsimp only at hw ⊢
        rw [WitnessSource.getLsbD_word _ _ _ _ h64 hw]
        simp [computeRev, hop, Op.eval, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
      · next op hop =>
        refine ⟨_, rfl, rfl, fun i hw h64 => ?_⟩
        dsimp only at hw ⊢
        rw [getLsbD_toWord]
        simp only [h64, hw, decide_true, Bool.true_and, computeRev, ↓reduceIte]
        rw [Op.eval_committed_irrelevant (fun id h => hop id h)]
    rw [hm]
    refine ⟨by simp [hsize], fun j => ?_⟩
    unfold Memo.lookup
    rw [Array.getElem?_push]
    by_cases hj : j = rest.length
    · subst hj
      rw [ite_eq_left hsize.symm]
      funext i
      simp only [Memo.bits]
      split
      · next h => exact hword i h.1 h.2
      · rw [hrest]
    · rw [ite_eq_right (by omega)]
      simp only [computeRev, hj, ↓reduceIte]
      exact hlook j

/-- **A chip's table is what it computes.** -/
theorem Chip.lookup_computeTable (chip : Chip) (inputs : Nat → Bits) (id : Nat) :
    Memo.lookup (chip.computeTable inputs) id (chip.compute inputs id) =
      chip.compute inputs id := by
  have hinput : ∀ id', Memo.lookup ((Array.range chip.committedWidths.length).map
      fun id => Memo.of (inputs id)) id' (inputs id') = inputs id' := fun id' =>
    Memo.lookup_eq (f := inputs) (fun i hi => by simp [Memo.bits_of]) fun _ => rfl
  simp only [Chip.computeTable, hinput]
  rw [funext (computeTableRev_spec chip.witnessSources chip.committedWidths inputs
    chip.expressions.reverse).2]
  refine Memo.lookup_eq (f := chip.compute inputs) (fun i hi => ?_) fun _ => rfl
  funext b
  simp only [Array.getElem_map, Array.getElem_range, Memo.bits, Chip.compute,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  split
  · next hb => rw [WitnessSource.getLsbD_word _ _ _ _ hb.2 hb.1]
  · rfl

mutual
/-- **Computing an entry's calls once** gives the environment `Entry.compute` does. -/
theorem callsEnv_computeCalls (privates publicValues : Nat → Bits) : ∀ (e : Entry)
    (calls : Array (Array Memo × (Nat → Bits))) (c c' : Counters), e.numbered c = some c' →
    calls.size = c.calls → (e.computeCalls privates publicValues calls).size = c'.calls ∧
      callsEnv privates publicValues (e.computeCalls privates publicValues calls) =
        e.compute (callsEnv privates publicValues calls)
  | .privateInput id w _, calls, c, c', h, hs => by
    simp only [Entry.numbered] at h
    split at h
    · cases h; exact ⟨hs, rfl⟩
    · cases h
  | .call T k inputs, calls, c, c', h, hs => by
    simp only [Entry.numbered] at h
    split at h
    · next hk =>
      cases h
      refine ⟨by simp [Entry.computeCalls, hs, hk.1], ?_⟩
      funext var
      cases var with
      | privateInput id | publicValue id => rfl
      | call k' id =>
        simp only [Entry.computeCalls, Entry.compute, callsEnv, Array.getElem?_push]
        by_cases hk' : k' = k
        · subst hk'
          rw [ite_eq_left (by rw [hs, hk.1]), ite_eq_left rfl]
          exact Chip.lookup_computeTable _ _ _
        · rw [ite_eq_right (by rw [hs, ← hk.1]; exact hk'), ite_eq_right hk']
    · cases h
  | .assertZero _, calls, c, c', h, hs => by
    simp only [Entry.numbered] at h
    split at h
    · cases h; exact ⟨hs, rfl⟩
    · cases h
  | .composite _ entries, calls, c, c', h, hs =>
    callsEnv_computeCallsAll privates publicValues entries calls c c' h hs

/-- `callsEnv_computeCalls`, over a list. -/
theorem callsEnv_computeCallsAll (privates publicValues : Nat → Bits) : ∀ (es : List Entry)
    (calls : Array (Array Memo × (Nat → Bits))) (c c' : Counters),
    Entry.numberedAll c es = some c' → calls.size = c.calls →
      (Entry.computeCallsAll privates publicValues calls es).size = c'.calls ∧
      callsEnv privates publicValues (Entry.computeCallsAll privates publicValues calls es) =
        Entry.computeAll (callsEnv privates publicValues calls) es
  | [], calls, c, c', h, hs => by
    simp only [Entry.numberedAll, Option.some.injEq] at h
    subst h; exact ⟨hs, rfl⟩
  | e :: es, calls, c, c', h, hs => by
    simp only [Entry.numberedAll] at h
    cases h₁ : e.numbered c with
    | none => rw [h₁] at h; cases h
    | some c₁ =>
      rw [h₁, Option.bind_some] at h
      obtain ⟨hs₁, henv₁⟩ := callsEnv_computeCalls privates publicValues e calls c c₁ h₁ hs
      obtain ⟨hs₂, henv₂⟩ := callsEnv_computeCallsAll privates publicValues es _ c₁ c' h hs₁
      exact ⟨hs₂, by simp only [Entry.computeCallsAll, Entry.computeAll, henv₂, henv₁]⟩
end

/-- **The environment computed once is `computedEnv`**, for a log numbered as lowering checks. -/
theorem callsEnv_computeCallsAll_eq {α : Type} {program : CircuitM α} {c : Counters}
    (hnum : Entry.numberedAll {} (program {}).2.2 = some c) (privates publicValues : Nat → Bits) :
    callsEnv privates publicValues
        (Entry.computeCallsAll privates publicValues #[] (program {}).2.2) =
      computedEnv program privates publicValues := by
  rw [(callsEnv_computeCallsAll privates publicValues _ #[] {} c hnum rfl).2]
  unfold computedEnv
  congr 1

end Arithmetization
