import Epoch.Proofs.Arithmetization.LogCompleteness
import Epoch.Proofs.Arithmetization.LoweringCompleteness

/-!
# Assembling is complete

The replay's specifications (`replayProgram_spec`, `Epoch/Proofs/Arithmetization/Log.lean`) say
what it builds: each call's invocation, in its chip's region, with its inputs' sources; every
invocation some call's, in call order; and every private input living in an input of a call that
takes it whole (`ReplayInv`, `Entry.PlacedAll`). So from an environment a log holds in, the
assignment that gives each invocation its call's vectors satisfies the assembled circuit
(`AssemblyFacts.holds`), and lowering's completeness encodes it as a satisfying witness.
-/

namespace Arithmetization

/-! ## The calls of a log -/

/-- A call of a log: its chip, its number and what it passes. -/
structure CallEntry where
  /-- The chip called. -/
  T      : TypedChip
  /-- The call's number, counting from 0 in the log. -/
  k      : Nat
  /-- The values the call passes, in its chip's interface. -/
  inputs : Values T.interface.inputs

mutual
/-- The calls of entry `e`. -/
def Entry.calls : Entry → List CallEntry
  | .privateInput .. | .assertZero _ => []
  | .call T k inputs => [⟨T, k, inputs⟩]
  | .composite _ entries => Entry.callsAll entries

/-- The calls of `entries`. -/
def Entry.callsAll : List Entry → List CallEntry
  | [] => []
  | e :: es => e.calls ++ Entry.callsAll es
end

mutual
theorem Entry.holds_calls (env : Env) : ∀ e : Entry, e.Holds env →
    ∀ ce ∈ e.calls, (Entry.call ce.T ce.k ce.inputs).Holds env
  | .privateInput .., _ | .assertZero _, _ => fun _ h => by simp [Entry.calls] at h
  | .call T k inputs, h => fun ce hce => by
    simp only [Entry.calls, List.mem_singleton] at hce; subst hce; exact h
  | .composite _ entries, h => Entry.holdsAll_calls env entries h

theorem Entry.holdsAll_calls (env : Env) : ∀ es : List Entry, Entry.HoldsAll env es →
    ∀ ce ∈ Entry.callsAll es, (Entry.call ce.T ce.k ce.inputs).Holds env
  | [], _ => fun _ h => by simp [Entry.callsAll] at h
  | e :: es, h => fun ce hce => by
    simp only [Entry.callsAll, List.mem_append] at hce
    rcases hce with hce | hce
    · exact Entry.holds_calls env e h.1 ce hce
    · exact Entry.holdsAll_calls env es h.2 ce hce
end

mutual
theorem Entry.placed_calls {t : CircuitBuilder} {H : Homes} : ∀ e : Entry, e.Placed t H →
    ∀ ce ∈ e.calls, CallPlaced t H ce.T ce.k ce.inputs
  | .privateInput .., _ | .assertZero _, _ => fun _ h => by simp [Entry.calls] at h
  | .call T k inputs, h => fun ce hce => by
    simp only [Entry.calls, List.mem_singleton] at hce; subst hce; exact h
  | .composite _ entries, h => Entry.placedAll_calls entries h

theorem Entry.placedAll_calls {t : CircuitBuilder} {H : Homes} : ∀ es : List Entry,
    Entry.PlacedAll t H es → ∀ ce ∈ Entry.callsAll es, CallPlaced t H ce.T ce.k ce.inputs
  | [], _ => fun _ h => by simp [Entry.callsAll] at h
  | e :: es, h => fun ce hce => by
    simp only [Entry.callsAll, List.mem_append] at hce
    rcases hce with hce | hce
    · exact Entry.placed_calls e h.1 ce hce
    · exact Entry.placedAll_calls es h.2 ce hce
end

/-- What numbering says of a call: its number is below the calls after it, and its terms read
only calls before it and private inputs before `privates`. -/
def CallEntry.Numbered (ce : CallEntry) (last privates : Nat) : Prop :=
  ce.k < last ∧ ∀ t ∈ ce.inputs.terms, t.Reads ce.k privates = true

/-- Reading is kept by larger bounds. -/
theorem Term.Reads.mono {t : Term} {a b a' b' : Nat} (h : t.Reads a b = true) (ha : a ≤ a')
    (hb : b ≤ b') : t.Reads a' b' = true := by
  simp only [Term.Reads, List.all_eq_true] at h ⊢
  intro p hp
  have := h p hp
  cases hs : p.source with
  | call k id => rw [hs] at this; simp only [decide_eq_true_eq] at this ⊢; omega
  | privateInput id => rw [hs] at this; simp only [decide_eq_true_eq] at this ⊢; omega
  | publicValue id => rfl

mutual
/-- Numbering from `c` to `c'` numbers every call between, once each, reading earlier ones. -/
theorem numbered_calls : ∀ (e : Entry) (c c' : Counters), e.numbered c = some c' →
    (∀ k, c.calls ≤ k → k < c'.calls → ∃ ce ∈ e.calls, ce.k = k) ∧
      ∀ ce ∈ e.calls, ce.Numbered c'.calls c'.privateInputs ∧ c.calls ≤ ce.k
  | .privateInput .., c, c', h => by
    simp only [Entry.numbered] at h
    split at h
    · cases h; exact ⟨fun k h1 h2 => by simp at h2; omega, fun _ h => by simp [Entry.calls] at h⟩
    · cases h
  | .call T k inputs, c, c', h => by
    simp only [Entry.numbered] at h
    split at h
    · next hk =>
      cases h
      obtain ⟨hk, hreads⟩ := hk
      refine ⟨fun k' h1 h2 => ⟨⟨T, k, inputs⟩, by simp [Entry.calls], by
        show k = k'; simp at h2; omega⟩, fun ce hce => ?_⟩
      simp only [Entry.calls, List.mem_singleton] at hce
      subst hce
      refine ⟨⟨by simp, fun t ht => ?_⟩, by simp [hk]⟩
      have := List.all_eq_true.mp hreads t ht
      exact Term.Reads.mono this (by simp [hk]) (by simp)
    · cases h
  | .assertZero _, c, c', h => by
    simp only [Entry.numbered] at h
    split at h
    · cases h; exact ⟨fun k h1 h2 => by omega, fun _ h => by simp [Entry.calls] at h⟩
    · cases h
  | .composite _ entries, c, c', h => numberedAll_calls entries c c' h

theorem numberedAll_calls : ∀ (es : List Entry) (c c' : Counters),
    Entry.numberedAll c es = some c' →
    (∀ k, c.calls ≤ k → k < c'.calls → ∃ ce ∈ Entry.callsAll es, ce.k = k) ∧
      ∀ ce ∈ Entry.callsAll es, ce.Numbered c'.calls c'.privateInputs ∧ c.calls ≤ ce.k
  | [], c, c', h => by
    simp only [Entry.numberedAll, Option.some.injEq] at h
    subst h
    exact ⟨fun k h1 h2 => by omega, fun _ h => by simp [Entry.callsAll] at h⟩
  | e :: es, c, c', h => by
    simp only [Entry.numberedAll] at h
    cases h₁ : e.numbered c with
    | none => rw [h₁] at h; cases h
    | some c₁ =>
    rw [h₁] at h
    simp only [Option.bind_some] at h
    obtain ⟨a₁, b₁⟩ := numbered_calls e c c₁ h₁
    obtain ⟨a₂, b₂⟩ := numberedAll_calls es c₁ c' h
    refine ⟨fun k h1 h2 => ?_, fun ce hce => ?_⟩
    · rcases Nat.lt_or_ge k c₁.calls with hlt | hge
      · obtain ⟨ce, hce, hk⟩ := a₁ k h1 hlt
        exact ⟨ce, by simp [Entry.callsAll, hce], hk⟩
      · obtain ⟨ce, hce, hk⟩ := a₂ k hge h2
        exact ⟨ce, by simp [Entry.callsAll, hce], hk⟩
    · simp only [Entry.callsAll, List.mem_append] at hce
      rcases hce with hce | hce
      · obtain ⟨⟨hk, hr⟩, hge⟩ := b₁ ce hce
        have hle := numberedAll_le es c₁ c' h
        exact ⟨⟨by omega, fun t ht => Term.Reads.mono (hr t ht) (Nat.le_refl _) hle.2⟩, hge⟩
      · obtain ⟨hn, hge⟩ := b₂ ce hce
        exact ⟨hn, by have := (numbered_le e c c₁ h₁).1; omega⟩
end

/-! ## The terms and assertions of a log -/

mutual
/-- A call's input terms are among its entry's terms. -/
theorem Entry.mem_terms_of_call : ∀ e : Entry, ∀ ce ∈ e.calls, ∀ t ∈ ce.inputs.terms,
    t ∈ e.terms
  | .privateInput .. | .assertZero _ => fun _ h => by simp [Entry.calls] at h
  | .call T k inputs => fun ce hce t ht => by
    simp only [Entry.calls, List.mem_singleton] at hce; subst hce; exact ht
  | .composite _ entries => Entry.mem_termsAll_of_call entries

theorem Entry.mem_termsAll_of_call : ∀ es : List Entry, ∀ ce ∈ Entry.callsAll es,
    ∀ t ∈ ce.inputs.terms, t ∈ Entry.termsAll es
  | [] => fun _ h => by simp [Entry.callsAll] at h
  | e :: es => fun ce hce t ht => by
    simp only [Entry.callsAll, List.mem_append] at hce
    simp only [Entry.termsAll, List.mem_append]
    rcases hce with hce | hce
    · exact .inl (Entry.mem_terms_of_call e ce hce t ht)
    · exact .inr (Entry.mem_termsAll_of_call es ce hce t ht)
end

mutual
/-- An assertion's value is among its entry's terms. -/
theorem Entry.mem_terms_of_assertion : ∀ e : Entry, ∀ v ∈ e.assertions, v ∈ e.terms
  | .privateInput .. | .call .. => fun _ h => by simp [Entry.assertions] at h
  | .assertZero _ => fun v h => by simpa [Entry.assertions, Entry.terms] using h
  | .composite _ entries => Entry.mem_termsAll_of_assertion entries

theorem Entry.mem_termsAll_of_assertion : ∀ es : List Entry, ∀ v ∈ Entry.assertionsAll es,
    v ∈ Entry.termsAll es
  | [] => fun _ h => by simp [Entry.assertionsAll] at h
  | e :: es => fun v hv => by
    simp only [Entry.assertionsAll, List.mem_append] at hv
    simp only [Entry.termsAll, List.mem_append]
    rcases hv with hv | hv
    · exact .inl (Entry.mem_terms_of_assertion e v hv)
    · exact .inr (Entry.mem_termsAll_of_assertion es v hv)
end

mutual
/-- Each value an entry that holds asserts is zero. -/
theorem Entry.holds_assertions (env : Env) : ∀ e : Entry, e.Holds env →
    ∀ v ∈ e.assertions, ∀ row < v.width, v.eval env row = false
  | .privateInput .., _ | .call .., _ => fun _ h => by simp [Entry.assertions] at h
  | .assertZero _, h => fun v hv => by
    simp only [Entry.assertions, List.mem_singleton] at hv; subst hv; exact h
  | .composite _ entries, h => Entry.holdsAll_assertions env entries h

theorem Entry.holdsAll_assertions (env : Env) : ∀ es : List Entry, Entry.HoldsAll env es →
    ∀ v ∈ Entry.assertionsAll es, ∀ row < v.width, v.eval env row = false
  | [], _ => fun _ h => by simp [Entry.assertionsAll] at h
  | e :: es, h => fun v hv => by
    simp only [Entry.assertionsAll, List.mem_append] at hv
    rcases hv with hv | hv
    · exact Entry.holds_assertions env e h.1 v hv
    · exact Entry.holdsAll_assertions env es h.2 v hv
end

mutual
/-- Numbering from `c` to `c'` reads, in each assertion, only calls and private inputs before
`c'`'s. -/
theorem numbered_assertions : ∀ (e : Entry) (c c' : Counters), e.numbered c = some c' →
    ∀ v ∈ e.assertions, v.Reads c'.calls c'.privateInputs = true
  | .privateInput .., _, _, _ | .call .., _, _, _ => fun _ h => by
    simp [Entry.assertions] at h
  | .assertZero value, c, c', h => by
    simp only [Entry.numbered] at h
    split at h
    · next hr =>
      cases h
      intro v hv
      simp only [Entry.assertions, List.mem_singleton] at hv
      subst hv; exact hr.2
    · cases h
  | .composite _ entries, c, c', h => numberedAll_assertions entries c c' h

theorem numberedAll_assertions : ∀ (es : List Entry) (c c' : Counters),
    Entry.numberedAll c es = some c' →
    ∀ v ∈ Entry.assertionsAll es, v.Reads c'.calls c'.privateInputs = true
  | [], _, _, _ => fun _ h => by simp [Entry.assertionsAll] at h
  | e :: es, c, c', h => by
    simp only [Entry.numberedAll] at h
    cases h₁ : e.numbered c with
    | none => rw [h₁] at h; cases h
    | some c₁ =>
    rw [h₁] at h
    simp only [Option.bind_some] at h
    intro v hv
    simp only [Entry.assertionsAll, List.mem_append] at hv
    rcases hv with hv | hv
    · have hle := numberedAll_le es c₁ c' h
      exact Term.Reads.mono (numbered_assertions e c c₁ h₁ v hv) hle.1 hle.2
    · exact numberedAll_assertions es c₁ c' h v hv
end

/-! ## Copy constraints that hold -/

/-- **The converse of `equate_holds`**: the copy constraint equating `target` with `x` holds when
they agree below the width and `x` is zero above it. -/
theorem holds_equate (s : CircuitBuilder) (e : Assignment) (x : LinearExpression)
    (target : Origin) (width : Nat)
    (hzero : ∀ row, width ≤ row → x.eval (s.val e) row = false)
    (h : ∀ row < width, groundVal e.vec e.pubBits target row = x.eval (s.val e) row) :
    (s.equate x target width).Holds e.vec e.pubBits := by
  intro row h64
  simp only [CircuitBuilder.equate]
  have hsplit := termsAt_copyConstraint e.vec e.pubBits
    (normalize ((s.resolve x).terms ++ [Placement.whole target width])) (s.resolve x).constant row
  rw [termsAt_normalize, termsAt_append, termsAt_resolve, termsAt_cons, termsAt_nil,
    bitAt_whole] at hsplit
  simp only [copyConstraint, CircuitBuilder.resolve] at hsplit ⊢
  have hev : x.eval (s.val e) row = (termsAt (s.val e) x.terms row ^^ x.constant.testBit row) :=
    rfl
  by_cases hw : row < width
  · have := h row hw
    simp only [hw, decide_true, Bool.true_and, Bool.xor_false] at hsplit
    rw [this, hev] at hsplit
    revert hsplit
    cases termsAt (s.val e) x.terms row <;> cases x.constant.testBit row <;>
      cases termsAt e.vec (List.filterMap _ _) row <;>
      cases termsAt e.pubBits (List.filterMap _ _) row <;>
      simp
  · have := hzero row (by omega)
    simp only [hw, decide_false, Bool.false_and, Bool.xor_false] at hsplit
    rw [hev] at this
    revert hsplit this
    cases termsAt (s.val e) x.terms row <;> cases x.constant.testBit row <;>
      cases termsAt e.vec (List.filterMap _ _) row <;>
      cases termsAt e.pubBits (List.filterMap _ _) row <;>
      simp

/-- **The converse of `finish_assertion`**: the copy constraint asserting `x` is zero holds when
`x` is zero. -/
theorem holds_assertion (s : CircuitBuilder) (e : Assignment) (x : LinearExpression)
    (h : ∀ row, x.eval (s.val e) row = false) : (s.assertion x).Holds e.vec e.pubBits := by
  intro row _
  simp only [CircuitBuilder.assertion]
  have ht := termsAt_copyConstraint e.vec e.pubBits (s.resolve x).terms (s.resolve x).constant row
  rw [termsAt_resolve] at ht
  have hx := h row
  simp only [Linear.eval] at hx
  have hk : (copyConstraint (s.resolve x).terms (s.resolve x).constant).constant = x.constant :=
    rfl
  rw [hk]
  generalize copyConstraint (s.resolve x).terms (s.resolve x).constant = c at ht ⊢
  revert ht hx
  cases termsAt (s.val e) x.terms row <;> cases x.constant.testBit row <;>
    cases termsAt e.vec c.committed row <;> cases termsAt e.pubBits c.publics row <;> simp

/-- An expression that fits is zero above its width. -/
theorem eval_zero_of_fits {s : CircuitBuilder} {x : LinearExpression} (hfit : s.Fits x = true)
    (val : Origin → Bits) {row : Nat} (hrow : x.width ≤ row) : x.eval val row = false := by
  simp only [CircuitBuilder.Fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfit
  obtain ⟨⟨-, hconst⟩, hterms⟩ := hfit
  have hc : x.constant.testBit row = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hconst (Nat.pow_le_pow_right (by decide) hrow))
  have ht : termsAt val x.terms row = false := by
    unfold termsAt
    refine xorList_eq_false _ fun b hb => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    have := (hterms p hp).1
    simp only [Placement.bitAt, show ¬ (p.destinationLow ≤ row ∧ row < p.destinationLow + p.length)
      by omega, decide_false, Bool.false_and]
  simp [Linear.eval, hc, ht]

/-- A circuit with no misfits: every input expression, public output and assertion fits. -/
theorem fits_of_misfits {s : CircuitBuilder} (h : s.misfits = []) :
    (∀ r < s.regions.size, ∀ x, .expression x ∈ (s.regions[r]!).inputSources.toList →
      s.Fits x = true) ∧ (∀ p ∈ s.publicOutputs.toList, s.Fits p.2 = true) ∧
      ∀ x ∈ s.assertions.toList, s.Fits x = true := by
  simp only [CircuitBuilder.misfits, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.filterMap_eq_nil_iff] at h
  obtain ⟨⟨hr, hp⟩, ha⟩ := h
  refine ⟨fun r hrlt x hx => ?_, fun p hpm => ?_, fun x hx => ?_⟩
  · have := (hr (s.regions[r]!, r) (by
      rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList, Array.getElem?_eq_getElem hrlt,
        getElem!_pos s.regions r hrlt])).2
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    have h2 := this (.expression x, k) (by
      rw [List.mem_zipIdx_iff_getElem?]; simp only; rw [List.getElem?_eq_getElem hk, hkx])
    simp only at h2
    split at h2
    · assumption
    · simp at h2
  · have := hp p hpm
    split at this
    · assumption
    · simp at this
  · obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    have := ha (x, k) (by
      rw [List.mem_zipIdx_iff_getElem?]; simp only; rw [List.getElem?_eq_getElem hk, hkx])
    simp only at this
    split at this
    · assumption
    · simp at this

/-! ## The assignment of an environment -/

/-- What the assembled circuit `F`, with calls living as `H` says, is built from: a log numbered
up to `cnt`, its public terms `ts`, and the checks lowering passed. -/
structure AssemblyFacts (F : CircuitBuilder) (H : Homes) (log : List Entry) (ts : List Term)
    (cnt : Counters) : Prop where
  /-- The replay's invariant holds of `F`, with calls living as `H` says. -/
  inv      : ReplayInv F H
  /-- Every call of the log lives as `CallPlaced` says. -/
  placed   : Entry.PlacedAll F H log
  /-- The log numbers its calls and private inputs in order, up to `cnt`. -/
  num      : Entry.numberedAll {} log = some cnt
  /-- `H` gives a home to every call. -/
  size     : cnt.calls = H.size
  /-- `F` has every private input of the log. -/
  privates : cnt.privateInputs = F.privateInputs.size
  /-- `F`'s public outputs are the terms `ts`, in order, with calls placed as `H` says. -/
  outputs  : F.publicOutputs.toList = ts.zipIdx.map fun (x, j) => (j, x.map H.origin)
  /-- `F`'s public widths are the widths of `ts`. -/
  widths   : F.publicWidths = (ts.map (·.width)).toArray
  /-- Lowering found nothing in `F` that does not fit. -/
  misfits  : F.misfits = []
  /-- Every private input lives in a call input. -/
  homed    : F.privateInputs.all (·.2.isSome) = true
  /-- Each public term reads only the log's calls and private inputs. -/
  reads    : ∀ t ∈ ts, t.Reads cnt.calls cnt.privateInputs = true
  /-- `F`'s assertions are the log's, with calls placed as `H` says. -/
  asserted : F.assertions.toList = (Entry.assertionsAll log).map (·.map H.origin)
  /-- Every term of the log, and each public term, reads only public values that are public
  inputs. -/
  inputs   : ∀ t ∈ Entry.termsAll log ++ ts, t.ReadsPublicInputs ts = true

/-- Two private inputs do not live in one vector. -/
theorem home_inj {F : CircuitBuilder} {H : Homes} (hinv : ReplayInv F H) {p q : Nat}
    {home : InvocationVector} (hp : F.home? p = some home) (hq : F.home? q = some home) :
    p = q := by
  obtain ⟨-, i, hi, hci, hsi⟩ := hinv.homeOK p home hp
  obtain ⟨-, j, hj, hcj, hsj⟩ := hinv.homeOK q home hq
  -- Both are the source of the input whose vector is the home; inputs are distinct.
  have hwf := hinv.chips home.region (hinv.homeOK p home hp).1
  have hnd := (Chip.WellFormed.inputsPlain hwf)
  simp only [Chip.InputsPlain, Bool.and_eq_true, decide_eq_true_eq] at hnd
  have hij : i = j := by
    have := (hnd.1.getElem_inj (xs := (F.regions[home.region]!).chip.inputs.map (·.id))
      (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simp [← hci, ← hcj])
    exact this
  subst hij
  rw [hsi] at hsj
  simpa using hsj

/-- A vector a private input lives in holds that private input's bits. -/
theorem assignmentOf_home {F : CircuitBuilder} {H : Homes} (hinv : ReplayInv F H) (env : Env)
    (ts : List Term) {pid : Nat} {home : InvocationVector} (hh : F.home? pid = some home) :
    (assignmentOf F H env ts).vec home = env (.privateInput pid) := by
  have hlt : pid < F.privateInputs.size := by
    simp only [CircuitBuilder.home?] at hh
    cases hget : F.privateInputs[pid]? with
    | none => simp [hget] at hh
    | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
  simp only [assignmentOf]
  have hfind : (List.range F.privateInputs.size).find? (fun q => F.home? q == some home) =
      some pid := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hh], pid, by simpa using hlt, by simp, fun j hj => ?_⟩
    simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne,
      ne_eq]
    intro he
    have := home_inj hinv he hh; omega
  rw [hfind]

/-- A vector no private input lives in holds its call's bits. -/
theorem assignmentOf_call {F : CircuitBuilder} {H : Homes} (hinv : ReplayInv F H) (env : Env)
    (ts : List Term) {k : Nat} (hk : k < H.toList.length) (id : Nat)
    (hnot : ∀ pid, F.home? pid ≠ some ⟨H.toList[k].1, H.toList[k].2, id⟩) :
    (assignmentOf F H env ts).vec ⟨H.toList[k].1, H.toList[k].2, id⟩ = env (.call k id) := by
  simp only [assignmentOf]
  have hfind : (List.range F.privateInputs.size).find?
      (fun q => F.home? q == some ⟨H.toList[k].1, H.toList[k].2, id⟩) = none := by
    rw [List.find?_eq_none]
    intro q _
    simpa using hnot q
  rw [hfind]
  dsimp only
  rw [show ((H.toList[k].1, H.toList[k].2) : Nat × Nat) = H.toList[k] from rfl,
    findIdx?_of_nodup hinv.nodup hk]

/-- Inputs related segment by segment are related one by one, flattened. -/
theorem flatten_of_inputsAre (env : Env) (k : Nat) :
    ∀ {segments : List Segment} (inputs : Values segments), InputsAre env k segments inputs →
      Forall₂ (fun (p : Nat × Nat) (t : Term) =>
          ∀ row < p.2, env (.call k p.1) row = t.eval env row)
        (Segment.flatten segments) inputs.terms
  | [], (), _ => .nil
  | g :: gs, (xs, rest), ⟨h₁, h₂⟩ => by
    simp only [Segment.flatten, List.flatMap_cons, Values.terms]
    refine Forall₂.append ?_ (flatten_of_inputsAre env k rest h₂)
    exact forall₂_of_getElem (by simp) fun i hi₁ hi₂ row hrow => by
      have := h₁ ⟨i, by simpa using hi₁⟩ row (by simpa using hrow)
      simpa using this

/-- A term renamed to all of private input `pid` is all of it. -/
theorem eval_of_rename_whole (H : Homes) {t : Term} {w pid : Nat}
    (h : t.map H.origin = Linear.whole w (.privateInput pid)) (env : Env) {row : Nat}
    (hrow : row < w) : t.eval env row = env (.privateInput pid) row := by
  obtain ⟨tw, terms, tc⟩ := t
  simp only [Linear.map, Linear.whole, Linear.mk.injEq] at h
  obtain ⟨-, hterms, hconst⟩ := h
  subst hconst
  match terms, hterms with
  | [p], hp =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨src, sl, dl, len⟩ := p
    simp only [Placement.whole, Placement.mk.injEq] at hp
    obtain ⟨hsrc, rfl, rfl, rfl⟩ := hp
    have : src = .privateInput pid := by
      cases src with
      | call k id | publicValue id => simp [Homes.origin] at hsrc
      | privateInput id => simp [Homes.origin] at hsrc; rw [hsrc]
    subst this
    simp [Linear.eval, termsAt, xorList, Placement.bitAt, hrow]
  | [], hp => simp at hp
  | _ :: _ :: _, hp => simp at hp

theorem fit_of_match {o : Option Nat} {n : Nat}
    (h : (match o with | some w => decide (n ≤ w) | none => false) = true) :
    ∃ w, o = some w ∧ n ≤ w := by
  cases o with
  | none => simp at h
  | some w => exact ⟨w, rfl, by simpa using h⟩

/-- The width of an invocation vector, where it exists. -/
theorem originWidth_invocation {F : CircuitBuilder} {v : InvocationVector} {w : Nat}
    (h : F.originWidth? (.invocation v) = some w) :
    v.region < F.regions.size ∧ w = (F.regions[v.region]!).chip.committedWidths.getD v.committed 0
    := by
  simp only [CircuitBuilder.originWidth?] at h
  cases hreg : F.regions[v.region]? with
  | none => simp [hreg] at h
  | some reg =>
    simp only [hreg, Option.bind_some] at h
    have hlt := (Array.getElem?_eq_some_iff.mp hreg).1
    refine ⟨hlt, ?_⟩
    rw [getElem!_pos F.regions v.region hlt, (Array.getElem?_eq_some_iff.mp hreg).2]
    split at h
    · simp [List.getD_eq_getElem?_getD, h]
    · cases h

section Facts

variable {F : CircuitBuilder} {H : Homes} {log : List Entry} {ts : List Term} {cnt : Counters}
  (hf : AssemblyFacts F H log ts cnt)
include hf

/-- Each call lives somewhere: call `k` of the log is a call entry, placed. -/
theorem AssemblyFacts.call_at {k : Nat} (hk : k < H.toList.length) :
    ∃ ce ∈ Entry.callsAll log, ce.k = k ∧ ce.Numbered cnt.calls cnt.privateInputs ∧
      CallPlaced F H ce.T ce.k ce.inputs := by
  obtain ⟨hall, hnum⟩ := numberedAll_calls log {} cnt hf.num
  obtain ⟨ce, hce, hck⟩ := hall k (Nat.zero_le _) (by rw [hf.size]; simpa using hk)
  exact ⟨ce, hce, hck, (hnum ce hce).1, Entry.placedAll_calls log hf.placed ce hce⟩

/-- **A home holds its private input's bits**: the call whose input a private input lives in has
that private input's bits there, below its width. -/
theorem AssemblyFacts.home_bits {env : Env} (hlog : Entry.HoldsAll env log) {pid : Nat}
    {home : InvocationVector} (hh : F.home? pid = some home) :
    ∃ k, ∃ (hk : k < H.toList.length), H.toList[k] = (home.region, home.invocation) ∧
      ∀ i < (F.regions[home.region]!).chip.committedWidth home.committed,
        env (.call k home.committed) i = env (.privateInput pid) i := by
  obtain ⟨hr, i', hi', hci, hsrc⟩ := hf.inv.homeOK pid home hh
  -- The home's invocation is one of its region's.
  have hinvlt : home.invocation < (F.regions[home.region]!).invocations := by
    have hsize := hf.inv.wf home.region hr
    have hlt := (Array.getElem?_eq_some_iff.mp hsrc).1
    rcases Nat.lt_or_ge home.invocation (F.regions[home.region]!).invocations with h | h
    · exact h
    · exfalso
      have := Nat.mul_le_mul_right (F.regions[home.region]!).chip.inputs.length h
      omega
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp
    (hf.inv.covered home.region home.invocation hr hinvlt)
  obtain ⟨ce, hce, rfl, -, hplaced⟩ := hf.call_at hk
  refine ⟨ce.k, hk, hkeq, fun i hi => ?_⟩
  obtain ⟨r, inv, hk', -, hchip, hsrcs⟩ := hplaced H (List.prefix_refl _)
  rw [List.getElem?_eq_getElem hk, hkeq, Option.some.injEq, Prod.mk.injEq] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  revert hi' hci hsrc hi
  rw [hchip]
  intro hi' hci hsrc hi
  obtain ⟨src, hidx, hs⟩ := hsrcs i' hi' (by rw [terms_length]; exact hi')
  rw [hsrc, Option.some.injEq] at hidx
  subst hidx
  rcases hs with hs | ⟨id, hid, hwhole, -⟩
  · cases hs
  · cases hid
    -- The call passes this private input whole, and its input vector holds what it passes.
    have hholds := Entry.holdsAll_calls env log hlog ce hce
    have hfl := (flatten_of_inputsAre env ce.k ce.inputs hholds.2).getElem i'
      (by rw [← (congrArg List.length ce.T.checks.1.1)]; simpa using hi')
      (by rw [terms_length]; exact hi')
    rw [flatten_inputs ce.T hi'] at hfl
    rw [hci] at hi ⊢
    rw [hfl i hi]
    refine eval_of_rename_whole H hwhole env ?_
    simp only [Linear.map] at hwhole ⊢
    rw [input_term_width ce.T ce.inputs hi']; exact hi

/-- An invocation's vector in the assignment is its call's, below its width. -/
theorem AssemblyFacts.vec_eq {env : Env} (hlog : Entry.HoldsAll env log) {k : Nat}
    (hk : k < H.toList.length) (id : Nat) {i : Nat}
    (hi : i < (F.regions[H.toList[k].1]!).chip.committedWidths.getD id 0) :
    (assignmentOf F H env ts).vec ⟨H.toList[k].1, H.toList[k].2, id⟩ i = env (.call k id) i := by
  by_cases hhome : ∃ pid, F.home? pid = some ⟨H.toList[k].1, H.toList[k].2, id⟩
  · obtain ⟨pid, hpid⟩ := hhome
    rw [assignmentOf_home hf.inv env ts hpid]
    obtain ⟨k'', hk'', hkeq, hbits⟩ := hf.home_bits hlog hpid
    have : k'' = k := (hf.inv.nodup.getElem_inj (hi := hk'') (hj := hk)).mp (by rw [hkeq])
    subst this
    exact (hbits i hi).symm
  · rw [assignmentOf_call hf.inv env ts hk id fun pid h => hhome ⟨pid, h⟩]

/-- **A log term means the same under the assignment**: renamed to the assembled circuit's
origins, a term that fits and reads what exists has, under the assignment of `env`, its bits in
`env`. -/
theorem AssemblyFacts.eval_renamed {env : Env} (hlog : Entry.HoldsAll env log) {t : Term}
    (hreads : t.Reads cnt.calls cnt.privateInputs = true)
    (hpublic : t.ReadsPublicInputs ts = true)
    (hfit : F.Fits (t.map H.origin) = true) (row : Nat) :
    (t.map H.origin).eval (F.val (assignmentOf F H env ts)) row = t.eval env row := by
  rw [Arithmetization.eval_rename]
  simp only [Linear.eval]
  congr 1
  refine termsAt_congr (fun p hp => ?_) row
  simp only [CircuitBuilder.Fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfit
  have hpfit := (hfit.2 { p with source := H.origin p.source } (by
    simp only [Linear.map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)).2
  dsimp only at hpfit
  have hr := List.all_eq_true.mp hreads p hp
  intro b hb
  obtain ⟨w, hw, hle⟩ := fit_of_match hpfit
  cases hsrc : p.source with
  | call k' id =>
    rw [hsrc] at hr hw; simp only [decide_eq_true_eq] at hr
    have hk2 : k' < H.size := by rw [← hf.size]; exact hr
    have hk' : k' < H.toList.length := by simpa using hk2
    have horigin : H.origin (.call k' id) =
        .invocation ⟨H.toList[k'].1, H.toList[k'].2, id⟩ := by
      have hget : H.getD k' (0, 0) = H.toList[k'] := by
        rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hk',
          Option.getD_some]
      simp only [Homes.origin, hget]
    rw [horigin] at hw ⊢
    obtain ⟨-, hwid⟩ := originWidth_invocation hw
    exact hf.vec_eq hlog hk' id (by dsimp only at hwid; omega)
  | privateInput pid =>
    rw [hsrc] at hr; simp only [decide_eq_true_eq] at hr
    simp only [Homes.origin, CircuitBuilder.val]
    have hlt : pid < F.privateInputs.size := by rw [← hf.privates]; exact hr
    have hsome : F.privateInputs[pid].2.isSome = true := by
      have := hf.homed
      simp only [Array.all_eq_true] at this
      exact this pid hlt
    cases hh : F.home? pid with
    | none =>
      simp only [CircuitBuilder.home?, Array.getElem?_eq_getElem hlt, Option.bind_some] at hh
      simp [hh] at hsome
    | some home =>
      show (assignmentOf F H env ts).vec home b = _
      rw [assignmentOf_home hf.inv env ts hh]
  | publicValue j =>
    -- A public input, made public as itself: its public value is its bits.
    have hp := List.all_eq_true.mp hpublic p hp
    rw [hsrc] at hp hw
    simp only at hp
    cases hj : ts[j]? with
    | none => rw [hj] at hp; cases hp
    | some u =>
      rw [hj] at hp
      have hu : u = Linear.whole u.width (.publicValue j) := by simpa using hp
      simp only [Homes.origin, CircuitBuilder.val, assignmentOf, hj]
      simp only [Homes.origin, CircuitBuilder.originWidth?, hf.widths] at hw
      have hw' : w = u.width := by
        simp only [List.getElem?_toArray, List.getElem?_map, hj, Option.map_some,
          Option.some.injEq] at hw
        exact hw.symm
      have hb' : b < u.width := by omega
      rw [hu]
      simp only [Linear.whole] at hb' ⊢
      simp only [hb', decide_true, Bool.true_and]
      exact Value.eval_whole env u.width (.publicValue j) hb'

/-- **The assembled circuit holds** under the assignment of an environment the log holds in:
every invocation's chip, and every copy constraint. -/
theorem AssemblyFacts.holds {env : Env} (hlog : Entry.HoldsAll env log) :
    F.Holds (assignmentOf F H env ts) := by
  refine ⟨fun r inv hr hinv => ?_, fun c hc => ?_⟩
  · -- An invocation is a call's, and its chip holds on the call's vectors.
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (hf.inv.covered r inv hr hinv)
    obtain ⟨ce, hce, rfl, -, hplaced⟩ := hf.call_at hk
    obtain ⟨r', inv', hk', -, hchip, -⟩ := hplaced H (List.prefix_refl _)
    rw [List.getElem?_eq_getElem hk, hkeq, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hholds := (Entry.holdsAll_calls env log hlog ce hce).1
    rw [← hchip] at hholds
    refine (Chip.holds_congr (hf.inv.chips r hr) fun id i hi => ?_).mp hholds
    have := hf.vec_eq hlog hk id (i := i) (by rw [hkeq]; exact hi)
    rw [hkeq] at this
    exact this.symm
  · simp only [CircuitBuilder.finish, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with (⟨⟨r, inv⟩, hmem, hc⟩ | ⟨⟨j, e⟩, hmem, hcm⟩) | ⟨x, hmem, rfl⟩
    · -- A call input's copy constraint: the input's vector is the term the call passes.
      rw [hf.inv.order] at hmem
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨ce, hce, rfl, ⟨-, hreads⟩, hplaced⟩ := hf.call_at hk
      obtain ⟨r', inv', hk', hr', hchip, hsrcs⟩ := hplaced H (List.prefix_refl _)
      rw [List.getElem?_eq_getElem hk, hkeq, Option.some.injEq, Prod.mk.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      simp only [CircuitBuilder.callConstraints, List.mem_filterMap] at hc
      obtain ⟨⟨named, i⟩, hni, hc⟩ := hc
      split at hc
      case h_2 => cases hc
      case h_1 e hsrc =>
      cases hc
      rw [List.mem_zipIdx_iff_getElem?] at hni
      simp only at hni
      have hi : i < (F.regions[r]!).chip.inputs.length := (List.getElem?_eq_some_iff.mp hni).1
      have hnamed : named = (F.regions[r]!).chip.inputs[i] :=
        ((List.getElem?_eq_some_iff.mp hni).2).symm
      subst hnamed
      clear hni
      simp only at hsrc
      revert hsrc hi
      rw [hchip]
      intro hi hsrc
      obtain ⟨src, hidx, hs⟩ := hsrcs i hi (by rw [terms_length]; exact hi)
      rw [hsrc, Option.some.injEq] at hidx
      subst hidx
      rcases hs with hs | ⟨_, hs, -⟩
      · cases hs
        have hwidth := input_term_width ce.T ce.inputs hi
        have hfit := (fits_of_misfits hf.misfits).1 r hr' _ (by
          rw [← Array.getElem?_toList] at hsrc
          exact List.mem_of_getElem? hsrc)
        refine holds_equate F _ _ _ _ (fun row hrow => eval_zero_of_fits hfit _ (by
          simp only [Linear.map]; rw [hwidth]; exact hrow)) fun row hrow => ?_
        have hkc : ce.k ≤ cnt.calls := by
          have := hf.size; simp at hk; omega
        have hreads' := Term.Reads.mono (hreads _ (List.getElem_mem
          (l := ce.inputs.terms) (n := i) (by rw [terms_length]; exact hi))) hkc (Nat.le_refl _)
        rw [hf.eval_renamed hlog hreads' (hf.inputs _ (List.mem_append_left _
          (Entry.mem_termsAll_of_call log ce hce _ (List.getElem_mem _)))) hfit row]
        simp only [groundVal]
        -- The input's vector is no home: its source is a term.
        have hnot : ∀ pid, F.home? pid ≠ some ⟨r, inv, ce.T.chip.inputs[i].id⟩ := by
          intro pid hpid
          obtain ⟨-, i', hi', hci, hsrc'⟩ := hf.inv.homeOK pid _ hpid
          have hwf := hf.inv.chips r hr'
          have hnd := Chip.WellFormed.inputsPlain hwf
          simp only [Chip.InputsPlain, Bool.and_eq_true, decide_eq_true_eq] at hnd
          simp only at hci hi' hsrc'
          revert hi' hci hsrc'
          rw [hchip]
          intro hi' hci hsrc'
          rw [hchip] at hnd
          have hii : i' = i := (hnd.1.getElem_inj (xs := ce.T.chip.inputs.map (·.id))
            (hi := by simpa using hi') (hj := by simpa using hi)).mp (by simp [hci])
          subst hii
          rw [hsrc] at hsrc'
          cases hsrc'
        rw [show (⟨r, inv, ce.T.chip.inputs[i].id⟩ : InvocationVector) =
          ⟨H.toList[ce.k].1, H.toList[ce.k].2, ce.T.chip.inputs[i].id⟩ by rw [hkeq],
          assignmentOf_call hf.inv env ts hk _ (by rw [hkeq]; exact hnot)]
        have hholds := (Entry.holdsAll_calls env log hlog ce hce).2
        have hfl := (flatten_of_inputsAre env ce.k ce.inputs hholds).getElem i
          (by rw [← (congrArg List.length ce.T.checks.1.1)]; simpa using hi)
          (by rw [terms_length]; exact hi)
        rw [flatten_inputs ce.T hi] at hfl
        exact hfl row hrow
      · cases hs
    · -- A public output's copy constraint: the public value is its term.
      simp only [CircuitBuilder.publicOutputConstraints] at hcm
      split at hcm
      · simp at hcm
      simp only [List.mem_singleton] at hcm
      subst hcm
      have hmem' := hmem
      rw [hf.outputs, List.mem_map] at hmem'
      obtain ⟨⟨t, j'⟩, htj, hpair⟩ := hmem'
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have hfit := (fits_of_misfits hf.misfits).2.1 _ hmem
      have hj : ts[j']? = some t := by
        rw [List.mem_zipIdx_iff_getElem?] at htj; exact htj
      have ht : t ∈ ts := List.mem_of_getElem? hj
      refine holds_equate F _ _ _ _ (fun row hrow => eval_zero_of_fits hfit _ hrow)
        fun row hrow => ?_
      rw [hf.eval_renamed hlog (hf.reads t ht) (hf.inputs t (List.mem_append_right _ ht)) hfit row]
      simp only [groundVal, assignmentOf, hj]
      simp only [Linear.map] at hrow
      simp [hrow]
    · -- An assertion's copy constraint: the asserted value is zero.
      have hfit := (fits_of_misfits hf.misfits).2.2 _ hmem
      rw [hf.asserted, List.mem_map] at hmem
      obtain ⟨v, hv, rfl⟩ := hmem
      refine holds_assertion F _ _ fun row => ?_
      by_cases hrow : row < v.width
      · rw [hf.eval_renamed hlog (numberedAll_assertions log {} cnt hf.num v hv)
          (hf.inputs v (List.mem_append_left _ (Entry.mem_termsAll_of_assertion log v hv))) hfit
          row]
        exact Entry.holdsAll_assertions env log hlog v hv row hrow
      · exact eval_zero_of_fits hfit _ (by simp only [Linear.map]; omega)

end Facts

/-! ## The assembled circuit, from lowering -/

/-- What the circuit builder holds after a program is assembled, if its circuit lowers; and its
public terms are at most 64 bits. -/
theorem assemblyFacts_of_lower {α : Type} {program : CircuitM α} {publics : α → List Term}
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C) :
    ∃ cnt, AssemblyFacts (assembled program publics).1 (assembled program publics).2
      (program {}).2.2 (publics (program {}).1) cnt ∧
      (assembled program publics).1.finish.PlacementsFit = true ∧
      ∀ t ∈ publics (program {}).1, t.width ≤ 64 := by
  obtain ⟨cnt, hnum, hpub, hin⟩ := log_of_lower hC
  obtain ⟨-, -, ⟨hpw, hpo, hsize, hpriv, hinv, hpl, ha⟩, -⟩ :=
    replayProgram_spec _ _ hnum (fun t ht => (hpub t ht).1) {} (fun _ h => absurd h (by simp)) rfl
  -- What lowering checked of the circuit itself: no misfits, and placements that fit.
  have herr := errors_of_lower hC
  simp only [assemble, List.append_eq_nil_iff] at herr
  obtain ⟨-, hplace, hown⟩ := herr
  have hpfit : (assembled program publics).1.finish.PlacementsFit = true := by
    have he : (assembled program publics).1.finish.errors.isEmpty = true := by
      rw [hown]; rfl
    revert hplace
    rw [he, Bool.true_and]
    cases (assembled program publics).1.finish.PlacementsFit <;> simp
  simp only [CircuitBuilder.finish, List.append_eq_nil_iff] at hown
  exact ⟨cnt, ⟨hinv, hpl, hnum, hsize, hpriv, hpo, hpw, hown.2, privatesHomed_of_lower hC,
    fun t ht => (hpub t ht).2, ha, hin⟩, hpfit, fun t ht => (hpub t ht).1⟩

/-! ## Assembling is complete -/

/-- **Assembling is complete.** If the circuit a program assembles lowers to `C`, then from
private inputs `privates` and public values `publicValues` under which each call's chip holds on
what it computes from what the call passes, and each asserted value is zero
(`Entry.CallsHoldAll`, which `CallsComplete` gives for any bits), the witness generation computes
satisfies `C` on the public input of its public terms' bits: for a public input, public value `j`
made public as itself, `publicValues j` below its width. -/
theorem assemble_complete {α : Type} (program : CircuitM α) (publics : α → List Term)
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C)
    (privates publicValues : Nat → Bits)
    (hcalls : Entry.CallsHoldAll (computedEnv program privates publicValues) (program {}).2.2) :
    C.Satisfies (assembledPublic program publics C privates publicValues)
      (assembledWitness program publics C privates publicValues) := by
  obtain ⟨cnt, hf, hpfit, hw⟩ := assemblyFacts_of_lower hC
  have hlog := holdsAll_computedEnv hf.num privates publicValues hcalls
  have hholds := hf.holds hlog
  -- The assembled circuit is the builder's, finished, with more errors that lowering ruled out.
  have hregions : (assemble program publics).regions = (assembled program publics).1.regions :=
    rfl
  have hcopies : (assemble program publics).copyConstraints =
      (assembled program publics).1.finish.copyConstraints := rfl
  have hwidths : (assemble program publics).publicWidths =
      (assembled program publics).1.publicWidths := rfl
  refine Circuit.lower_complete _ hC (fun r hr => ?_) hpfit (fun j hj => ?_) _
    (fun r inv hr hinv => hholds.1 r inv hr hinv) (fun c hc => hholds.2 c hc)
    (fun j i hi => ?_)
  · have := hf.inv.chips r hr
    rw [getElem!_pos _ r hr] at this
    exact this
  · have hpw : (assemble program publics).publicWidths =
        ((publics (program {}).1).map (·.width)).toArray := hwidths.trans hf.widths
    have hj' : j < (publics (program {}).1).length := by
      have := hj; rw [hpw] at this; simpa using this
    have : (assemble program publics).publicWidths[j] = (publics (program {}).1)[j].width := by
      simp only [hpw, List.getElem_toArray, List.getElem_map]
    rw [this]
    exact hw _ (List.getElem_mem _)
  · rw [hwidths, hf.widths] at hi
    simp only [assignmentOf]
    cases ht : (publics (program {}).1)[j]? with
    | none => rfl
    | some t =>
      simp only [List.getElem?_toArray, List.getElem?_map, ht, Option.map_some,
        Option.getD_some] at hi
      simp [show ¬ (i < t.width) by omega]

/-- A map from invocation vectors to the first of a list's elements that lives in each, built by
inserting from the last: looking a vector up is finding its first element. -/
theorem foldr_insert_find (home : Nat → Option InvocationVector) (v : InvocationVector) :
    ∀ l : List Nat, (l.foldr (fun a (m : Std.HashMap (Nat × Nat × Nat) Nat) =>
        (home a).elim m fun w => m.insert (w.region, w.invocation, w.committed) a) ∅)[
          (v.region, v.invocation, v.committed)]? = l.find? (fun a => home a == some v)
  | [] => by simp
  | a :: l => by
    rw [List.foldr_cons, List.find?_cons]
    cases h : home a with
    | none => simp [foldr_insert_find home v l]
    | some w =>
      simp only [Option.elim_some, Std.HashMap.getElem?_insert, foldr_insert_find home v l]
      by_cases hw : w = v
      · simp [hw]
      · have hk : (w.region, w.invocation, w.committed) ≠ (v.region, v.invocation, v.committed) :=
          fun he => hw (by obtain ⟨⟩ := w; obtain ⟨⟩ := v; simp_all)
        simp [beq_eq_false_iff_ne.mpr hk, beq_eq_false_iff_ne.mpr hw]

/-- A map from a list's elements to the first index of each, built by inserting from the last:
looking an element up is finding its first index. -/
theorem foldr_insert_findIdx (y : Nat × Nat) :
    ∀ (l : List (Nat × Nat)) (i : Nat), ((l.zipIdx i).foldr
        (fun (p : (Nat × Nat) × Nat) (m : Std.HashMap (Nat × Nat) Nat) => m.insert p.1 p.2) ∅)[y]?
      = (l.findIdx? (· == y)).map (· + i)
  | [], _ => by simp
  | a :: l, i => by
    rw [List.zipIdx_cons, List.foldr_cons, Std.HashMap.getElem?_insert,
      foldr_insert_findIdx y l (i + 1), List.findIdx?_cons]
    by_cases h : a = y
    · simp [h]
    · simp [h, Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- The assignment with homes read from maps is `assignmentOf`. -/
theorem assignmentOfMaps_eq (F : CircuitBuilder) (H : Homes) (env : Env) (ts : List Term) :
    assignmentOfMaps F H env ts = assignmentOf F H env ts := by
  simp only [assignmentOfMaps, assignmentOf]
  congr 1
  funext v
  rw [foldr_insert_find, foldr_insert_findIdx]
  cases (List.range F.privateInputs.size).find? (fun pid => F.home? pid == some v) with
  | some pid => rfl
  | none => cases H.toList.findIdx? (· == (v.region, v.invocation)) <;> rfl

/-- **The words computed once are the witness**: what the check programs run is
`assembledWitness`, which `assemble_complete` proves satisfies the lowered circuit. -/
theorem assembledWords_eq {α : Type} {program : CircuitM α} {publics : α → List Term}
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C)
    (privates publicValues : Nat → Bits) :
    assembledWords program publics C (assembledAssignment program publics privates publicValues) =
      Array.ofFn (assembledWitness program publics C privates publicValues) := by
  obtain ⟨c, hnum, -⟩ := log_of_lower hC
  simp only [assembledWords, assembledAssignment, assembledWitness, assignmentOfMaps_eq,
    callsEnv_computeCallsAll_eq hnum]

/-- The public words computed once are `assembledPublic`. -/
theorem assembledPublicWords_eq {α : Type} {program : CircuitM α} {publics : α → List Term}
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C)
    (privates publicValues : Nat → Bits) :
    assembledPublicWords C (assembledAssignment program publics privates publicValues) =
      Array.ofFn (assembledPublic program publics C privates publicValues) := by
  obtain ⟨c, hnum, -⟩ := log_of_lower hC
  simp only [assembledPublicWords, assembledAssignment, assembledPublic, assignmentOfMaps_eq,
    callsEnv_computeCallsAll_eq hnum]

end Arithmetization
