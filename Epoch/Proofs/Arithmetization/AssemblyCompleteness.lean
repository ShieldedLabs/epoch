import Epoch.Proofs.Arithmetization.LogCompleteness
import Epoch.Proofs.Arithmetization.LoweringCompleteness

/-!
# Assembling is complete

What the replay of a log builds, structurally: each call's invocation, in its chip's region, with
its inputs' sources; every invocation some call's, in call order; and every private input living
in an input of a call that takes it whole. So from an environment a log holds in, the assignment
that gives each invocation its call's vectors satisfies the assembled circuit
(`assembled_holds`), and lowering's completeness encodes it as a satisfying witness.
-/

namespace Arithmetization

/-! ## Binding inputs: where private inputs come to live -/

/-- Binding an input gives a private input a home only at its target, when it takes it whole. -/
theorem bindInput_home (target : InvocationVector) (value : LinearExpression) (s : CircuitBuilder)
    (id : Nat) (home : InvocationVector)
    (h : (s.bindInput target value).2.home? id = some home) :
    s.home? id = some home ∨
      (home = target ∧ (s.bindInput target value).1 = .privateInput id) := by
  simp only [CircuitBuilder.bindInput] at h ⊢
  cases hw : value.asWholePrivate with
  | none => simp only [hw] at h; exact .inl h
  | some id' =>
    simp only [hw] at h ⊢
    cases hp : s.privateInputs[id']? with
    | none => simp only [hp] at h; exact .inl h
    | some entry =>
      obtain ⟨width, home'⟩ := entry
      cases home' with
      | some h' => simp only [hp] at h; exact .inl h
      | none =>
        simp only [hp] at h ⊢
        split at h
        · next hwidth =>
          simp only [hwidth, ↓reduceIte]
          have hlt : id' < s.privateInputs.size := (Array.getElem?_eq_some_iff.mp hp).1
          by_cases hid : id = id'
          · subst hid
            simp [CircuitBuilder.home?, Array.getElem?_setIfInBounds_self_of_lt hlt] at h
            exact .inr ⟨h.symm, rfl⟩
          · left
            simp only [CircuitBuilder.home?, Array.set!_eq_setIfInBounds,
              Array.getElem?_setIfInBounds_ne (Ne.symm hid)] at h
            exact h
        · exact .inl h

/-- Binding a call's inputs gives private inputs homes only at its targets, each where its
source is that private input. -/
theorem run_bindInputs_home (target : Nat → InvocationVector) :
    ∀ (pairs : List (NamedVector × LinearExpression)) (s : CircuitBuilder),
      let r := (pairs.mapM fun (p : NamedVector × LinearExpression) =>
        bindInput (target p.1.id) p.2).run s
      ∀ id home, r.2.home? id = some home → s.home? id = some home ∨
        ∃ k, ∃ (h₁ : k < r.1.length) (h₂ : k < pairs.length),
          home = target pairs[k].1.id ∧ r.1[k] = .privateInput id
  | [], s => by
    dsimp only; rw [run_mapM_nil]; exact fun _ _ h => .inl h
  | (named, value) :: pairs, s => by
    dsimp only
    intro id home h
    rw [run_mapM_cons, run_bindInput] at h ⊢
    have ih := run_bindInputs_home target pairs (s.bindInput (target named.id) value).2 id home h
    rcases ih with ih | ⟨k, h₁, h₂, hk, hsrc⟩
    · rcases bindInput_home (target named.id) value s id home ih with h0 | ⟨hh, hsrc⟩
      · exact .inl h0
      · exact .inr ⟨0, by simp, by simp, hh, by simpa using hsrc⟩
    · exact .inr ⟨k + 1, by simpa using h₁, by simpa using h₂, by simpa using hk,
        by simpa using hsrc⟩

/-! ## A call of a region -/

/-- **What a call of a region builds**: its invocation, the next in call order, whose input
sources are its inputs', and the homes it gives private inputs, at its inputs that take them. -/
theorem callRegion_struct (region : Nat) (chip : Chip) (inputs : List LinearExpression)
    (s : CircuitBuilder) (hwf : s.WF) (hr : region < s.regions.size)
    (hchip : (s.regions[region]!).chip = chip) (hlen : inputs.length = chip.inputs.length)
    (hw : ∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length),
      inputs[k].width = chip.committedWidth chip.inputs[k].id) :
    let inv := (s.regions[region]!).invocations
    let t := ((Internal.callRegion region inputs).run s).2
    t.WF ∧ s.Grows t ∧ t.regions.size = s.regions.size ∧
      t.invocationOrder = s.invocationOrder.push (region, inv) ∧
      t.publicOutputs = s.publicOutputs ∧ t.publicWidths = s.publicWidths ∧
      t.privateInputs.size = s.privateInputs.size ∧
      (∀ r, (t.regions[r]!).invocations =
        if r = region then inv + 1 else (s.regions[r]!).invocations) ∧
      (∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length), ∃ src,
        (t.regions[region]!).inputSources[inv * chip.inputs.length + k]? = some src ∧
        SourceOf t ⟨region, inv, chip.inputs[k].id⟩ inputs[k] src) ∧
      (∀ id home, t.home? id = some home → s.home? id = some home ∨
        ∃ k, ∃ (h₁ : k < chip.inputs.length), home = ⟨region, inv, chip.inputs[k].id⟩ ∧
          (t.regions[region]!).inputSources[inv * chip.inputs.length + k]? =
            some (.privateInput id)) := by
  dsimp only
  rw [run_callRegion]
  dsimp only
  generalize hR0 : s.regions[region]! = R0 at hchip ⊢
  subst hchip
  have hwidths : inputs.map (·.width) = R0.chip.inputs.map (R0.chip.committedWidth ·.id) :=
    List.ext_getElem (by simp [hlen]) fun k h₁ h₂ => by
      simpa using hw k (by simpa using h₂) (by simpa using h₁)
  rw [bindInputs, ite_eq_left_of_eq_true _ _ (eq_true hwidths)]
  obtain ⟨qr, qp, qo, qi, qs, qh, qlen, qsrc⟩ :=
    run_bindInputs (fun c => ⟨region, R0.invocations, c⟩) (R0.chip.inputs.zip inputs) s
  have qhome := run_bindInputs_home (fun c => ⟨region, R0.invocations, c⟩)
    (R0.chip.inputs.zip inputs) s
  generalize hq : ((R0.chip.inputs.zip inputs).mapM fun p =>
    bindInput ⟨region, R0.invocations, p.1.id⟩ p.2).run s = q at qr qp qo qi qs qh qlen qsrc qhome
  have hzip : (R0.chip.inputs.zip inputs).length = R0.chip.inputs.length := by simp [hlen]
  have hsrcsize : R0.inputSources.size = R0.invocations * R0.chip.inputs.length := by
    have := hwf region hr; rwa [hR0] at this
  have hR0' : s.regions[region] = R0 := by rw [← getElem!_pos s.regions region hr]; exact hR0
  have hnew : (q.2.regions.modify region fun r' =>
      { r' with inputSources := r'.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 })[region]! =
      { R0 with inputSources := R0.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 } := by
    rw [getElem!_modify, qr]
    simp [show region = region ∧ region < s.regions.size from ⟨rfl, hr⟩, hR0']
  have hold : ∀ r, r ≠ region → (q.2.regions.modify region fun r' =>
      { r' with inputSources := r'.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 })[r]! = s.regions[r]! := by
    intro r hne
    rw [getElem!_modify, qr]
    simp [Ne.symm hne]
  have hsize : (q.2.regions.modify region fun r' =>
      { r' with inputSources := r'.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 }).size = s.regions.size := by simp [qr]
  -- Source `k` sits after the sources of the invocations before.
  have hidx : ∀ k (hk : k < q.1.length),
      (R0.inputSources ++ q.1.toArray)[R0.invocations * R0.chip.inputs.length + k]? =
        some q.1[k] := by
    intro k hk
    rw [← Array.getElem?_toList, Array.toList_append,
      List.getElem?_append_right (by simp [hsrcsize]), Array.length_toList, hsrcsize,
      Nat.add_sub_cancel_left, Array.getElem?_toList, List.getElem?_toArray,
      List.getElem?_eq_getElem hk]
  refine ⟨?wf, ?grows, hsize, by rw [qi], by simp [qo], qp, qs, fun r => ?_, fun k h₁ h₂ => ?_,
    fun id home hh => ?_⟩
  case wf =>
    intro r hrlt
    rw [hsize] at hrlt
    by_cases hre : r = region
    · subst hre; rw [hnew]; simp [hsrcsize, qlen, hzip, Nat.succ_mul]
    · rw [hold r hre]; exact hwf r hrlt
  case grows =>
    refine ⟨by rw [hsize]; exact Nat.le_refl _, fun r hrlt => ?_, by simp [qo], qh, by simp [qi]⟩
    by_cases hre : r = region
    · subst hre; rw [hnew, hR0]
      exact ⟨rfl, Nat.le_succ _, by simp⟩
    · rw [hold r hre]; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩
  · by_cases hre : r = region
    · subst hre; rw [hnew]; simp
    · rw [hold r hre]; simp [hre]
  · have hk : k < (R0.chip.inputs.zip inputs).length := by rw [hzip]; exact h₁
    have hsrc := qsrc k (by rw [qlen]; exact hk) hk
    simp only [List.getElem_zip] at hsrc
    refine ⟨q.1[k]'(by rw [qlen]; exact hk), by rw [hnew]; exact hidx k _, ?_⟩
    exact hsrc
  · rcases qhome id home hh with h0 | ⟨k, h₁, h₂, hk, hsrc⟩
    · exact .inl h0
    · refine .inr ⟨k, by rw [hzip] at h₂; exact h₂, by simpa using hk, ?_⟩
      rw [hnew, hidx k h₁, hsrc]

/-! ## What the replay keeps -/

/-- What the circuit builder holds while a log is replayed into it, with `homes` where each call
so far lives: its invocations are the calls', in call order, each once, every region's chip is
well formed, and every private input lives in a call input whose source is that private input. -/
structure ReplayInv (s : CircuitBuilder) (homes : Homes) : Prop where
  wf      : s.WF
  order   : s.invocationOrder.toList = homes.toList
  inRange : ∀ p ∈ homes.toList, p.1 < s.regions.size ∧ p.2 < (s.regions[p.1]!).invocations
  covered : ∀ r inv, r < s.regions.size → inv < (s.regions[r]!).invocations →
    (r, inv) ∈ homes.toList
  nodup   : homes.toList.Nodup
  chips   : ∀ r < s.regions.size, (s.regions[r]!).chip.WellFormed = true
  homeOK  : ∀ id home, s.home? id = some home → home.region < s.regions.size ∧
    ∃ i, ∃ (hi : i < (s.regions[home.region]!).chip.inputs.length),
      home.committed = (s.regions[home.region]!).chip.inputs[i].id ∧
      (s.regions[home.region]!).inputSources[home.invocation *
        (s.regions[home.region]!).chip.inputs.length + i]? = some (.privateInput id)

theorem replayInv_empty : ReplayInv {} #[] where
  wf := fun _ h => absurd h (by simp)
  order := rfl
  inRange := fun _ h => absurd h (by simp)
  covered := fun _ _ h => absurd h (by simp)
  nodup := List.nodup_nil
  chips := fun _ h => absurd h (by simp)
  homeOK := fun id _ h => by simp [CircuitBuilder.home?] at h

/-- A home's input source, in a state the builder grows into. -/
theorem homeOK_grow {s t : CircuitBuilder} (hG : s.Grows t) {id : Nat} {home : InvocationVector}
    (h : home.region < s.regions.size ∧
      ∃ i, ∃ (hi : i < (s.regions[home.region]!).chip.inputs.length),
        home.committed = (s.regions[home.region]!).chip.inputs[i].id ∧
        (s.regions[home.region]!).inputSources[home.invocation *
          (s.regions[home.region]!).chip.inputs.length + i]? = some (.privateInput id)) :
    home.region < t.regions.size ∧
      ∃ i, ∃ (hi : i < (t.regions[home.region]!).chip.inputs.length),
        home.committed = (t.regions[home.region]!).chip.inputs[i].id ∧
        (t.regions[home.region]!).inputSources[home.invocation *
          (t.regions[home.region]!).chip.inputs.length + i]? = some (.privateInput id) := by
  obtain ⟨hr, i, hi, hc, hsrc⟩ := h
  obtain ⟨hchip, -, hpre⟩ := hG.region _ hr
  refine ⟨Nat.lt_of_lt_of_le hr hG.regions, i, by rw [hchip]; exact hi, by simp [hchip, hc], ?_⟩
  rw [hchip, ← Array.getElem?_toList]
  exact getElem?_of_prefix hpre (by rw [Array.getElem?_toList]; exact hsrc)

/-- A private input taken: nothing else changes, and it lives nowhere yet. -/
theorem replayInv_privateInput {s : CircuitBuilder} {homes : Homes} (h : ReplayInv s homes)
    (w : Nat) : ReplayInv ((Internal.privateInput w).run s).2 homes := by
  rw [run_privateInput]
  refine ⟨h.wf, h.order, h.inRange, h.covered, h.nodup, h.chips, fun id home hh => ?_⟩
  apply h.homeOK id home
  simp only [CircuitBuilder.home?] at hh ⊢
  rw [Array.getElem?_push] at hh
  split at hh
  · simp at hh
  · exact hh

/-- The region of a typed chip, found or added: the replay's invariant holds, and only a new
region, with no invocations, is added. -/
theorem regionOf_struct (T : TypedChip) {s : CircuitBuilder} {homes : Homes}
    (h : ReplayInv s homes) :
    let p := (regionOf T).run s
    p.1 < p.2.regions.size ∧ (p.2.regions[p.1]!).chip = T.chip ∧ s.Grows p.2 ∧
      ReplayInv p.2 homes ∧ p.2.invocationOrder = s.invocationOrder ∧
      p.2.publicOutputs = s.publicOutputs ∧ p.2.publicWidths = s.publicWidths ∧
      p.2.privateInputs = s.privateInputs ∧
      ∀ r < s.regions.size, p.2.regions[r]! = s.regions[r]! := by
  dsimp only
  rw [run_regionOf]
  split
  next region hfind =>
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
    simp only [beq_iff_eq] at hp
    exact ⟨hlt, by rw [getElem!_pos s.regions region hlt]; exact hp,
      CircuitBuilder.Grows.refl s, h, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  next =>
    have hold : ∀ r < s.regions.size,
        (s.regions.push ⟨T.name, T.chip, 0, #[]⟩)[r]! = s.regions[r]! := fun r hr => by
      rw [getElem!_pos _ r (by simp; omega), Array.getElem_push_lt hr, getElem!_pos _ r hr]
    have hnew : (s.regions.push ⟨T.name, T.chip, 0, #[]⟩)[s.regions.size]! =
        ⟨T.name, T.chip, 0, #[]⟩ := by
      rw [getElem!_pos _ _ (by simp)]; simp
    have hcases : ∀ r < s.regions.size + 1, r < s.regions.size ∨ r = s.regions.size := by
      intro r hr; omega
    refine ⟨by simp, by rw [hnew], ⟨by simp, fun r hr => ?_, List.prefix_refl _,
      fun _ _ h => h, List.prefix_refl _⟩, ⟨fun r hr => ?_, h.order, fun p hp => ?_,
      fun r inv hr hinv => ?_, h.nodup, fun r hr => ?_, fun id home hh => ?_⟩,
      rfl, rfl, rfl, rfl, hold⟩
    · rw [hold r hr]; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩
    · simp only [Array.size_push] at hr
      rcases hcases r hr with hr | rfl
      · rw [hold r hr]; exact h.wf r hr
      · rw [hnew]; simp
    · obtain ⟨h1, h2⟩ := h.inRange p hp
      exact ⟨by simp; omega, by rw [hold _ h1]; exact h2⟩
    · simp only [Array.size_push] at hr
      rcases hcases r hr with hr | rfl
      · rw [hold r hr] at hinv; exact h.covered r inv hr hinv
      · rw [hnew] at hinv; simp at hinv
    · simp only [Array.size_push] at hr
      rcases hcases r hr with hr | rfl
      · rw [hold r hr]; exact h.chips r hr
      · rw [hnew]; exact T.checks.2.1
    · obtain ⟨hr, rest⟩ := h.homeOK id home hh
      refine ⟨by simp; omega, ?_⟩
      rw [hold _ hr]; exact rest

/-- **A replayed call**: its home is the next invocation of its chip's region, whose inputs'
sources are what it passes, and the replay's invariant holds with it added. -/
theorem replayCall_inv (T : TypedChip) (inputs : List LinearExpression)
    (hlen : inputs.length = T.chip.inputs.length)
    (hw : ∀ k (h₁ : k < T.chip.inputs.length) (h₂ : k < inputs.length),
      inputs[k].width = T.chip.committedWidth T.chip.inputs[k].id)
    {s : CircuitBuilder} {homes : Homes} (h : ReplayInv s homes) :
    let p := (replayCall T inputs).run s
    ReplayInv p.2 (homes.push p.1) ∧ s.Grows p.2 ∧ p.1.1 < p.2.regions.size ∧
      (p.2.regions[p.1.1]!).chip = T.chip ∧ p.2.publicOutputs = s.publicOutputs ∧
      p.2.publicWidths = s.publicWidths ∧ p.2.privateInputs.size = s.privateInputs.size ∧
      ∀ k (h₁ : k < T.chip.inputs.length) (h₂ : k < inputs.length), ∃ src,
        (p.2.regions[p.1.1]!).inputSources[p.1.2 * T.chip.inputs.length + k]? = some src ∧
        SourceOf p.2 ⟨p.1.1, p.1.2, T.chip.inputs[k].id⟩ inputs[k] src := by
  obtain ⟨hr, hchip, hG1, h1, hio1, hpo1, hpw1, hpi1, -⟩ := regionOf_struct T h
  generalize hp1 : (regionOf T).run s = p1 at hr hchip hG1 h1 hio1 hpo1 hpw1 hpi1
  obtain ⟨region, t1⟩ := p1
  dsimp only at hr hchip hG1 h1 hio1 hpo1 hpw1 hpi1
  have hrun : (replayCall T inputs).run s =
      ((region, (t1.regions[region]!).invocations),
        ((Internal.callRegion region inputs).run t1).2) := by
    rw [run_replayCall, hp1]
    have : t1.regions.getD region default = t1.regions[region]! := by
      rw [getElem!_pos t1.regions region hr]; simp [Array.getD, hr]
    simp only [this]; rfl
  rw [hrun]
  dsimp only
  obtain ⟨hwf2, hG2, hsize2, hio2, hpo2, hpw2, hpi2, hinv2, hsrc2, hhome2⟩ :=
    callRegion_struct region T.chip inputs t1 h1.wf hr hchip hlen hw
  generalize hinv : (t1.regions[region]!).invocations = inv at hio2 hinv2 hsrc2 hhome2
  generalize ht2 : ((Internal.callRegion region inputs).run t1).2 = t2 at *
  have hchip2 : ∀ r < t1.regions.size, (t2.regions[r]!).chip = (t1.regions[r]!).chip :=
    fun r hrlt => (hG2.region r hrlt).1
  have hmono : ∀ r : Nat, (t1.regions[r]!).invocations ≤ (t2.regions[r]!).invocations :=
      fun r => by
    rw [hinv2 r]
    by_cases hre : r = region
    · subst hre; simp [hinv]
    · simp [hre]
  refine ⟨⟨hwf2, ?_, fun p hp => ?_, fun r i hr' hi => ?_, ?_, fun r hr' => ?_,
    fun id home hh => ?_⟩, hG1.trans hG2, by rw [hsize2]; exact hr,
    by rw [hchip2 _ hr]; exact hchip,
    hpo2.trans hpo1, hpw2.trans hpw1, hpi2.trans (by rw [hpi1]), fun k h₁ h₂ => ?_⟩
  · rw [hio2, Array.toList_push, h1.order, Array.toList_push]
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨h1', h2'⟩ := h1.inRange p hp
      exact ⟨by rw [hsize2]; exact h1', Nat.lt_of_lt_of_le h2' (hmono _)⟩
    · refine ⟨by rw [hsize2]; exact hr, ?_⟩
      rw [hinv2 region]; simp
  · rw [Array.toList_push, List.mem_append, List.mem_singleton]
    rw [hsize2] at hr'
    rw [hinv2 r] at hi
    by_cases hre : r = region
    · subst hre
      simp only [↓reduceIte] at hi
      rcases Nat.lt_or_ge i inv with hlt | hge
      · exact .inl (h1.covered r i hr' (by rw [hinv]; exact hlt))
      · exact .inr (by rw [show i = inv by omega])
    · simp only [hre, ↓reduceIte] at hi
      exact .inl (h1.covered r i hr' hi)
  · rw [Array.toList_push, List.nodup_append]
    refine ⟨h1.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    intro hxy
    subst hxy
    have := (h1.inRange _ hx).2
    simp only at this
    omega
  · rw [hsize2] at hr'; rw [hchip2 r hr']; exact h1.chips r hr'
  · rcases hhome2 id home hh with hold | ⟨k, hk, rfl, hsrc⟩
    · exact homeOK_grow hG2 (h1.homeOK id home hold)
    · refine ⟨by rw [hsize2]; exact hr, k, by rw [hchip2 _ hr, hchip]; exact hk, by
        simp only [hchip2 _ hr, hchip], ?_⟩
      simp only [hchip2 _ hr, hchip]; exact hsrc
  · obtain ⟨src, hidx, hsrc⟩ := hsrc2 k h₁ h₂
    exact ⟨src, hidx, hsrc⟩

/-! ## Where each call lives -/

/-- Call `k` of chip `T` with `inputs` lives, under any homes extending `H`, in an invocation of a
region of its chip whose input sources are what it passes. -/
def CallPlaced (t : CircuitBuilder) (H : Homes) (T : TypedChip) (k : Nat)
    (inputs : Values T.interface.inputs) : Prop :=
  ∀ H' : Homes, H.toList <+: H'.toList → ∃ r inv, H'.toList[k]? = some (r, inv) ∧
    r < t.regions.size ∧ (t.regions[r]!).chip = T.chip ∧
    ∀ i (h₁ : i < T.chip.inputs.length) (h₂ : i < inputs.terms.length), ∃ src,
      (t.regions[r]!).inputSources[inv * T.chip.inputs.length + i]? = some src ∧
      SourceOf t ⟨r, inv, T.chip.inputs[i].id⟩ (inputs.terms[i].rename H'.origin) src

theorem CallPlaced.grow {t F : CircuitBuilder} {H H₂ : Homes} {T : TypedChip} {k : Nat}
    {inputs : Values T.interface.inputs} (h : CallPlaced t H T k inputs) (hG : t.Grows F)
    (hH : H.toList <+: H₂.toList) : CallPlaced F H₂ T k inputs := by
  intro H' hH'
  obtain ⟨r, inv, hk, hr, hchip, hsrc⟩ := h H' (hH.trans hH')
  obtain ⟨hc, -, hpre⟩ := hG.region r hr
  refine ⟨r, inv, hk, Nat.lt_of_lt_of_le hr hG.regions, by rw [hc]; exact hchip,
    fun i h₁ h₂ => ?_⟩
  obtain ⟨src, hidx, hs⟩ := hsrc i h₁ h₂
  refine ⟨src, ?_, SourceOf.grow hG.homes hs⟩
  rw [← Array.getElem?_toList]
  exact getElem?_of_prefix hpre (by rw [Array.getElem?_toList]; exact hidx)

mutual
/-- Every call of entry `e` lives as `CallPlaced` says. -/
def Entry.Placed (t : CircuitBuilder) (H : Homes) : Entry → Prop
  | .privateInput .. => True
  | .call T k inputs => CallPlaced t H T k inputs
  | .composite _ entries => Entry.PlacedAll t H entries

/-- Every call of `entries` lives as `CallPlaced` says. -/
def Entry.PlacedAll (t : CircuitBuilder) (H : Homes) : List Entry → Prop
  | [] => True
  | e :: es => e.Placed t H ∧ Entry.PlacedAll t H es
end

mutual
theorem Entry.Placed.grow {t F : CircuitBuilder} {H H₂ : Homes} (hG : t.Grows F)
    (hH : H.toList <+: H₂.toList) : ∀ e : Entry, e.Placed t H → e.Placed F H₂
  | .privateInput .., _ => trivial
  | .call .., h => CallPlaced.grow h hG hH
  | .composite _ entries, h => Entry.PlacedAll.grow hG hH entries h

theorem Entry.PlacedAll.grow {t F : CircuitBuilder} {H H₂ : Homes} (hG : t.Grows F)
    (hH : H.toList <+: H₂.toList) : ∀ es : List Entry, Entry.PlacedAll t H es →
      Entry.PlacedAll F H₂ es
  | [], _ => trivial
  | e :: es, h => ⟨Entry.Placed.grow hG hH e h.1, Entry.PlacedAll.grow hG hH es h.2⟩
end

/-- A term that reads only calls `homes` places is renamed alike by homes that extend it. -/
theorem rename_of_prefix {homes H : Homes} (h : homes.toList <+: H.toList) {t : Term}
    {privates : Nat} (hr : t.Reads homes.size privates = true) :
    t.rename H.origin = t.rename homes.origin := by
  simp only [Term.rename]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have := List.all_eq_true.mp hr p hp
  cases hsrc : p.source with
  | call k id =>
    rw [hsrc] at this; simp only [decide_eq_true_eq] at this
    simp [origin_of_prefix h this]
  | privateInput id => simp [Homes.origin]

/-- Recording a scope changes nothing the replay keeps. -/
theorem ReplayInv.scopes {s : CircuitBuilder} {homes : Homes} (h : ReplayInv s homes)
    (x : Array Scope) : ReplayInv { s with scopes := x } homes :=
  ⟨h.wf, h.order, h.inRange, h.covered, h.nodup, h.chips, h.homeOK⟩

theorem grows_scopes (s : CircuitBuilder) (x : Array Scope) :
    s.Grows { s with scopes := x } :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun _ _ h => h, List.prefix_refl _⟩

theorem run_internalComposite {α : Type} (name : String) (body : AssemblyM α)
    (s : CircuitBuilder) :
    (Internal.composite name body).run s = ((body.run s).1, { (body.run s).2 with
      scopes := (body.run s).2.scopes.push ⟨name, s.extent, (body.run s).2.extent⟩ }) := rfl

mutual
/-- **Replaying an entry**, structurally: the replay's invariant holds after it, and each call
it makes lives as `CallPlaced` says. -/
theorem replay_inv : ∀ (e : Entry) (homes : Homes) (c c' : Counters), e.numbered c = some c' →
    ∀ s : CircuitBuilder, ReplayInv s homes → c.calls = homes.size →
      c.privateInputs = s.privateInputs.size →
      let p := (e.replay homes).run s
      ReplayInv p.2 p.1 ∧ s.Grows p.2 ∧ homes.toList <+: p.1.toList ∧ c'.calls = p.1.size ∧
        c'.privateInputs = p.2.privateInputs.size ∧ p.2.publicOutputs = s.publicOutputs ∧
        p.2.publicWidths = s.publicWidths ∧ e.Placed p.2 p.1
  | .privateInput id w, homes, c, c', h, s, hinv, hc, hp => by
    simp only [Entry.numbered] at h
    split at h
    case isFalse => cases h
    case isTrue hid =>
    cases h
    dsimp only
    have hrun : (Entry.replay homes (.privateInput id w)).run s =
        (homes, ((Internal.privateInput w).run s).2) := rfl
    rw [hrun]
    refine ⟨replayInv_privateInput hinv w, ?_, List.prefix_refl _, hc, ?_, rfl, rfl, trivial⟩
    · rw [run_privateInput]
      exact ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩,
        List.prefix_refl _, fun _ _ h => home?_push s _ h, List.prefix_refl _⟩
    · rw [run_privateInput]; simp [hid, hp]
  | .call T k inputs, homes, c, c', h, s, hinv, hc, hp => by
    simp only [Entry.numbered] at h
    split at h
    case isFalse => cases h
    case isTrue hk =>
    cases h
    obtain ⟨hk, hreads⟩ := hk
    dsimp only
    have hwidths : (inputs.terms.map (·.rename homes.origin)).map (·.width) =
        T.chip.inputs.map fun n => T.chip.committedWidth n.id := by
      rw [List.map_map]
      show inputs.terms.map (·.width) = _
      rw [widths_terms, ← T.checks.1.1, List.map_map]; rfl
    have hlen : (inputs.terms.map (·.rename homes.origin)).length = T.chip.inputs.length := by
      simpa using congrArg List.length hwidths
    obtain ⟨hinv', hG, hr, hchip, hpo, hpw, hpi, hsrc⟩ :=
      replayCall_inv T _ hlen (fun i h₁ h₂ => by
        have := congrArg (·[i]?) hwidths
        simp only [List.getElem?_map, List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem h₁,
          Option.map_some, Option.some.injEq] at this
        simpa using this) hinv
    generalize hq : (replayCall T (inputs.terms.map (·.rename homes.origin))).run s = q
      at hinv' hG hr hchip hpo hpw hpi hsrc
    obtain ⟨home, t⟩ := q
    dsimp only at hinv' hG hr hchip hpo hpw hpi hsrc
    have hrun : (Entry.replay homes (.call T k inputs)).run s = (homes.push home, t) := by
      simp only [Entry.replay]
      show (replayCall T _ >>= fun home => pure (homes.push home)).run s = _
      rw [StateT.run_bind, hq]; rfl
    rw [hrun]
    refine ⟨hinv', hG, by simp, by simp [hk, hc], by rw [hpi, hp], hpo, hpw, fun H' hH' => ?_⟩
    have hkH : H'.toList[k]? = some home := by
      refine getElem?_of_prefix hH' ?_
      simp [hk, hc]
    refine ⟨home.1, home.2, hkH, hr, hchip, fun i h₁ h₂ => ?_⟩
    obtain ⟨src, hidx, hs⟩ := hsrc i h₁ (by simpa using h₂)
    refine ⟨src, hidx, ?_⟩
    have hpre : homes.toList <+: H'.toList := (List.prefix_append _ _).trans (by simpa using hH')
    have hr' := List.all_eq_true.mp hreads _ (List.getElem_mem h₂)
    rw [hc] at hr'
    rw [rename_of_prefix hpre hr']
    simpa using hs
  | .composite name entries, homes, c, c', h, s, hinv, hc, hp => by
    simp only [Entry.numbered] at h
    dsimp only
    simp only [Entry.replay]
    rw [run_internalComposite]
    obtain ⟨i, g, pr, k, q, o, w, pl⟩ := replayAll_inv entries homes c c' h s hinv hc hp
    exact ⟨i.scopes _, g.trans (grows_scopes _ _), pr, k, q, o, w,
      Entry.PlacedAll.grow (grows_scopes _ _) (List.prefix_refl _) entries pl⟩

/-- `replay_inv`, over a list. -/
theorem replayAll_inv : ∀ (es : List Entry) (homes : Homes) (c c' : Counters),
    Entry.numberedAll c es = some c' →
    ∀ s : CircuitBuilder, ReplayInv s homes → c.calls = homes.size →
      c.privateInputs = s.privateInputs.size →
      let p := (Entry.replayAll homes es).run s
      ReplayInv p.2 p.1 ∧ s.Grows p.2 ∧ homes.toList <+: p.1.toList ∧ c'.calls = p.1.size ∧
        c'.privateInputs = p.2.privateInputs.size ∧ p.2.publicOutputs = s.publicOutputs ∧
        p.2.publicWidths = s.publicWidths ∧ Entry.PlacedAll p.2 p.1 es
  | [], homes, c, c', h, s, hinv, hc, hp => by
    simp only [Entry.numberedAll, Option.some.injEq] at h
    subst h
    exact ⟨hinv, CircuitBuilder.Grows.refl s, List.prefix_refl _, hc, hp, rfl, rfl, trivial⟩
  | e :: es, homes, c, c', h, s, hinv, hc, hp => by
    simp only [Entry.numberedAll] at h
    cases h₁ : e.numbered c with
    | none => rw [h₁] at h; cases h
    | some c₁ =>
    rw [h₁] at h
    simp only [Option.bind_some] at h
    obtain ⟨i₁, g₁, p₁, k₁, q₁, o₁, w₁, pl₁⟩ := replay_inv e homes c c₁ h₁ s hinv hc hp
    generalize hr₁ : (e.replay homes).run s = r₁ at i₁ g₁ p₁ k₁ q₁ o₁ w₁ pl₁
    obtain ⟨homes₁, t₁⟩ := r₁
    dsimp only at i₁ g₁ p₁ k₁ q₁ o₁ w₁ pl₁
    obtain ⟨i₂, g₂, p₂, k₂, q₂, o₂, w₂, pl₂⟩ := replayAll_inv es homes₁ c₁ c' h t₁ i₁ k₁ q₁
    have hrun : (Entry.replayAll homes (e :: es)).run s = (Entry.replayAll homes₁ es).run t₁ := by
      simp only [Entry.replayAll]
      rw [StateT.run_bind, hr₁]; rfl
    dsimp only
    rw [hrun]
    exact ⟨i₂, g₁.trans g₂, p₁.trans p₂, k₂, q₂, o₂.trans o₁, w₂.trans w₁,
      Entry.Placed.grow g₂ p₂ e pl₁, pl₂⟩
end

/-! ## The calls of a log -/

/-- A call of a log: its chip, its number and what it passes. -/
structure CallEntry where
  T      : TypedChip
  k      : Nat
  inputs : Values T.interface.inputs

mutual
/-- The calls of entry `e`. -/
def Entry.calls : Entry → List CallEntry
  | .privateInput .. => []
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
  | .privateInput .., _ => fun _ h => by simp [Entry.calls] at h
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
  | .privateInput .., _ => fun _ h => by simp [Entry.calls] at h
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

theorem numbered_privates_le' : ∀ (e : Entry), (∀ (c c' : Counters), e.numbered c = some c' →
    c.privateInputs ≤ c'.privateInputs) := by
  intro e
  induction e using Entry.rec (motive_2 := fun es => ∀ c c', Entry.numberedAll c es = some c' →
    c.privateInputs ≤ c'.privateInputs) with
  | privateInput id w =>
    intro c c' h
    simp only [Entry.numbered] at h
    split at h
    · next hid => cases h; simp; omega
    · cases h
  | call T k inputs =>
    intro c c' h
    simp only [Entry.numbered] at h
    split at h
    · cases h; exact Nat.le_refl _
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
    have hle := numberedAll_calls_le es c₁ c' h
    refine ⟨fun k h1 h2 => ?_, fun ce hce => ?_⟩
    · rcases Nat.lt_or_ge k c₁.calls with hlt | hge
      · obtain ⟨ce, hce, hk⟩ := a₁ k h1 hlt
        exact ⟨ce, by simp [Entry.callsAll, hce], hk⟩
      · obtain ⟨ce, hce, hk⟩ := a₂ k hge h2
        exact ⟨ce, by simp [Entry.callsAll, hce], hk⟩
    · simp only [Entry.callsAll, List.mem_append] at hce
      rcases hce with hce | hce
      · obtain ⟨⟨hk, hr⟩, hge⟩ := b₁ ce hce
        have hp := numbered_privates_le' (.composite "" es) c₁ c' h
        exact ⟨⟨by omega, fun t ht => Term.Reads.mono (hr t ht) (Nat.le_refl _) hp⟩, hge⟩
      · obtain ⟨hn, hge⟩ := b₂ ce hce
        exact ⟨hn, by have := numbered_calls_le e c c₁ h₁; omega⟩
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
  simp [LinearExpression.eval, hc, ht]

/-- A circuit with no misfits: every input expression and public output fits. -/
theorem fits_of_misfits {s : CircuitBuilder} (h : s.misfits = []) :
    (∀ r < s.regions.size, ∀ x, .expression x ∈ (s.regions[r]!).inputSources.toList →
      s.Fits x = true) ∧ ∀ p ∈ s.publicOutputs.toList, s.Fits p.2 = true := by
  simp only [CircuitBuilder.misfits, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.filterMap_eq_nil_iff] at h
  obtain ⟨hr, hp⟩ := h
  refine ⟨fun r hrlt x hx => ?_, fun p hpm => ?_⟩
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

/-! ## Publishing -/

/-- **Publishing**, structurally: each term becomes the next public output, and nothing else that
the replay keeps changes. -/
theorem publishAll_struct (homes : Homes) : ∀ (ts : List Term) (s : CircuitBuilder),
    let t := ((publishAll homes ts).run s).2
    t.regions = s.regions ∧ t.invocationOrder = s.invocationOrder ∧
      t.privateInputs = s.privateInputs ∧
      t.publicOutputs.toList = s.publicOutputs.toList ++
        (ts.zipIdx.map fun (x, j) => (s.publicWidths.size + j, x.rename homes.origin))
  | [], s => ⟨rfl, rfl, rfl, by show s.publicOutputs.toList = _; simp⟩
  | t :: ts, s => by
    dsimp only
    have hrun : (publishAll homes (t :: ts)).run s =
        (publishAll homes ts).run ((Internal.publish (t.rename homes.origin)).run s).2 := rfl
    rw [hrun]
    obtain ⟨h1, h2, h3, h4⟩ := publishAll_struct homes ts
      ((Internal.publish (t.rename homes.origin)).run s).2
    rw [run_publish] at h1 h2 h3 h4 ⊢
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4]
    simp only [Array.toList_push, List.append_assoc, Array.size_push, List.zipIdx_cons,
      List.map_cons, List.cons_append, List.nil_append]
    congr 2
    rw [List.zipIdx_succ, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1]

/-! ## The assignment of an environment -/

/-- What the assembled circuit `F`, with calls living as `H` says, is built from: a log numbered
up to `cnt`, its public terms `ts`, and the checks lowering passed. -/
structure AssemblyFacts (F : CircuitBuilder) (H : Homes) (log : List Entry) (ts : List Term)
    (cnt : Counters) : Prop where
  inv      : ReplayInv F H
  placed   : Entry.PlacedAll F H log
  num      : Entry.numberedAll {} log = some cnt
  size     : cnt.calls = H.size
  privates : cnt.privateInputs = F.privateInputs.size
  outputs  : F.publicOutputs.toList = ts.zipIdx.map fun (x, j) => (j, x.rename H.origin)
  widths   : F.publicWidths = (ts.map (·.width)).toArray
  misfits  : F.misfits = []
  homed    : F.privateInputs.all (·.2.isSome) = true
  reads    : ∀ t ∈ ts, t.Reads cnt.calls cnt.privateInputs = true

/-- The assignment of environment `env` to the assembled circuit `F`: each invocation vector holds
its call's bits, except that one a private input lives in holds the private input's, and each
public value holds its term's bits below its width. -/
def assignmentOf (F : CircuitBuilder) (H : Homes) (env : Env) (ts : List Term) : Assignment where
  vec v := match (List.range F.privateInputs.size).find? (fun pid => F.home? pid == some v) with
    | some pid => env (.privateInput pid)
    | none => match H.toList.findIdx? (· == (v.region, v.invocation)) with
      | some k => env (.call k v.committed)
      | none => fun _ => false
  pubBits j := fun i => match ts[j]? with
    | some t => decide (i < t.width) && t.eval env i
    | none => false

/-- The index of an entry of a list without repeats. -/
theorem findIdx?_of_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) {k : Nat}
    (hk : k < l.length) : l.findIdx? (· == l[k]) = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, by simp, fun j hj => ?_⟩
  simp only [beq_iff_eq]
  intro he
  have := (hnd.getElem_inj (hi := Nat.lt_trans hj hk) (hj := hk)).mp he
  omega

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

theorem Forall₂.append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {m₁ : List α} {m₂ : List β}, Forall₂ R l₁ l₂ →
      Forall₂ R m₁ m₂ → Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab rest, h => .cons hab (Forall₂.append rest h)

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
    (h : t.rename H.origin = LinearExpression.whole w (.privateInput pid)) (env : Env) {row : Nat}
    (hrow : row < w) : t.eval env row = env (.privateInput pid) row := by
  obtain ⟨tw, terms, tc⟩ := t
  simp only [Term.rename, LinearExpression.whole, LinearExpression.mk.injEq] at h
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
      | call k id => simp [Homes.origin] at hsrc
      | privateInput id => simp [Homes.origin] at hsrc; rw [hsrc]
    subst this
    simp [Term.eval, termsAt, xorList, Placement.bitAt, hrow]
  | [], hp => simp at hp
  | _ :: _ :: _, hp => simp at hp

/-- The number of inputs of a typed chip is its interface's. -/
theorem terms_length (T : TypedChip) (inputs : Values T.interface.inputs) :
    inputs.terms.length = T.chip.inputs.length := by
  have := congrArg List.length (widths_terms inputs)
  simp only [List.length_map] at this
  rw [this]
  simpa using (congrArg List.length T.checks.1.1).symm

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

/-- Two valuations that agree on the bits each placement reads give the same terms. -/
theorem termsAt_congr' {S : Type} {val val' : S → Bits} {ps : List (Placement S)}
    (h : ∀ p ∈ ps, ∀ b < p.sourceLow + p.length, val p.source b = val' p.source b)
    (row : Nat) : termsAt val ps row = termsAt val' ps row := by
  simp only [termsAt]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Placement.bitAt]
  by_cases hw : p.destinationLow ≤ row ∧ row < p.destinationLow + p.length
  · simp only [hw]
    exact h p hp _ (by omega)
  · simp [hw]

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
    have hentry : (Segment.flatten ce.T.interface.inputs)[i']'(by
        rw [← (congrArg List.length ce.T.checks.1.1)]; simpa using hi') =
        (ce.T.chip.inputs[i'].id, ce.T.chip.committedWidth ce.T.chip.inputs[i'].id) := by
      simp only [← ce.T.checks.1.1, List.getElem_map]
    rw [hentry] at hfl
    rw [hci] at hi ⊢
    rw [hfl i hi]
    refine eval_of_rename_whole H hwhole env ?_
    have hwt : (ce.inputs.terms[i']'(by rw [terms_length]; exact hi')).width =
        ce.T.chip.committedWidth ce.T.chip.inputs[i'].id := by
      have := congrArg (·[i']?) (widths_terms ce.inputs)
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem (by rw [terms_length]; exact hi'),
        List.getElem?_eq_getElem
          (by rw [← (congrArg List.length ce.T.checks.1.1)]; simpa using hi'),
        hentry] at this
      simpa using this
    simp only [Term.rename] at hwhole ⊢
    rw [hwt]; exact hi


/-- **A log term means the same under the assignment**: renamed to the assembled circuit's
origins, a term that fits and reads what exists has, under the assignment of `env`, its bits in
`env`. -/
theorem AssemblyFacts.eval_renamed {env : Env} (hlog : Entry.HoldsAll env log) {t : Term}
    (hreads : t.Reads cnt.calls cnt.privateInputs = true)
    (hfit : F.Fits (t.rename H.origin) = true) (row : Nat) :
    (t.rename H.origin).eval (F.val (assignmentOf F H env ts)) row = t.eval env row := by
  rw [Arithmetization.eval_rename]
  simp only [Term.eval]
  congr 1
  refine termsAt_congr' (fun p hp => ?_) row
  simp only [CircuitBuilder.Fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfit
  have hpfit := (hfit.2 { p with source := H.origin p.source } (by
    simp only [Term.rename]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)).2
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
    simp only [CircuitBuilder.val]
    by_cases hhome : ∃ pid, F.home? pid = some ⟨H.toList[k'].1, H.toList[k'].2, id⟩
    · obtain ⟨pid, hpid⟩ := hhome
      rw [assignmentOf_home hf.inv env ts hpid]
      obtain ⟨k'', hk'', hkeq, hbits⟩ := hf.home_bits hlog hpid
      have : k'' = k' := (hf.inv.nodup.getElem_inj (hi := hk'') (hj := hk')).mp
        (by rw [hkeq])
      subst this
      refine (hbits b ?_).symm
      simp only [Chip.committedWidth]
      dsimp only at hwid
      omega
    · rw [assignmentOf_call hf.inv env ts hk' id fun pid h => hhome ⟨pid, h⟩]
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

end Facts

/-- What a call input's term is: input `i` of a call takes term `i`, of its vector's width. -/
theorem input_term_width (T : TypedChip) (inputs : Values T.interface.inputs) {i : Nat}
    (hi : i < T.chip.inputs.length) :
    (inputs.terms[i]'(by rw [terms_length]; exact hi)).width =
      T.chip.committedWidth T.chip.inputs[i].id := by
  have hfl : i < (Segment.flatten T.interface.inputs).length := by
    rw [← (congrArg List.length T.checks.1.1)]; simpa using hi
  have hentry : (Segment.flatten T.interface.inputs)[i] =
      (T.chip.inputs[i].id, T.chip.committedWidth T.chip.inputs[i].id) := by
    simp only [← T.checks.1.1, List.getElem_map]
  have := congrArg (·[i]?) (widths_terms inputs)
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by rw [terms_length]; exact hi), List.getElem?_eq_getElem hfl,
    hentry] at this
  simpa using this

section Facts

variable {F : CircuitBuilder} {H : Homes} {log : List Entry} {ts : List Term} {cnt : Counters}
  (hf : AssemblyFacts F H log ts cnt)
include hf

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
    rcases hc with ⟨⟨r, inv⟩, hmem, hc⟩ | ⟨⟨j, e⟩, hmem, rfl⟩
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
          simp only [Term.rename]; rw [hwidth]; exact hrow)) fun row hrow => ?_
        have hkc : ce.k ≤ cnt.calls := by
          have := hf.size; simp at hk; omega
        have hreads' := Term.Reads.mono (hreads _ (List.getElem_mem
          (l := ce.inputs.terms) (n := i) (by rw [terms_length]; exact hi))) hkc (Nat.le_refl _)
        rw [hf.eval_renamed hlog hreads' hfit row]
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
        have hentry : (Segment.flatten ce.T.interface.inputs)[i]'(by
            rw [← (congrArg List.length ce.T.checks.1.1)]; simpa using hi) =
            (ce.T.chip.inputs[i].id, ce.T.chip.committedWidth ce.T.chip.inputs[i].id) := by
          simp only [← ce.T.checks.1.1, List.getElem_map]
        rw [hentry] at hfl
        exact hfl row hrow
      · cases hs
    · -- A public output's copy constraint: the public value is its term.
      have hmem' := hmem
      rw [hf.outputs, List.mem_map] at hmem'
      obtain ⟨⟨t, j'⟩, htj, hpair⟩ := hmem'
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have hfit := (fits_of_misfits hf.misfits).2 _ hmem
      have hj : ts[j']? = some t := by
        rw [List.mem_zipIdx_iff_getElem?] at htj; exact htj
      have ht : t ∈ ts := List.mem_of_getElem? hj
      refine holds_equate F _ _ _ _ (fun row hrow => eval_zero_of_fits hfit _ hrow)
        fun row hrow => ?_
      rw [hf.eval_renamed hlog (hf.reads t ht) hfit row]
      simp only [groundVal, assignmentOf, hj]
      simp only [Term.rename] at hrow
      simp [hrow]

end Facts

/-! ## The assembled circuit, from lowering -/

theorem ReplayInv.congr {s t : CircuitBuilder} {homes : Homes} (h : ReplayInv s homes)
    (hr : t.regions = s.regions) (hio : t.invocationOrder = s.invocationOrder)
    (hpi : t.privateInputs = s.privateInputs) : ReplayInv t homes := by
  have hhome : ∀ id, t.home? id = s.home? id := fun id => by simp [CircuitBuilder.home?, hpi]
  refine ⟨fun r hr' => ?_, by rw [hio]; exact h.order, fun p hp => ?_, fun r inv hr' hinv => ?_,
    h.nodup, fun r hr' => ?_, fun id home hh => ?_⟩
  · rw [hr] at hr' ⊢; exact h.wf r hr'
  · rw [hr]; exact h.inRange p hp
  · rw [hr] at hr' hinv; exact h.covered r inv hr' hinv
  · rw [hr] at hr' ⊢; exact h.chips r hr'
  · rw [hhome] at hh; rw [hr]; exact h.homeOK id home hh

/-- The root composite: the replay, then the publishing, with its scope recorded. -/
theorem replayProgram_shape (log : List Entry) (ts : List Term) :
    ∃ sc, (replayProgram log ts).run {} = (((Entry.replayAll #[] log).run {}).1,
      { ((publishAll ((Entry.replayAll #[] log).run {}).1 ts).run
          ((Entry.replayAll #[] log).run {}).2).2 with scopes := sc }) := ⟨_, rfl⟩

/-- What the circuit builder holds after a program is assembled, if its circuit lowers. -/
theorem assemblyFacts_of_lower {α : Type} {program : CircuitM α} {publics : α → List Term}
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C) :
    ∃ cnt, AssemblyFacts (assembled program publics).1 (assembled program publics).2
      (program {}).2.2 (publics (program {}).1) cnt ∧
      (assembled program publics).1.finish.PlacementsFit = true := by
  -- What lowering checked: the log, the placements, and the circuit's own errors.
  have herr := errors_of_lower hC
  have hhomed : (assemble program publics).privatesHomed = true := by
    unfold Circuit.lower at hC
    by_cases h : (assemble program publics).privatesHomed = true ∧
        (assemble program publics).errors.isEmpty = true ∧
        (assemble program publics).regions.all (·.chip.RowsFit) = true
    · exact h.1
    · simp only [h, ↓reduceIte, reduceCtorEq] at hC
  simp only [assemble, List.append_eq_nil_iff] at herr hhomed
  obtain ⟨hlog, hplace, hown⟩ := herr
  have hpfit : (assembled program publics).1.finish.PlacementsFit = true := by
    have he : (assembled program publics).1.finish.errors.isEmpty = true := by
      rw [hown]; rfl
    revert hplace
    rw [he, Bool.true_and]
    cases (assembled program publics).1.finish.PlacementsFit <;> simp
  unfold logErrors at hlog
  cases hnum : Entry.numberedAll {} (program {}).2.2 with
  | none => simp [hnum] at hlog
  | some cnt =>
  simp only [hnum] at hlog
  split at hlog
  case isFalse => simp at hlog
  case isTrue hpub =>
  have hreads : ∀ t ∈ publics (program {}).1, t.Reads cnt.calls cnt.privateInputs = true :=
    fun t ht => by
      have := List.all_eq_true.mp hpub t ht
      simp only [Bool.and_eq_true] at this
      exact this.2
  have hw : ∀ t ∈ publics (program {}).1, t.width ≤ 64 := fun t ht => by
    have := List.all_eq_true.mp hpub t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  -- The replay, then the publishing, inside the root composite.
  have hasm : assembled program publics =
      (((replayProgram (program {}).2.2 (publics (program {}).1)).run {}).2,
        ((replayProgram (program {}).2.2 (publics (program {}).1)).run {}).1) := rfl
  obtain ⟨sc, hsh⟩ := replayProgram_shape (program {}).2.2 (publics (program {}).1)
  rw [hsh] at hasm
  generalize hlogdef : (program {}).2.2 = log at hnum hasm
  generalize htsdef : publics (program {}).1 = ts at hreads hw hasm
  obtain ⟨i₁, -, -, k₁, q₁, o₁, w₁, pl₁⟩ :=
    replayAll_inv log #[] {} cnt hnum {} replayInv_empty rfl rfl
  generalize hp1 : (Entry.replayAll #[] log).run {} = p1 at hasm i₁ k₁ q₁ o₁ w₁ pl₁
  obtain ⟨H, t1⟩ := p1
  dsimp only at hasm i₁ k₁ q₁ o₁ w₁ pl₁
  obtain ⟨hr2, hio2, hpi2, hpo2⟩ := publishAll_struct H ts t1
  rw [hasm]
  dsimp only
  generalize ht2 : ((publishAll H ts).run t1).2 = t2 at hr2 hio2 hpi2 hpo2
  have hG : t1.Grows { t2 with scopes := sc } :=
    ⟨by show t1.regions.size ≤ t2.regions.size; rw [hr2]; exact Nat.le_refl _,
      fun r _ => by rw [hr2]; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩,
      by show t1.publicOutputs.toList <+: t2.publicOutputs.toList; rw [hpo2]; simp,
      fun id home h => by
        show t2.home? id = some home; simp only [CircuitBuilder.home?, hpi2]; exact h,
      by show t1.invocationOrder.toList <+: t2.invocationOrder.toList; rw [hio2]
         exact List.prefix_refl _⟩
  rw [hasm] at hown hhomed hpfit
  dsimp only at hown hhomed hpfit
  rw [ht2] at hown hhomed hpfit
  simp only [CircuitBuilder.finish, List.append_eq_nil_iff] at hown hhomed
  refine ⟨cnt, ⟨(i₁.congr hr2 hio2 hpi2), Entry.PlacedAll.grow hG (List.prefix_refl _) log pl₁,
    hnum, k₁, by rw [q₁]; show t1.privateInputs.size = t2.privateInputs.size; rw [hpi2],
    ?_, ?_, hown.2, hhomed, hreads⟩, ?_⟩
  · show t2.publicOutputs.toList = _
    rw [hpo2, o₁, w₁]
    simp
  · have := assembled_publicWidths hC
    rw [hasm, htsdef] at this
    rw [ht2] at this
    exact this
  · exact hpfit

/-! ## Assembling is complete -/

/-- The witness of a program's lowered circuit, from private inputs `privates`: the environment
witness generation computes, as the assembled circuit's assignment, encoded. -/
def assembledWitness {α : Type} (program : CircuitM α) (publics : α → List Term)
    (C : R1CS.ChipSystem) (privates : Nat → Bits) : R1CS.Witness C.wordLog :=
  (assemble program publics).encodeWitness C
    (assignmentOf (assembled program publics).1 (assembled program publics).2
      (computedEnv program privates) (publics (program {}).1))

/-- The public input of a program's lowered circuit, from private inputs `privates`: each public
term's bits in the environment witness generation computes. -/
def assembledPublic {α : Type} (program : CircuitM α) (publics : α → List Term)
    (C : R1CS.ChipSystem) (privates : Nat → Bits) : R1CS.PublicInput C.publicWords :=
  encodePublicBits C
    (assignmentOf (assembled program publics).1 (assembled program publics).2
      (computedEnv program privates) (publics (program {}).1))

/-- **Assembling is complete.** If the circuit a program assembles lowers to `C` and every chip
the program calls is complete, then from any private inputs, the witness generation computes
satisfies `C` on the public input of its public terms' bits. -/
theorem assemble_complete {α : Type} (program : CircuitM α) (publics : α → List Term)
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C)
    (hT : CallsComplete program) (privates : Nat → Bits) :
    C.Satisfies (assembledPublic program publics C privates)
      (assembledWitness program publics C privates) := by
  obtain ⟨cnt, hf, hpfit⟩ := assemblyFacts_of_lower hC
  obtain ⟨-, -, hw⟩ := log_of_lower hC
  have hlog := holdsAll_computedEnv hf.num hT privates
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

end Arithmetization
