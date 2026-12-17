import Epoch.Arithmetization.Circuit
import Epoch.Proofs.Arithmetization.Program
import Epoch.Proofs.Arithmetization.Addition
import Epoch.Proofs.Lists

/-!
# What a circuit's copy constraints mean

A copy constraint holds when, on each of its 64 rows, the XOR of its committed placements is its
constant XOR its public placements. This file shows that `normalize` keeps the XOR a list of
placements makes, bit by bit, and so that the copy constraints `finish` writes say what the
builder meant: each call input fed by an expression equals the expression, each public output
equals its value, and each asserted value is zero, with every private input read where it
lives.

It then gives assembly's internal operations, which replay a program's log
(`Epoch/Arithmetization/Log.lean`), their specifications in the program logic of
`Epoch/Proofs/Arithmetization/Program.lean`, which chip programs share (`AssemblySpec` is its
instance). Each says what its operation builds, which completeness reads, as well as what it
means. `assemble_sound` (`Epoch/Proofs/Arithmetization/Log.lean`) composes them; circuit programs
themselves are specified with `Spec`, over their logs.
-/

namespace Arithmetization

/-! ## XOR of a list of bits -/

@[simp] theorem xorList_nil : xorList [] = false := rfl
@[simp] theorem xorList_cons (b : Bool) (bs : List Bool) : xorList (b :: bs) = (b ^^ xorList bs) :=
  rfl

@[simp] theorem xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = (xorList l₁ ^^ xorList l₂) := by
  induction l₁ with
  | nil => simp
  | cons b bs ih => simp [ih]

/-- The XOR of bits all false. -/
theorem xorList_eq_false : ∀ (l : List Bool), (∀ b ∈ l, b = false) → xorList l = false
  | [], _ => rfl
  | b :: bs, h => by
    simp only [xorList, h b List.mem_cons_self,
      xorList_eq_false bs fun x hx => h x (List.mem_cons_of_mem _ hx), Bool.xor_self]

/-- The XOR of `f` over `l`, folded from `init`. -/
theorem foldl_xor_eq_xorList {α : Type} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc a => acc ^^ f a) init = (init ^^ xorList (l.map f))
  | [], init => by simp
  | a :: l, init => by rw [List.foldl_cons, foldl_xor_eq_xorList f l]; simp

theorem xorList_perm {l₁ l₂ : List Bool} (h : l₁.Perm l₂) : xorList l₁ = xorList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [xorList_cons]; rw [← Bool.xor_assoc, Bool.xor_comm y x, Bool.xor_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Of the bits `d + t` for `t < n`, the one at `row`, if any. -/
theorem xorList_range (n d row : Nat) (g : Nat → Bool) :
    xorList ((List.range n).map fun t => decide (d + t = row) && g t) =
      (decide (d ≤ row ∧ row < d + n) && g (row - d)) := by
  induction n with
  | zero => simp; intro _ _; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, xorList_append, ih]
    by_cases h₁ : d ≤ row ∧ row < d + n
    · have h₂ : ¬ d + n = row := by omega
      have h₃ : d ≤ row ∧ row < d + (n + 1) := by omega
      simp [h₁, h₂, h₃]
    · by_cases h₂ : d + n = row
      · subst h₂; simp
      · have h₃ : ¬ (d ≤ row ∧ row < d + (n + 1)) := by omega
        simp [h₁, h₂, h₃]

/-! ## Placements -/

@[simp] theorem termsAt_nil {S : Type} (val : S → Bits) (row : Nat) :
    termsAt val ([] : List (Placement S)) row = false := rfl

@[simp] theorem termsAt_cons {S : Type} (val : S → Bits) (p : Placement S) (ps) (row : Nat) :
    termsAt val (p :: ps) row = (p.bitAt val row ^^ termsAt val ps row) := rfl

@[simp] theorem termsAt_append {S : Type} (val : S → Bits) (ps qs : List (Placement S))
    (row : Nat) : termsAt val (ps ++ qs) row = (termsAt val ps row ^^ termsAt val qs row) := by
  simp [termsAt]

theorem termsAt_perm {S : Type} (val : S → Bits) {ps qs : List (Placement S)} (h : ps.Perm qs)
    (row : Nat) : termsAt val ps row = termsAt val qs row :=
  xorList_perm (h.map _)

/-- A placed bit's value at `row`: its source bit, if it is on that row. -/
def PlacedBit.valueAt (val : Origin → Bits) (b : PlacedBit) (row : Nat) : Bool :=
  decide (b.2.2 = row) && val b.1 ((b.2.2 : Int) + b.2.1).toNat

/-- Bit `row` of the XOR of `bits`. -/
def bitsAt (val : Origin → Bits) (bits : List PlacedBit) (row : Nat) : Bool :=
  xorList (bits.map fun b => b.valueAt val row)

@[simp] theorem bitsAt_append (val : Origin → Bits) (l₁ l₂ : List PlacedBit) (row : Nat) :
    bitsAt val (l₁ ++ l₂) row = (bitsAt val l₁ row ^^ bitsAt val l₂ row) := by
  simp [bitsAt]

theorem bitsAt_perm (val : Origin → Bits) {l₁ l₂ : List PlacedBit} (h : l₁.Perm l₂) (row : Nat) :
    bitsAt val l₁ row = bitsAt val l₂ row :=
  xorList_perm (h.map _)

/-- A placement is the XOR of its bits. -/
theorem bitAt_eq_bitsAt (val : Origin → Bits) (p : Placement Origin) (row : Nat) :
    p.bitAt val row = bitsAt val p.bits row := by
  unfold bitsAt Placement.bits
  rw [List.map_map]
  have hf : ((fun b : PlacedBit => b.valueAt val row) ∘
      fun t : Nat => (p.source, (p.sourceLow : Int) - p.destinationLow, p.destinationLow + t)) =
      fun t => decide (p.destinationLow + t = row) && val p.source (p.sourceLow + t) := by
    funext t
    simp only [Function.comp, PlacedBit.valueAt]
    have : ((p.destinationLow + t : Nat) : Int) + ((p.sourceLow : Int) - p.destinationLow) =
      ((p.sourceLow + t : Nat) : Int) := by omega
    rw [this, Int.toNat_natCast]
  rw [hf, xorList_range]
  rfl

theorem termsAt_eq_bitsAt (val : Origin → Bits) (terms : List (Placement Origin)) (row : Nat) :
    termsAt val terms row = bitsAt val (terms.flatMap Placement.bits) row := by
  induction terms with
  | nil => rfl
  | cons p ps ih => rw [termsAt_cons, ih, List.flatMap_cons, bitsAt_append, bitAt_eq_bitsAt]

/-! ## Normal form keeps the value -/

theorem bitsAt_cancelStep (val : Origin → Bits) (kept : List PlacedBit) (bit : PlacedBit)
    (row : Nat) :
    bitsAt val (cancelStep kept bit) row = (bitsAt val kept row ^^ bit.valueAt val row) := by
  cases kept with
  | nil => simp [cancelStep, bitsAt]
  | cons last rest =>
    by_cases h : last = bit
    · subst h; simp only [cancelStep, ↓reduceIte, bitsAt, List.map_cons, xorList_cons]
      cases PlacedBit.valueAt val last row <;> simp
    · simp only [cancelStep, h, ↓reduceIte, bitsAt, List.map_cons, xorList_cons]
      cases PlacedBit.valueAt val last row <;> cases PlacedBit.valueAt val bit row <;> simp

theorem bitsAt_foldl_cancelStep (val : Origin → Bits) (row : Nat) :
    ∀ (bits acc : List PlacedBit),
      bitsAt val (bits.foldl cancelStep acc) row = (bitsAt val acc row ^^ bitsAt val bits row) := by
  intro bits
  induction bits with
  | nil => intro acc; simp [bitsAt]
  | cons b bs ih =>
    intro acc
    rw [List.foldl_cons, ih, bitsAt_cancelStep]
    simp [bitsAt]

theorem bitsAt_cancelPairs (val : Origin → Bits) (bits : List PlacedBit) (row : Nat) :
    bitsAt val (cancelPairs bits) row = bitsAt val bits row := by
  unfold cancelPairs
  rw [bitsAt_foldl_cancelStep]
  simp [bitsAt]

/-- A placement one bit longer adds its next bit. -/
theorem bitAt_succ (val : Origin → Bits) (source : Origin) (s d n row : Nat) :
    (⟨source, s, d, n + 1⟩ : Placement Origin).bitAt val row =
      ((⟨source, s, d, n⟩ : Placement Origin).bitAt val row ^^
        (decide (d + n = row) && val source (s + n))) := by
  simp only [Placement.bitAt]
  by_cases h₁ : d ≤ row ∧ row < d + n
  · have h₂ : ¬ d + n = row := by omega
    have h₃ : d ≤ row ∧ row < d + (n + 1) := by omega
    simp [h₁, h₂, h₃]
  · by_cases h₂ : d + n = row
    · subst h₂; simp
    · have h₃ : ¬ (d ≤ row ∧ row < d + (n + 1)) := by omega
      simp [h₁, h₂, h₃]

theorem termsAt_mergeStep (val : Origin → Bits) (acc : List (Placement Origin))
    (bit : PlacedBit) (row : Nat) :
    termsAt val (mergeStep acc bit) row = (termsAt val acc row ^^ bit.valueAt val row) := by
  obtain ⟨origin, offset, r⟩ := bit
  have single : (⟨origin, ((r : Int) + offset).toNat, r, 1⟩ : Placement Origin).bitAt val row =
      PlacedBit.valueAt val (origin, offset, r) row := by
    simp only [Placement.bitAt, PlacedBit.valueAt]
    by_cases h : r = row
    · subst h; simp
    · have : ¬ (r ≤ row ∧ row < r + 1) := by omega
      simp [h, this]
  cases acc with
  | nil => simp [mergeStep, single]
  | cons last rest =>
    obtain ⟨src, s, d, n⟩ := last
    by_cases hc : src = origin ∧ d + n = r ∧ s + n = ((r : Int) + offset).toNat
    · obtain ⟨hs, hd, hl⟩ := hc
      subst hs; subst hd
      have hcond : src = src ∧ d + n = d + n ∧
          s + n = (((d + n : Nat) : Int) + offset).toNat := ⟨rfl, rfl, hl⟩
      unfold mergeStep
      dsimp only
      simp only [hcond, and_self, ↓reduceIte, termsAt_cons]
      rw [bitAt_succ]
      simp only [PlacedBit.valueAt]
      rw [← hl]
      cases Placement.bitAt val ⟨src, s, d, n⟩ row <;> cases termsAt val rest row <;> simp
    · simp only [mergeStep, hc, ↓reduceIte, termsAt_cons, single]
      cases Placement.bitAt val ⟨src, s, d, n⟩ row <;> cases termsAt val rest row <;> simp

theorem termsAt_foldl_mergeStep (val : Origin → Bits) (row : Nat) :
    ∀ (bits : List PlacedBit) (acc : List (Placement Origin)),
      termsAt val (bits.foldl mergeStep acc) row =
        (termsAt val acc row ^^ bitsAt val bits row) := by
  intro bits
  induction bits with
  | nil => intro acc; simp [bitsAt]
  | cons b bs ih =>
    intro acc
    rw [List.foldl_cons, ih, termsAt_mergeStep]
    simp [bitsAt]

theorem termsAt_mergeRuns (val : Origin → Bits) (bits : List PlacedBit) (row : Nat) :
    termsAt val (mergeRuns bits) row = bitsAt val bits row := by
  unfold mergeRuns
  rw [termsAt_foldl_mergeStep]
  simp

/-- **Normal form keeps the value**, bit by bit. -/
theorem termsAt_normalize (val : Origin → Bits) (terms : List (Placement Origin)) (row : Nat) :
    termsAt val (normalize terms) row = termsAt val terms row := by
  unfold normalize
  simp only
  rw [termsAt_perm val (List.mergeSort_perm _ _), termsAt_perm val (List.reverse_perm _),
    termsAt_mergeRuns, bitsAt_perm val (List.reverse_perm _), bitsAt_cancelPairs,
    bitsAt_perm val (List.mergeSort_perm _ _), termsAt_eq_bitsAt]

/-! ## Assignments -/

/-- The bits of an origin that copy constraints read: `vec` gives each invocation vector's,
`pubBits` each public value's, and a private input is zero, since every one is replaced by the
vector it lives in. -/
def groundVal (vec : InvocationVector → Bits) (pubBits : Nat → Bits) : Origin → Bits
  | .invocation v => vec v
  | .publicValue id => pubBits id
  | .privateInput _ => fun _ => false

/-- A copy constraint holds: on each of its 64 rows, its committed placements XOR to its
constant XOR its public placements. -/
def CopyConstraint.Holds (vec : InvocationVector → Bits) (pubBits : Nat → Bits)
    (c : CopyConstraint) : Prop :=
  ∀ row < 64,
    termsAt vec c.committed row = (c.constant.testBit row ^^ termsAt pubBits c.publics row)

/-- Splitting terms into committed and public placements keeps their XOR. -/
theorem termsAt_copyConstraint (vec : InvocationVector → Bits) (pubBits : Nat → Bits)
    (terms : List (Placement Origin)) (constant row : Nat) :
    termsAt (groundVal vec pubBits) terms row =
      (termsAt vec (copyConstraint terms constant).committed row ^^
        termsAt pubBits (copyConstraint terms constant).publics row) := by
  induction terms with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨source, sl, dl, len⟩ := p
    simp only [copyConstraint] at ih ⊢
    cases source with
    | invocation v =>
      simp only [List.filterMap_cons, termsAt_cons, ih]
      simp [Placement.bitAt, groundVal]
    | publicValue id =>
      simp only [List.filterMap_cons, termsAt_cons, ih]
      simp only [Placement.bitAt, groundVal]
      cases (decide (dl ≤ row ∧ row < dl + len) && pubBits id (sl + (row - dl))) <;>
        cases termsAt vec (List.filterMap _ ps) row <;> simp
    | privateInput id =>
      simp only [List.filterMap_cons, termsAt_cons, ih]
      simp [Placement.bitAt, groundVal]

/-- Reading a private input where it lives keeps its bits. -/
theorem groundVal_resolveOrigin (s : CircuitBuilder) (e : Assignment) (origin : Origin) :
    groundVal e.vec e.pubBits (s.resolveOrigin origin) = s.val e origin := by
  cases origin with
  | invocation v => rfl
  | publicValue id => rfl
  | privateInput id =>
    simp only [CircuitBuilder.resolveOrigin, CircuitBuilder.val]
    cases s.home? id <;> rfl

/-- Reading each private input where it lives keeps an expression's terms' value. -/
theorem termsAt_resolve (s : CircuitBuilder) (e : Assignment) (x : LinearExpression)
    (row : Nat) :
    termsAt (groundVal e.vec e.pubBits) (s.resolve x).terms row =
      termsAt (s.val e) x.terms row := by
  simp only [CircuitBuilder.resolve]
  rw [termsAt_normalize]
  induction x.terms with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, termsAt_cons, termsAt_cons, ih]
    simp only [Placement.bitAt, groundVal_resolveOrigin]

/-- A whole placement's bit: the source's, below the width. -/
theorem bitAt_whole {S : Type} (val : S → Bits) (source : S) (width row : Nat) :
    (Placement.whole source width).bitAt val row = (decide (row < width) && val source row) := by
  simp [Placement.whole, Placement.bitAt]

/-- The copy constraint equating `target` with `x` makes them equal, below the width and the
64 rows. -/
theorem equate_holds (s : CircuitBuilder) (e : Assignment) (x : LinearExpression)
    (target : Origin) (width : Nat) (h : (s.equate x target width).Holds e.vec e.pubBits)
    {row : Nat} (h64 : row < 64) (hw : row < width) :
    groundVal e.vec e.pubBits target row = x.eval (s.val e) row := by
  have hrow := h row h64
  simp only [CircuitBuilder.equate] at hrow
  have hsplit := termsAt_copyConstraint e.vec e.pubBits
    (normalize ((s.resolve x).terms ++ [Placement.whole target width])) (s.resolve x).constant row
  rw [termsAt_normalize, termsAt_append, termsAt_resolve, termsAt_cons, termsAt_nil, bitAt_whole,
    hrow] at hsplit
  simp only [copyConstraint, CircuitBuilder.resolve, hw, decide_true, Bool.true_and,
    Bool.xor_false, Bool.xor_assoc, Bool.xor_self] at hsplit
  simp only [Linear.eval, ← hsplit]
  cases termsAt (s.val e) x.terms row <;> simp

/-! ## What `finish` says -/

/-- If the finished circuit's copy constraints hold, each call input fed by an expression
equals it, below its width. -/
theorem finish_call (s : CircuitBuilder) (e : Assignment)
    (h : ∀ c ∈ s.finish.copyConstraints, c.Holds e.vec e.pubBits)
    {region invocation : Nat} (hmem : (region, invocation) ∈ s.invocationOrder.toList)
    {named : NamedVector} {i : Nat} (hni : (named, i) ∈ (s.regions[region]!).chip.inputs.zipIdx)
    {x : LinearExpression}
    (hsrc : (s.regions[region]!).inputSources[invocation * (s.regions[region]!).chip.inputs.length
      + i]? = some (.expression x))
    {row : Nat} (h64 : row < 64) (hw : row < (s.regions[region]!).chip.committedWidth named.id) :
    e.vec ⟨region, invocation, named.id⟩ row = x.eval (s.val e) row := by
  refine equate_holds s e x (.invocation ⟨region, invocation, named.id⟩) _ (h _ ?_) h64 hw
  simp only [CircuitBuilder.finish]
  refine List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨(region, invocation), hmem, ?_⟩))
  simp only [CircuitBuilder.callConstraints]
  exact List.mem_filterMap.mpr ⟨(named, i), hni, by simp [hsrc]⟩

/-- If the finished circuit's copy constraints hold, each public output equals its value,
below its width. -/
theorem finish_publicOutput (s : CircuitBuilder) (e : Assignment)
    (h : ∀ c ∈ s.finish.copyConstraints, c.Holds e.vec e.pubBits)
    {id : Nat} {x : LinearExpression} (hmem : (id, x) ∈ s.publicOutputs.toList)
    {row : Nat} (h64 : row < 64) (hw : row < x.width) :
    e.pubBits id row = x.eval (s.val e) row := by
  refine equate_holds s e x (.publicValue id) _ ?_ h64 hw
  by_cases hc : (s.equate x (.publicValue id) x.width).IsEmpty = true
  · -- A constraint with nothing in it holds.
    intro row _
    simp only [CopyConstraint.IsEmpty, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    rw [hc.1.1, hc.1.2, hc.2]
    simp
  · refine h _ ?_
    simp only [CircuitBuilder.finish]
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(id, x), hmem, ?_⟩))
    simp [CircuitBuilder.publicOutputConstraints, hc]

/-- If the finished circuit's copy constraints hold, each asserted value is zero, on each of the
64 rows. -/
theorem finish_assertion (s : CircuitBuilder) (e : Assignment)
    (h : ∀ c ∈ s.finish.copyConstraints, c.Holds e.vec e.pubBits)
    {x : LinearExpression} (hmem : x ∈ s.assertions.toList) {row : Nat} (h64 : row < 64) :
    x.eval (s.val e) row = false := by
  have hc := h (s.assertion x) (by
    simp only [CircuitBuilder.finish]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x, hmem, rfl⟩)) row h64
  simp only [CircuitBuilder.assertion] at hc
  have ht := termsAt_copyConstraint e.vec e.pubBits (s.resolve x).terms (s.resolve x).constant row
  rw [termsAt_resolve] at ht
  simp only [Linear.eval]
  have hconst : (s.resolve x).constant = x.constant := rfl
  rw [hconst] at hc ht
  have hk : (copyConstraint (s.resolve x).terms x.constant).constant = x.constant := rfl
  rw [ht, hc, hk]
  cases x.constant.testBit row <;>
    cases termsAt e.pubBits (copyConstraint (s.resolve x).terms x.constant).publics row <;> rfl

/-! ## Circuit states -/


/-- Each region of `s` holds one input source per input of each invocation. -/
def CircuitBuilder.WF (s : CircuitBuilder) : Prop :=
  ∀ r < s.regions.size, (s.regions[r]!).inputSources.size =
    (s.regions[r]!).invocations * (s.regions[r]!).chip.inputs.length

/-- The circuit `F` finishes as holds under assignment `e`: every invocation's chip
constraints, and every copy constraint. -/
def CircuitBuilder.Holds (F : CircuitBuilder) (e : Assignment) : Prop :=
  (∀ r inv, r < F.regions.size → inv < (F.regions[r]!).invocations →
    (F.regions[r]!).chip.Holds fun id => e.vec ⟨r, inv, id⟩) ∧
  ∀ c ∈ F.finish.copyConstraints, c.Holds e.vec e.pubBits

/-- `t` extends `s`: it keeps each region's chip, invocations and input sources, each public
output, each private input's home, the call order and each assertion, adding only after them. -/
structure CircuitBuilder.Grows (s t : CircuitBuilder) : Prop where
  /-- `t` has every region of `s`. -/
  regions : s.regions.size ≤ t.regions.size
  /-- Each region of `s` keeps its chip in `t`, and at least its invocations, and its input sources
  as a prefix. -/
  region : ∀ r < s.regions.size, (t.regions[r]!).chip = (s.regions[r]!).chip ∧
    (s.regions[r]!).invocations ≤ (t.regions[r]!).invocations ∧
    (s.regions[r]!).inputSources.toList <+: (t.regions[r]!).inputSources.toList
  /-- `s`'s public outputs are a prefix of `t`'s. -/
  publicOutputs : s.publicOutputs.toList <+: t.publicOutputs.toList
  /-- Every private input that lives somewhere in `s` lives there in `t`. -/
  homes : ∀ id home, s.home? id = some home → t.home? id = some home
  /-- `s`'s call order is a prefix of `t`'s. -/
  invocationOrder : s.invocationOrder.toList <+: t.invocationOrder.toList
  /-- `s`'s assertions are a prefix of `t`'s. -/
  assertions : s.assertions.toList <+: t.assertions.toList

theorem CircuitBuilder.Grows.refl (s : CircuitBuilder) : s.Grows s :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun _ _ h => h, List.prefix_refl _, List.prefix_refl _⟩

theorem CircuitBuilder.Grows.trans {s t u : CircuitBuilder} (h₁ : s.Grows t) (h₂ : t.Grows u) :
    s.Grows u := by
  refine ⟨Nat.le_trans h₁.regions h₂.regions, fun r hr => ?_,
    h₁.publicOutputs.trans h₂.publicOutputs,
    fun id home h => h₂.homes id home (h₁.homes id home h),
    h₁.invocationOrder.trans h₂.invocationOrder, h₁.assertions.trans h₂.assertions⟩
  obtain ⟨c₁, i₁, p₁⟩ := h₁.region r hr
  obtain ⟨c₂, i₂, p₂⟩ := h₂.region r (Nat.lt_of_lt_of_le hr h₁.regions)
  exact ⟨c₂.trans c₁, Nat.le_trans i₁ i₂, p₁.trans p₂⟩

/-! ## Specifications -/

/-- The circuit builder's states, as specifications see them, with assignments of bits. -/
def circuitLogic : Logic CircuitBuilder Assignment where
  WF    := CircuitBuilder.WF
  Grows := CircuitBuilder.Grows
  refl  := CircuitBuilder.Grows.refl
  trans := CircuitBuilder.Grows.trans
  Holds := CircuitBuilder.Holds

/-- A specification of assembly program `prog`, which replays a log into the circuit builder
(see `Logic.Spec`). -/
abbrev AssemblySpec {α : Type} (pre : CircuitBuilder → Prop) (prog : AssemblyM α)
    (R : CircuitBuilder → α → CircuitBuilder → Prop)
    (φ : α → CircuitBuilder → Assignment → Prop) : Prop :=
  circuitLogic.Spec pre prog R φ

theorem run_mapM_nil {α β : Type} (f : α → AssemblyM β) (s : CircuitBuilder) :
    (([] : List α).mapM f).run s = ([], s) := rfl

theorem run_mapM_cons {α β : Type} (f : α → AssemblyM β) (a : α) (l : List α)
    (s : CircuitBuilder) :
    ((a :: l).mapM f).run s =
      (((f a).run s).1 :: ((l.mapM f).run ((f a).run s).2).1,
       ((l.mapM f).run ((f a).run s).2).2) := by
  rw [List.mapM_cons]; rfl

/-! ## Operations -/

theorem home?_push (s : CircuitBuilder) (x : Nat × Option InvocationVector) {id : Nat}
    {home : InvocationVector} (h : s.home? id = some home) :
    ({ s with privateInputs := s.privateInputs.push x } : CircuitBuilder).home? id =
      some home := by
  simp only [CircuitBuilder.home?] at h ⊢
  have hlt : id < s.privateInputs.size := by
    cases hget : s.privateInputs[id]? with
    | none => simp [hget] at h
    | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
  simp [Array.getElem?_push, show ¬ id = s.privateInputs.size by omega, h]

theorem run_privateInput (w : Nat) (s : CircuitBuilder) :
    (Internal.privateInput w).run s =
      (.whole w (.privateInput s.privateInputs.size),
       { s with privateInputs := s.privateInputs.push (w, none) }) := rfl

/-- A private input is one more, living nowhere yet; nothing else changes. -/
theorem Internal.privateInput_spec (w : Nat) :
    AssemblySpec (fun _ => True) (Internal.privateInput w)
      (fun s _ t => t.regions = s.regions ∧ t.invocationOrder = s.invocationOrder ∧
        t.publicOutputs = s.publicOutputs ∧ t.publicWidths = s.publicWidths ∧
        t.assertions = s.assertions ∧ t.privateInputs.size = s.privateInputs.size + 1 ∧
        ∀ id home, t.home? id = some home → s.home? id = some home)
      (fun _ _ _ => True) := by
  intro s hs _
  rw [run_privateInput]
  refine ⟨hs, ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩,
      List.prefix_refl _, fun _ _ h => home?_push s _ h, List.prefix_refl _, List.prefix_refl _⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, by simp, fun id home hh => ?_⟩, fun _ _ _ _ => trivial⟩
  simp only [CircuitBuilder.home?, Array.getElem?_push] at hh ⊢
  split at hh
  · simp at hh
  · exact hh

theorem run_regionOf (T : TypedChip) (s : CircuitBuilder) :
    (regionOf T).run s = match s.regionOf? T with
      | some region => (region, s)
      | none => (s.regions.size, { s with regions := s.regions.push ⟨T.name, T.chip, 0, #[]⟩ }) :=
  rfl

/-- The region of a chip: one with its chip, found or added. Regions added have its chip and no
invocations, and nothing else changes. -/
theorem regionOf_spec (T : TypedChip) :
    AssemblySpec (fun _ => True) (regionOf T)
      (fun s r t => r < t.regions.size ∧ (t.regions[r]!).chip = T.chip ∧
        t.privateInputs = s.privateInputs ∧ t.publicWidths = s.publicWidths ∧
        t.publicOutputs = s.publicOutputs ∧ t.invocationOrder = s.invocationOrder ∧
        t.assertions = s.assertions ∧ (∀ r < s.regions.size, t.regions[r]! = s.regions[r]!) ∧
        ∀ r, s.regions.size ≤ r → r < t.regions.size →
          (t.regions[r]!).chip = T.chip ∧ (t.regions[r]!).invocations = 0)
      (fun _ _ _ => True) := by
  intro s hs _
  rw [run_regionOf]
  split
  next region hfind =>
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
    simp only [beq_iff_eq] at hp
    exact ⟨hs, CircuitBuilder.Grows.refl s, ⟨hlt,
      by rw [getElem!_pos s.regions region hlt]; exact hp, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ h₁ h₂ => absurd h₁ (Nat.not_le.mpr h₂)⟩, fun _ _ _ _ => trivial⟩
  next =>
    have hold : ∀ r < s.regions.size,
        (s.regions.push ⟨T.name, T.chip, 0, #[]⟩)[r]! = s.regions[r]! := fun r hr => by
      rw [getElem!_pos _ r (by simp; omega), Array.getElem_push_lt hr, getElem!_pos _ r hr]
    have hnew : ∀ r, s.regions.size ≤ r → r < (s.regions.push ⟨T.name, T.chip, 0, #[]⟩).size →
        (s.regions.push ⟨T.name, T.chip, 0, #[]⟩)[r]! = ⟨T.name, T.chip, 0, #[]⟩ := by
      intro r h₁ h₂
      simp only [Array.size_push] at h₂
      obtain rfl : r = s.regions.size := by omega
      rw [getElem!_pos _ _ (by simp)]; simp
    refine ⟨fun r hr => ?_, ⟨by simp, fun r hr => ?_, List.prefix_refl _, fun _ _ h => h,
      List.prefix_refl _, List.prefix_refl _⟩, ⟨by simp, by rw [hnew _ (Nat.le_refl _) (by simp)],
      rfl, rfl, rfl, rfl, rfl, hold, fun r h₁ h₂ => by rw [hnew r h₁ h₂]; exact ⟨rfl, rfl⟩⟩,
      fun _ _ _ _ => trivial⟩
    · by_cases hlt : r < s.regions.size
      · rw [hold r hlt]; exact hs r hlt
      · rw [hnew r (by omega) hr]; simp
    · rw [hold r hr]; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩

theorem run_publish (x : LinearExpression) (s : CircuitBuilder) :
    (Internal.publish x).run s =
      ((), { s with publicWidths := s.publicWidths.push x.width
                    publicOutputs := s.publicOutputs.push (s.publicWidths.size, x) }) := rfl

/-- Making `x` public, after `n` public values: it is public value `n`, whose word is `x`'s, and
nothing else changes. -/
theorem Internal.publish_spec (n : Nat) (x : LinearExpression) (hw : x.width ≤ 64) :
    AssemblySpec (·.publicWidths.size = n) (Internal.publish x)
      (fun s _ t => t.publicWidths = s.publicWidths.push x.width ∧
        t.publicOutputs = s.publicOutputs.push (n, x) ∧ t.regions = s.regions ∧
        t.invocationOrder = s.invocationOrder ∧ t.privateInputs = s.privateInputs ∧
        t.assertions = s.assertions)
      (fun _ F e => toWord x.width (e.pubBits n) = toWord x.width (F.eval e x)) := by
  intro s hs hn
  subst hn
  rw [run_publish]
  have g : s.Grows { s with publicWidths := s.publicWidths.push x.width
                            publicOutputs := s.publicOutputs.push (s.publicWidths.size, x) } :=
    ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩, by simp,
      fun _ _ h => h, List.prefix_refl _, List.prefix_refl _⟩
  refine ⟨hs, g, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun F e hG hH => toWord_congr fun row hrow => ?_⟩
  refine finish_publicOutput F e hH.2 ?_ (by omega) hrow
  obtain ⟨t, ht⟩ := hG.publicOutputs
  rw [← ht]
  simp

theorem run_assertValueZero (x : LinearExpression) (s : CircuitBuilder) :
    (Internal.assertValueZero x).run s = ((), { s with assertions := s.assertions.push x }) := rfl

/-- **An assertion**: `x` is the next assertion, and nothing else changes. It is zero, on each of
the 64 rows. -/
theorem Internal.assertValueZero_spec (x : LinearExpression) :
    AssemblySpec (fun _ => True) (Internal.assertValueZero x)
      (fun s _ t => t = { s with assertions := s.assertions.push x })
      (fun _ F e => ∀ row < 64, F.eval e x row = false) := by
  intro s hs _
  rw [run_assertValueZero]
  have g : s.Grows { s with assertions := s.assertions.push x } :=
    ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩, List.prefix_refl _,
      fun _ _ h => h, List.prefix_refl _, by simp⟩
  refine ⟨hs, g, rfl, fun F e hG hH row hrow => finish_assertion F e hH.2 ?_ hrow⟩
  obtain ⟨t, ht⟩ := hG.assertions
  rw [← ht]
  simp

/-! ## Calls -/

theorem eq_whole_of_asWholePrivate {e : LinearExpression} {id : Nat}
    (h : e.asWholePrivate = some id) : e = .whole e.width (.privateInput id) := by
  obtain ⟨width, terms, constant⟩ := e
  unfold LinearExpression.asWholePrivate at h
  split at h
  · rename_i id' length heq
    simp only at heq
    by_cases hc : length = width ∧ constant = 0
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h heq
      obtain ⟨rfl, rfl⟩ := hc
      rfl
    · simp [hc] at h
  · contradiction

theorem run_bindInput (target : InvocationVector) (value : LinearExpression)
    (s : CircuitBuilder) :
    (bindInput target value).run s = s.bindInput target value := rfl

/-- What binding one call input does: the state changes only by giving a private input a home,
`target`, and the input's source is either its expression or the private input it is, which
then lives in `target`. -/
theorem bindInput_spec (target : InvocationVector) (value : LinearExpression)
    (s : CircuitBuilder) :
    let r := s.bindInput target value
    r.2.regions = s.regions ∧ r.2.publicWidths = s.publicWidths ∧
      r.2.publicOutputs = s.publicOutputs ∧ r.2.invocationOrder = s.invocationOrder ∧
      r.2.assertions = s.assertions ∧ r.2.privateInputs.size = s.privateInputs.size ∧
      (∀ id home, s.home? id = some home → r.2.home? id = some home) ∧
      (∀ id home, r.2.home? id = some home →
        s.home? id = some home ∨ (home = target ∧ r.1 = .privateInput id)) ∧
      (r.1 = .expression value ∨ ∃ id, r.1 = .privateInput id ∧
        value = .whole value.width (.privateInput id) ∧ r.2.home? id = some target) := by
  simp only [CircuitBuilder.bindInput]
  cases hw : value.asWholePrivate with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => .inl h, .inl rfl⟩
  | some id =>
    dsimp only
    cases hp : s.privateInputs[id]? with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => .inl h, .inl rfl⟩
    | some entry =>
      obtain ⟨width, home⟩ := entry
      cases home with
      | some h =>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => .inl h, .inl rfl⟩
      | none =>
        dsimp only
        split
        · have hlt : id < s.privateInputs.size := (Array.getElem?_eq_some_iff.mp hp).1
          have hother : ∀ id', id' ≠ id →
              ({ s with privateInputs := s.privateInputs.set! id (width, some target) } :
                CircuitBuilder).home? id' = s.home? id' := fun id' hid => by
            simp only [CircuitBuilder.home?, Array.set!_eq_setIfInBounds,
              Array.getElem?_setIfInBounds_ne (Ne.symm hid)]
          have hself :
              ({ s with privateInputs := s.privateInputs.set! id (width, some target) } :
                CircuitBuilder).home? id = some target := by
            simp [CircuitBuilder.home?, Array.getElem?_setIfInBounds_self_of_lt hlt]
          refine ⟨rfl, rfl, rfl, rfl, rfl, by simp, fun id' home' h' => ?_, fun id' home' h' => ?_,
            .inr ⟨id, rfl, eq_whole_of_asWholePrivate hw, hself⟩⟩
          · by_cases hid : id' = id
            · subst hid; simp [CircuitBuilder.home?, hp] at h'
            · rw [hother id' hid]; exact h'
          · by_cases hid : id' = id
            · subst hid; rw [hself, Option.some.injEq] at h'; exact .inr ⟨h'.symm, rfl⟩
            · rw [hother id' hid] at h'; exact .inl h'
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => .inl h, .inl rfl⟩

/-- A source for input `value` with target `target`: its expression, or the private input it is,
living in `target` in `s`. -/
def SourceOf (s : CircuitBuilder) (target : InvocationVector) (value : LinearExpression)
    (src : InputSource) : Prop :=
  src = .expression value ∨ ∃ id, src = .privateInput id ∧
    value = .whole value.width (.privateInput id) ∧ s.home? id = some target

theorem SourceOf.grow {s t : CircuitBuilder}
    (h : ∀ id home, s.home? id = some home → t.home? id = some home) {target : InvocationVector}
    {value : LinearExpression} {src : InputSource} (hs : SourceOf s target value src) :
    SourceOf t target value src := by
  rcases hs with hs | ⟨id, h1, h2, h3⟩
  · exact .inl hs
  · exact .inr ⟨id, h1, h2, h _ _ h3⟩

/-- What binding a call's inputs does: `bindInput_spec`, input by input. -/
theorem run_bindInputs (target : Nat → InvocationVector) :
    ∀ (pairs : List (NamedVector × LinearExpression)) (s : CircuitBuilder),
      let r := (pairs.mapM fun (p : NamedVector × LinearExpression) =>
        bindInput (target p.1.id) p.2).run s
      r.2.regions = s.regions ∧ r.2.publicWidths = s.publicWidths ∧
        r.2.publicOutputs = s.publicOutputs ∧ r.2.invocationOrder = s.invocationOrder ∧
        r.2.assertions = s.assertions ∧ r.2.privateInputs.size = s.privateInputs.size ∧
        (∀ id home, s.home? id = some home → r.2.home? id = some home) ∧
        (∀ id home, r.2.home? id = some home → s.home? id = some home ∨
          ∃ k, ∃ (h₁ : k < r.1.length) (h₂ : k < pairs.length),
            home = target pairs[k].1.id ∧ r.1[k] = .privateInput id) ∧
        r.1.length = pairs.length ∧
        ∀ k (h₁ : k < r.1.length) (h₂ : k < pairs.length),
          SourceOf r.2 (target pairs[k].1.id) pairs[k].2 r.1[k]
  | [], s => by
    rw [run_mapM_nil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => .inl h, rfl,
      fun _ h => absurd h (by simp)⟩
  | (named, value) :: pairs, s => by
    rw [run_mapM_cons, run_bindInput]
    obtain ⟨r1, p1, o1, i1, a1, s1, h1, back1, src⟩ := bindInput_spec (target named.id) value s
    obtain ⟨r2, p2, o2, i2, a2, s2, h2, back2, len, srcs⟩ :=
      run_bindInputs target pairs (s.bindInput (target named.id) value).2
    refine ⟨r2.trans r1, p2.trans p1, o2.trans o1, i2.trans i1, a2.trans a1, s2.trans s1,
      fun id home h => h2 _ _ (h1 _ _ h), fun id home h => ?_, by simpa using len,
      fun k hk₁ hk₂ => ?_⟩
    · rcases back2 id home h with h | ⟨k, hk₁, hk₂, hk, hsrc⟩
      · rcases back1 id home h with h | ⟨hh, hsrc⟩
        · exact .inl h
        · exact .inr ⟨0, by simp, by simp, hh, by simpa using hsrc⟩
      · exact .inr ⟨k + 1, by simpa using hk₁, by simpa using hk₂, by simpa using hk,
          by simpa using hsrc⟩
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact SourceOf.grow h2 src
      | succ k =>
        simp only [List.getElem_cons_succ]
        exact srcs k (by simpa using hk₁) (by simpa using hk₂)

theorem run_callRegion (region : Nat) (inputs : List LinearExpression) (s : CircuitBuilder) :
    (Internal.callRegion region inputs).run s =
      let r := s.regions[region]!
      let q := (bindInputs region r.invocations r.chip inputs).run s
      (r.chip.outputs.map fun named =>
          Linear.whole (r.chip.committedWidth named.id)
            (.invocation ⟨region, r.invocations, named.id⟩),
        { q.2 with
          regions := q.2.regions.modify region fun r' =>
            { r' with inputSources := r'.inputSources ++ q.1.toArray,
                      invocations := r.invocations + 1 }
          invocationOrder := q.2.invocationOrder.push (region, r.invocations) }) := rfl

theorem getElem!_modify {α : Type} [Inhabited α] (xs : Array α) (i j : Nat) (f : α → α) :
    (xs.modify i f)[j]! = if i = j ∧ j < xs.size then f xs[j]! else xs[j]! := by
  by_cases hj : j < xs.size
  · rw [getElem!_pos _ j (by simpa using hj), Array.getElem_modify, getElem!_pos _ j hj]
    by_cases hij : i = j <;> simp [hij, hj]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]; simp [hj]

/-- **A call of a region**, from state `s`, whose region `region` has chip `chip` and `inv`
invocations, with one input of the chip's width per chip input. The call is the region's next
invocation, `inv`, and the next in call order; each input's source is its expression or the
private input it is, which then lives there, and no other private input comes to live anywhere.
The chip's constraints hold on the invocation, and its inputs equal the values passed, in every
circuit the call grows into. -/
theorem call_spec (s : CircuitBuilder) (region : Nat) (chip : Chip) (inputs : List LinearExpression)
    (hr : region < s.regions.size) (hchip : (s.regions[region]!).chip = chip)
    (inv : Nat) (hinv : (s.regions[region]!).invocations = inv)
    (hlen : inputs.length = chip.inputs.length)
    (hw : ∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length),
      inputs[k].width = chip.committedWidth chip.inputs[k].id) :
    AssemblySpec (· = s) (Internal.callRegion region inputs)
      (fun _ _ t => t.regions.size = s.regions.size ∧
        (∀ r, (t.regions[r]!).invocations =
          if r = region then inv + 1 else (s.regions[r]!).invocations) ∧
        t.invocationOrder = s.invocationOrder.push (region, inv) ∧
        t.publicOutputs = s.publicOutputs ∧ t.publicWidths = s.publicWidths ∧
        t.assertions = s.assertions ∧ t.privateInputs.size = s.privateInputs.size ∧
        (∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length), ∃ src,
          (t.regions[region]!).inputSources[inv * chip.inputs.length + k]? = some src ∧
          SourceOf t ⟨region, inv, chip.inputs[k].id⟩ inputs[k] src) ∧
        ∀ id home, t.home? id = some home → s.home? id = some home ∨
          ∃ k, ∃ (_ : k < chip.inputs.length), home = ⟨region, inv, chip.inputs[k].id⟩ ∧
            (t.regions[region]!).inputSources[inv * chip.inputs.length + k]? =
              some (.privateInput id))
      (fun _ F e => chip.Holds (fun id => e.vec ⟨region, inv, id⟩) ∧
        ∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length), ∀ row < 64,
          row < chip.committedWidth chip.inputs[k].id →
          e.vec ⟨region, inv, chip.inputs[k].id⟩ row = F.eval e inputs[k] row) := by
  intro s' hs hs'
  subst hs'
  rw [run_callRegion]
  dsimp only
  generalize hR0 : s'.regions[region]! = R0 at hchip hinv ⊢
  subst hchip hinv
  have hwidths : inputs.map (·.width) = R0.chip.inputs.map (R0.chip.committedWidth ·.id) :=
    List.ext_getElem (by simp [hlen]) fun k h₁ h₂ => by
      simpa using hw k (by simpa using h₂) (by simpa using h₁)
  rw [bindInputs, ite_eq_left_of_eq_true _ _ (eq_true hwidths)]
  obtain ⟨qr, qp, qo, qi, qa, qs, qh, qback, qlen, qsrc⟩ :=
    run_bindInputs (fun c => ⟨region, R0.invocations, c⟩) (R0.chip.inputs.zip inputs) s'
  generalize hq : ((R0.chip.inputs.zip inputs).mapM fun p =>
    bindInput ⟨region, R0.invocations, p.1.id⟩ p.2).run s' = q
    at qr qp qo qi qa qs qh qback qlen qsrc ⊢
  have hzip : (R0.chip.inputs.zip inputs).length = R0.chip.inputs.length := by simp [hlen]
  have hsrcsize : R0.inputSources.size = R0.invocations * R0.chip.inputs.length := by
    have := hs region hr; rwa [hR0] at this
  have hR0' : s'.regions[region] = R0 := by rw [← getElem!_pos s'.regions region hr]; exact hR0
  -- The region after the call, and the others.
  have hnew : (q.2.regions.modify region fun r' =>
      { r' with inputSources := r'.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 })[region]! =
      { R0 with inputSources := R0.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 } := by
    rw [getElem!_modify, qr]
    simp [show region = region ∧ region < s'.regions.size from ⟨rfl, hr⟩, hR0']
  have hold : ∀ r, r ≠ region → (q.2.regions.modify region fun r' =>
      { r' with inputSources := r'.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 })[r]! = s'.regions[r]! := by
    intro r hne
    rw [getElem!_modify, qr]
    simp [Ne.symm hne]
  have hsize : (q.2.regions.modify region fun r' =>
      { r' with inputSources := r'.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 }).size = s'.regions.size := by simp [qr]
  -- Source `k` sits after the sources of the invocations before.
  have hidx : ∀ k (hk : k < q.1.length),
      (R0.inputSources ++ q.1.toArray)[R0.invocations * R0.chip.inputs.length + k]? =
        some q.1[k] := by
    intro k hk
    rw [← Array.getElem?_toList, Array.toList_append,
      List.getElem?_append_right (by simp [hsrcsize]), Array.length_toList, hsrcsize,
      Nat.add_sub_cancel_left, Array.getElem?_toList, List.getElem?_toArray,
      List.getElem?_eq_getElem hk]
  have hsrcs : ∀ k (h₁ : k < R0.chip.inputs.length) (h₂ : k < inputs.length), ∃ src,
      (R0.inputSources ++ q.1.toArray)[R0.invocations * R0.chip.inputs.length + k]? =
        some src ∧
      SourceOf q.2 ⟨region, R0.invocations, R0.chip.inputs[k].id⟩ inputs[k] src := by
    intro k h₁ h₂
    have hk : k < (R0.chip.inputs.zip inputs).length := by rw [hzip]; exact h₁
    have hsrc := qsrc k (by rw [qlen]; exact hk) hk
    simp only [List.getElem_zip] at hsrc
    exact ⟨q.1[k]'(by rw [qlen]; exact hk), hidx k _, hsrc⟩
  refine ⟨?wf, ?grows, ⟨hsize, fun r => ?_, by rw [qi], qo, qp, qa, qs,
    fun k h₁ h₂ => by rw [hnew]; exact hsrcs k h₁ h₂, fun id home hh => ?_⟩, ?sem⟩
  case wf =>
    intro r hrlt
    rw [hsize] at hrlt
    by_cases hre : r = region
    · subst hre; rw [hnew]; simp [hsrcsize, qlen, hzip, Nat.succ_mul]
    · rw [hold r hre]; exact hs r hrlt
  case grows =>
    refine ⟨by rw [hsize]; exact Nat.le_refl _, fun r hrlt => ?_, by simp [qo], qh, by simp [qi],
      by simp [qa]⟩
    by_cases hre : r = region
    · subst hre; rw [hnew, hR0]
      exact ⟨rfl, Nat.le_succ _, by simp⟩
    · rw [hold r hre]; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩
  · by_cases hre : r = region
    · subst hre; rw [hnew]; simp
    · rw [hold r hre]; simp [hre]
  · rcases qback id home hh with h0 | ⟨k, h₁, h₂, hk, hsrc⟩
    · exact .inl h0
    · refine .inr ⟨k, by rw [hzip] at h₂; exact h₂, by simpa using hk, ?_⟩
      rw [hnew, hidx k h₁, hsrc]
  case sem =>
    rintro F e hG hH
    change F.Holds e at hH
    obtain ⟨hc, hi, hpre⟩ := hG.region region (by rw [hsize]; exact hr)
    rw [hnew] at hc hi hpre
    replace hc : (F.regions[region]!).chip = R0.chip := hc
    refine ⟨?_, fun k h₁ h₂ row h64 hrow => ?_⟩
    · -- The chip's constraints hold on the new invocation.
      have := hH.1 region R0.invocations (Nat.lt_of_lt_of_le (by rw [hsize]; exact hr) hG.regions)
        (by simp at hi; omega)
      rwa [hc] at this
    · obtain ⟨src, hidx, hsrc⟩ := hsrcs k h₁ h₂
      -- The source, in the circuit the call grows into.
      rcases SourceOf.grow (t := F) (fun id home h => hG.homes id home h) hsrc with
        hexp | ⟨id, -, hwhole, hhome⟩
      · -- An expression: its copy constraint makes the input equal it.
        have hmem : (region, R0.invocations) ∈ F.invocationOrder.toList := by
          obtain ⟨t, ht⟩ := hG.invocationOrder
          rw [← ht]; simp
        refine finish_call F e hH.2 hmem (named := R0.chip.inputs[k]) (i := k)
          ?_ ?_ h64 (by rw [hc]; exact hrow)
        · rw [hc, List.mem_zipIdx_iff_getElem?]; simp [h₁]
        · rw [hc, ← Array.getElem?_toList, getElem?_of_prefix hpre
            (by rw [Array.getElem?_toList]; exact hidx), hexp]
      · -- A private input living here: its value is this input's.
        rw [hwhole]
        simp only [CircuitBuilder.eval, Linear.eval, Linear.whole,
          termsAt_cons, termsAt_nil, bitAt_whole, Nat.zero_testBit, Bool.xor_false]
        have hrw : row < inputs[k].width := by rw [hw k h₁ h₂]; exact hrow
        simp only [hrw, decide_true, Bool.true_and, CircuitBuilder.val, hhome]

end Arithmetization
