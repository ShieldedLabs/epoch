import Epoch.Arithmetization.Statement

/-!
# What a statement's copy constraints mean

A copy constraint holds when, on each of its 64 rows, the XOR of its committed placements is its
constant XOR its public placements. This file shows that `normalize` keeps the XOR a list of
placements makes, bit by bit, and so that the copy constraints `finish` writes say what the
builder meant: each call input fed by an expression equals the expression, and each public
output equals its value, with every private input read where it lives.
-/

namespace Arithmetization

/-! ## XOR of a list of bits -/

/-- The XOR of a list of bits. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorList bs

@[simp] theorem xorList_nil : xorList [] = false := rfl
@[simp] theorem xorList_cons (b : Bool) (bs : List Bool) : xorList (b :: bs) = (b ^^ xorList bs) :=
  rfl

@[simp] theorem xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = (xorList l₁ ^^ xorList l₂) := by
  induction l₁ with
  | nil => simp
  | cons b bs ih => simp [ih]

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

/-- Bit `row` of placement `p`, with `val` the bits of its sources. -/
def Placement.bitAt {S : Type} (val : S → Bits) (p : Placement S) (row : Nat) : Bool :=
  decide (p.destinationLow ≤ row ∧ row < p.destinationLow + p.length) &&
    val p.source (p.sourceLow + (row - p.destinationLow))

/-- Bit `row` of the XOR of `terms`. -/
def termsAt {S : Type} (val : S → Bits) (terms : List (Placement S)) (row : Nat) : Bool :=
  xorList (terms.map fun p => p.bitAt val row)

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

/-- The bits of an origin in the statement `s` builds: a private input's are those of the
invocation vector it lives in, or zero if it lives in none. -/
def StatementBuilder.val (s : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) : Origin → Bits
  | .invocation v => vec v
  | .publicValue id => pubBits id
  | .privateInput id =>
    match s.home? id with
    | some home => vec home
    | none => fun _ => false

/-- The bits of a linear expression. -/
def LinearExpression.eval (val : Origin → Bits) (e : LinearExpression) : Bits :=
  fun row => termsAt val e.terms row ^^ e.constant.testBit row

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
theorem groundVal_resolveOrigin (s : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (origin : Origin) :
    groundVal vec pubBits (s.resolveOrigin origin) = s.val vec pubBits origin := by
  cases origin with
  | invocation v => rfl
  | publicValue id => rfl
  | privateInput id =>
    simp only [StatementBuilder.resolveOrigin, StatementBuilder.val]
    cases s.home? id <;> rfl

/-- Reading each private input where it lives keeps an expression's terms' value. -/
theorem termsAt_resolve (s : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (e : LinearExpression) (row : Nat) :
    termsAt (groundVal vec pubBits) (s.resolve e).terms row =
      termsAt (s.val vec pubBits) e.terms row := by
  simp only [StatementBuilder.resolve]
  rw [termsAt_normalize]
  induction e.terms with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, termsAt_cons, termsAt_cons, ih]
    simp only [Placement.bitAt, groundVal_resolveOrigin]

/-- A whole placement's bit: the source's, below the width. -/
theorem bitAt_whole {S : Type} (val : S → Bits) (source : S) (width row : Nat) :
    (Placement.whole source width).bitAt val row = (decide (row < width) && val source row) := by
  simp [Placement.whole, Placement.bitAt]

/-- The copy constraint equating `target` with `e` makes them equal, below the width and the
64 rows. -/
theorem equate_holds (s : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (e : LinearExpression) (target : Origin) (width : Nat)
    (h : (s.equate e target width).Holds vec pubBits) {row : Nat} (h64 : row < 64)
    (hw : row < width) :
    groundVal vec pubBits target row = e.eval (s.val vec pubBits) row := by
  have hrow := h row h64
  simp only [StatementBuilder.equate] at hrow
  have hsplit := termsAt_copyConstraint vec pubBits
    (normalize ((s.resolve e).terms ++ [Placement.whole target width])) (s.resolve e).constant row
  rw [termsAt_normalize, termsAt_append, termsAt_resolve, termsAt_cons, termsAt_nil, bitAt_whole,
    hrow] at hsplit
  simp only [copyConstraint, StatementBuilder.resolve, hw, decide_true, Bool.true_and,
    Bool.xor_false, Bool.xor_assoc, Bool.xor_self] at hsplit
  simp only [LinearExpression.eval, ← hsplit]
  cases termsAt (s.val vec pubBits) e.terms row <;> simp

/-! ## What `finish` says -/

/-- If the finished statement's copy constraints hold, each call input fed by an expression
equals it, below its width. -/
theorem finish_call (s : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (h : ∀ c ∈ s.finish.copyConstraints, c.Holds vec pubBits)
    {region invocation : Nat} (hmem : (region, invocation) ∈ s.invocationOrder.toList)
    {named : NamedVector} {i : Nat} (hni : (named, i) ∈ (s.regions[region]!).chip.inputs.zipIdx)
    {e : LinearExpression}
    (hsrc : (s.regions[region]!).inputSources[invocation * (s.regions[region]!).chip.inputs.length
      + i]! = .expression e)
    {row : Nat} (h64 : row < 64) (hw : row < (s.regions[region]!).chip.committedWidth named.id) :
    vec ⟨region, invocation, named.id⟩ row = e.eval (s.val vec pubBits) row := by
  refine equate_holds s vec pubBits e (.invocation ⟨region, invocation, named.id⟩) _ (h _ ?_) h64 hw
  simp only [StatementBuilder.finish]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(region, invocation), hmem, ?_⟩)
  simp only [StatementBuilder.callConstraints]
  exact List.mem_filterMap.mpr ⟨(named, i), hni, by simp [hsrc]⟩

/-- If the finished statement's copy constraints hold, each public output equals its value,
below its width. -/
theorem finish_publicOutput (s : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (h : ∀ c ∈ s.finish.copyConstraints, c.Holds vec pubBits)
    {id : Nat} {e : LinearExpression} (hmem : (id, e) ∈ s.publicOutputs.toList)
    {row : Nat} (h64 : row < 64) (hw : row < e.width) :
    pubBits id row = e.eval (s.val vec pubBits) row := by
  refine equate_holds s vec pubBits e (.publicValue id) _ (h _ ?_) h64 hw
  simp only [StatementBuilder.finish]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(id, e), hmem, rfl⟩)

end Arithmetization
