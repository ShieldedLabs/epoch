import Epoch.Arithmetization.Statement
import Epoch.Proofs.Arithmetization.Program
import Epoch.Proofs.Arithmetization.Addition
import Epoch.Proofs.Lists

/-!
# What a statement's copy constraints mean

A copy constraint holds when, on each of its 64 rows, the XOR of its committed placements is its
constant XOR its public placements. This file shows that `normalize` keeps the XOR a list of
placements makes, bit by bit, and so that the copy constraints `finish` writes say what the
builder meant: each call input fed by an expression equals the expression, and each public
output equals its value, with every private input read where it lives.

It then gives statement programs specifications in the program logic of
`Epoch/Proofs/Arithmetization/Program.lean`, which chip programs share (`StatementSpec` is its
instance), and each operation its specification. `callChip_spec` is a call through its chip's
interface table: a chip's proof checks the table once, in the kernel, and every call to it then
gets each input's equality with the value passed and its typed outputs.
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

/-! ## Statement states -/


/-- Each region of `s` holds one input source per input of each invocation. -/
def StatementBuilder.WF (s : StatementBuilder) : Prop :=
  ∀ r < s.regions.size, (s.regions[r]!).inputSources.size =
    (s.regions[r]!).invocations * (s.regions[r]!).chip.inputs.length

/-- The statement `F` finishes as holds on invocation vectors `vec` and public values `pubBits`:
every invocation's chip constraints, and every copy constraint. -/
def StatementBuilder.Holds (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) : Prop :=
  (∀ r inv, r < F.regions.size → inv < (F.regions[r]!).invocations →
    (F.regions[r]!).chip.Holds fun id => vec ⟨r, inv, id⟩) ∧
  ∀ c ∈ F.finish.copyConstraints, c.Holds vec pubBits

/-- `t` extends `s`: it keeps each region's chip, invocations and input sources, each public
output, each private input's home, and the call order, adding only after them. -/
structure StatementBuilder.Grows (s t : StatementBuilder) : Prop where
  regions : s.regions.size ≤ t.regions.size
  region : ∀ r < s.regions.size, (t.regions[r]!).chip = (s.regions[r]!).chip ∧
    (s.regions[r]!).invocations ≤ (t.regions[r]!).invocations ∧
    (s.regions[r]!).inputSources.toList <+: (t.regions[r]!).inputSources.toList
  publicOutputs : s.publicOutputs.toList <+: t.publicOutputs.toList
  homes : ∀ id home, s.home? id = some home → t.home? id = some home
  invocationOrder : s.invocationOrder.toList <+: t.invocationOrder.toList

theorem StatementBuilder.Grows.refl (s : StatementBuilder) : s.Grows s :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun _ _ h => h, List.prefix_refl _⟩

theorem StatementBuilder.Grows.trans {s t u : StatementBuilder} (h₁ : s.Grows t) (h₂ : t.Grows u) :
    s.Grows u := by
  refine ⟨Nat.le_trans h₁.regions h₂.regions, fun r hr => ?_,
    h₁.publicOutputs.trans h₂.publicOutputs,
    fun id home h => h₂.homes id home (h₁.homes id home h),
    h₁.invocationOrder.trans h₂.invocationOrder⟩
  obtain ⟨c₁, i₁, p₁⟩ := h₁.region r hr
  obtain ⟨c₂, i₂, p₂⟩ := h₂.region r (Nat.lt_of_lt_of_le hr h₁.regions)
  exact ⟨c₂.trans c₁, Nat.le_trans i₁ i₂, p₁.trans p₂⟩

/-- Region `region` of `s` exists and has chip `chip`. -/
def StatementBuilder.HasRegion (region : Nat) (chip : Chip) (s : StatementBuilder) : Prop :=
  region < s.regions.size ∧ (s.regions[region]!).chip = chip

theorem StatementBuilder.HasRegion.grow {region : Nat} {chip : Chip} {s t : StatementBuilder}
    (h : s.HasRegion region chip) (hG : s.Grows t) : t.HasRegion region chip :=
  ⟨Nat.lt_of_lt_of_le h.1 hG.regions, (hG.region region h.1).1.trans h.2⟩

/-! ## Values as words -/

/-- The `w`-bit word a value holds, in a finished statement. -/
abbrev wordOf {w : Nat} (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (v : Value w) : BitVec w :=
  toWord w (F.eval vec pubBits v.expr)

/-- The words of a vector of values. -/
abbrev wordsOf {w n : Nat} (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (v : Vector (Value w) n) : Vector (BitVec w) n :=
  Vector.ofFn fun k => wordOf F vec pubBits v[k]

theorem eval_whole (F : StatementBuilder) (vec : InvocationVector → Bits) (pubBits : Nat → Bits)
    (w : Nat) (o : Origin) {row : Nat} (h : row < w) :
    F.eval vec pubBits (.whole w o) row = F.val vec pubBits o row := by
  simp [LinearExpression.eval, LinearExpression.whole, bitAt_whole, h]

theorem eval_constant (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (w n row : Nat) :
    F.eval vec pubBits (Value.constant w n).expr row = n.testBit row := by
  simp [LinearExpression.eval, Value.constant]

theorem wordOf_constant (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) (w n : Nat) :
    wordOf F vec pubBits (Value.constant w n) = BitVec.ofNat w n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  simp [wordOf, eval_constant, hi]

/-! ## Specifications -/

/-- The statement builder's states, as specifications see them: an assignment is the bits of the
invocation vectors and of the public values. -/
def statementLogic : Logic StatementBuilder ((InvocationVector → Bits) × (Nat → Bits)) where
  WF    := StatementBuilder.WF
  Grows := StatementBuilder.Grows
  refl  := StatementBuilder.Grows.refl
  trans := StatementBuilder.Grows.trans
  Holds := fun F e => F.Holds e.1 e.2

/-- A specification of statement program `prog` (see `Logic.Spec`), with its meaning `φ` stated
on the invocation vectors' and public values' bits. -/
abbrev StatementSpec {α : Type} (pre : StatementBuilder → Prop) (prog : StatementM α)
    (R : StatementBuilder → α → StatementBuilder → Prop)
    (φ : α → StatementBuilder → (InvocationVector → Bits) → (Nat → Bits) → Prop) : Prop :=
  statementLogic.Spec pre prog R fun r F e => φ r F e.1 e.2

theorem run_mapM_nil {α β : Type} (f : α → StatementM β) (s : StatementBuilder) :
    (([] : List α).mapM f).run s = ([], s) := rfl

theorem run_mapM_cons {α β : Type} (f : α → StatementM β) (a : α) (l : List α)
    (s : StatementBuilder) :
    ((a :: l).mapM f).run s =
      (((f a).run s).1 :: ((l.mapM f).run ((f a).run s).2).1,
       ((l.mapM f).run ((f a).run s).2).2) := by
  rw [List.mapM_cons]; rfl

/-! ## Operations -/

theorem home?_push (s : StatementBuilder) (x : Nat × Option InvocationVector) {id : Nat}
    {home : InvocationVector} (h : s.home? id = some home) :
    ({ s with privateInputs := s.privateInputs.push x } : StatementBuilder).home? id =
      some home := by
  simp only [StatementBuilder.home?] at h ⊢
  have hlt : id < s.privateInputs.size := by
    cases hget : s.privateInputs[id]? with
    | none => simp [hget] at h
    | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
  simp [Array.getElem?_push, show ¬ id = s.privateInputs.size by omega, h]

theorem run_privateInput (w : Nat) (s : StatementBuilder) :
    (privateInput w).run s =
      (Value.whole w (.privateInput s.privateInputs.size),
       { s with privateInputs := s.privateInputs.push (w, none) }) := rfl

/-- A private input is the whole of the next private input. -/
theorem privateInput_spec (pre : StatementBuilder → Prop) (w : Nat) :
    StatementSpec pre (privateInput w)
      (fun s v t => v = .whole w (.privateInput s.privateInputs.size) ∧
        t.privateInputs.size = s.privateInputs.size + 1 ∧ t.publicWidths = s.publicWidths)
      (fun _ _ _ _ => True) := by
  intro s hs _
  rw [run_privateInput]
  exact ⟨hs, ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩,
    List.prefix_refl _, fun _ _ h => home?_push s _ h, List.prefix_refl _⟩,
    ⟨rfl, by simp, rfl⟩, fun _ _ _ _ => trivial⟩

/-- `n` private inputs are the wholes of the next `n`. -/
theorem privateInputs_spec (pre : StatementBuilder → Prop) (w : Nat) :
    ∀ n, StatementSpec pre (privateInputs n w)
      (fun s v t => (∀ i : Fin n, v[i] = .whole w (.privateInput (s.privateInputs.size + i))) ∧
        t.privateInputs.size = s.privateInputs.size + n ∧ t.publicWidths = s.publicWidths)
      (fun _ _ _ _ => True)
  | 0 => by
    intro s hs _
    simp only [privateInputs, Vector.ofFnM_zero]
    exact ⟨hs, StatementBuilder.Grows.refl s, ⟨fun i => i.elim0, rfl, rfl⟩, fun _ _ _ _ => trivial⟩
  | n + 1 => by
    have hsplit : privateInputs (n + 1) w = (do
        let as ← privateInputs n w
        let a ← privateInput w
        Pure.pure (as.push a)) := by
      simp only [privateInputs]; rw [Vector.ofFnM_succ]
    refine Logic.Spec.intro fun s wf hp => ?_
    rw [hsplit]
    refine Logic.step (privateInputs_spec pre w n) wf hp fun as t wf _ ⟨has, ht, htp⟩ => ?_
    refine Logic.step (privateInput_spec (fun _ => True) w) wf trivial
      fun a u wf _ ⟨ha, hu, hup⟩ => ?_
    refine Logic.done wf ⟨fun i => ?_, by rw [hu, ht]; omega, by rw [hup, htp]⟩
      fun _ _ _ _ _ _ => trivial
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ha, ht]
    · have := has j
      simp only [Fin.getElem_fin, Fin.val_castSucc] at this ⊢
      rw [Vector.getElem_push_lt j.isLt]; exact this

theorem run_addRegion (name : String) (chip : Chip) (s : StatementBuilder) :
    (addRegion name chip).run s =
      (s.regions.size, { s with regions := s.regions.push ⟨name, chip, 0, #[]⟩ }) := rfl

/-- A new region is the next region, with chip `chip`. -/
theorem addRegion_spec (pre : StatementBuilder → Prop) (name : String) (chip : Chip) :
    StatementSpec pre (addRegion name chip)
      (fun s r t => r = s.regions.size ∧ t.HasRegion r chip ∧
        t.privateInputs = s.privateInputs ∧ t.publicWidths = s.publicWidths)
      (fun _ _ _ _ => True) := by
  intro s hs _
  rw [run_addRegion]
  refine ⟨fun r hr => ?_, ⟨by simp, fun r hr => ?_, List.prefix_refl _,
    fun _ _ h => h, List.prefix_refl _⟩, ⟨rfl, ⟨by simp, ?_⟩, rfl, rfl⟩,
    fun _ _ _ _ => trivial⟩
  · simp only [Array.size_push] at hr
    by_cases hlt : r < s.regions.size
    · rw [getElem!_pos _ r (by simpa using hr), Array.getElem_push_lt hlt]
      have := hs r hlt; rwa [getElem!_pos _ r hlt] at this
    · have : r = s.regions.size := by omega
      subst this
      rw [getElem!_pos _ _ (by simp)]; simp
  · rw [getElem!_pos _ r (by simp; omega), Array.getElem_push_lt hr, getElem!_pos _ r hr]
    exact ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩
  · rw [getElem!_pos _ _ (by simp)]; simp

theorem publicOutput_eq {w : Nat} (values : List (Value w)) :
    publicOutput values = values.mapM fun value => publishOne value.expr := rfl

theorem run_publishOne (value : LinearExpression) (s : StatementBuilder) :
    (publishOne value).run s =
      (s.publicWidths.size,
       { s with publicWidths := s.publicWidths.push value.width
                publicOutputs := s.publicOutputs.push (s.publicWidths.size, value) }) := rfl

/-- One public output is the next public value, and equals its value. -/
theorem publishOne_spec (pre : StatementBuilder → Prop) (value : LinearExpression) :
    StatementSpec pre (publishOne value)
      (fun s id t => id = s.publicWidths.size ∧
        t.publicWidths = s.publicWidths.push value.width ∧ t.privateInputs = s.privateInputs ∧
        t.regions = s.regions)
      (fun id F vec pubBits => ∀ row < 64, row < value.width →
        pubBits id row = F.eval vec pubBits value row) := by
  intro s hs _
  rw [run_publishOne]
  refine ⟨hs, ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩,
    by simp, fun _ _ h => h, List.prefix_refl _⟩, ⟨rfl, rfl, rfl, rfl⟩,
    fun F e hG hH row h64 hw => ?_⟩
  refine finish_publicOutput F e.1 e.2 hH.2 ?_ h64 hw
  obtain ⟨t, ht⟩ := hG.publicOutputs
  rw [← ht]
  simp

/-- Making `w`-bit values public: they are the next public values, and each equals its value. -/
theorem publicOutput_spec (pre : StatementBuilder → Prop) {w : Nat} :
    ∀ values : List (Value w), StatementSpec pre (publicOutput values)
      (fun s ids t => ids = (List.range values.length).map (s.publicWidths.size + ·) ∧
        t.publicWidths.toList = s.publicWidths.toList ++ List.replicate values.length w ∧
        t.privateInputs = s.privateInputs ∧ t.regions = s.regions)
      (fun ids F vec pubBits => ∀ k (hi : k < ids.length) (hv : k < values.length), ∀ row < 64,
        row < w → pubBits ids[k] row = F.eval vec pubBits values[k].expr row)
  | [] => by
    intro s hs _
    have : (publicOutput ([] : List (Value w))).run s = ([], s) := rfl
    rw [this]
    exact ⟨hs, StatementBuilder.Grows.refl s, ⟨rfl, by simp, rfl, rfl⟩,
      fun _ _ _ _ k hk => absurd hk (by simp)⟩
  | v :: vs => by
    refine Logic.Spec.intro fun s wf hp => ?_
    rw [publicOutput_eq, List.mapM_cons, ← publicOutput_eq]
    refine Logic.step (publishOne_spec pre v.expr) wf hp fun id t wf _ ⟨hid, ht, htp, htr⟩ => ?_
    refine Logic.step (publicOutput_spec (fun _ => True) vs) wf trivial
      fun ids u wf _ ⟨hids, hu, hup, hur⟩ => ?_
    refine Logic.done wf ⟨?_, by rw [hu, ht]; simp [v.width_eq, List.replicate_succ],
      hup.trans htp, hur.trans htr⟩ fun F e _ _ hid hids k hk hv row h64 hw => ?_
    · rw [hids, hid, ht, Array.size_push]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
        List.map_map]
      congr 1
      apply List.map_congr_left; intro k _; simp; omega
    · cases k with
      | zero => exact hid row h64 (by rw [v.width_eq]; exact hw)
      | succ k => exact hids k (by simpa using hk) (by simpa using hv) row h64 hw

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

/-- What binding one call input does: the state changes only by giving a private input a home,
and the input's source is either its expression or the private input it is, which now lives in
`target`. -/
theorem run_bindInput (target : InvocationVector) (value : LinearExpression)
    (s : StatementBuilder) :
    (bindInput target value).run s = s.bindInput target value := rfl

theorem bindInput_spec (target : InvocationVector) (value : LinearExpression)
    (s : StatementBuilder) :
    let r := s.bindInput target value
    r.2.regions = s.regions ∧ r.2.publicWidths = s.publicWidths ∧
      r.2.publicOutputs = s.publicOutputs ∧ r.2.invocationOrder = s.invocationOrder ∧
      r.2.privateInputs.size = s.privateInputs.size ∧
      (∀ id home, s.home? id = some home → r.2.home? id = some home) ∧
      (r.1 = .expression value ∨ ∃ id, r.1 = .privateInput id ∧
        value = .whole value.width (.privateInput id) ∧ r.2.home? id = some target) := by
  simp only [StatementBuilder.bindInput]
  cases hw : value.asWholePrivate with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, .inl rfl⟩
  | some id =>
    dsimp only
    cases hp : s.privateInputs[id]? with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, .inl rfl⟩
    | some entry =>
      obtain ⟨width, home⟩ := entry
      cases home with
      | some h => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, .inl rfl⟩
      | none =>
        dsimp only
        split
        · have hlt : id < s.privateInputs.size := (Array.getElem?_eq_some_iff.mp hp).1
          refine ⟨rfl, rfl, rfl, rfl, by simp, fun id' home' h' => ?_, .inr ⟨id, rfl,
            eq_whole_of_asWholePrivate hw, ?_⟩⟩
          · simp only [StatementBuilder.home?] at h' ⊢
            by_cases hid : id' = id
            · subst hid; simp [hp] at h'
            · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne
                (Ne.symm hid)]
              exact h'
          · simp [StatementBuilder.home?, Array.getElem?_setIfInBounds_self_of_lt hlt]
        · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, .inl rfl⟩

/-- A source for input `value` with target `target`: its expression, or the private input it is,
living in `target` in `s`. -/
def SourceOf (s : StatementBuilder) (target : InvocationVector) (value : LinearExpression)
    (src : InputSource) : Prop :=
  src = .expression value ∨ ∃ id, src = .privateInput id ∧
    value = .whole value.width (.privateInput id) ∧ s.home? id = some target

theorem SourceOf.grow {s t : StatementBuilder}
    (h : ∀ id home, s.home? id = some home → t.home? id = some home) {target : InvocationVector}
    {value : LinearExpression} {src : InputSource} (hs : SourceOf s target value src) :
    SourceOf t target value src := by
  rcases hs with hs | ⟨id, h1, h2, h3⟩
  · exact .inl hs
  · exact .inr ⟨id, h1, h2, h _ _ h3⟩

/-- What binding a call's inputs does. -/
theorem run_bindInputs (target : Nat → InvocationVector) :
    ∀ (pairs : List (NamedVector × LinearExpression)) (s : StatementBuilder),
      let r := (pairs.mapM fun (p : NamedVector × LinearExpression) =>
        bindInput (target p.1.id) p.2).run s
      r.2.regions = s.regions ∧ r.2.publicWidths = s.publicWidths ∧
        r.2.publicOutputs = s.publicOutputs ∧ r.2.invocationOrder = s.invocationOrder ∧
        r.2.privateInputs.size = s.privateInputs.size ∧
        (∀ id home, s.home? id = some home → r.2.home? id = some home) ∧
        r.1.length = pairs.length ∧
        ∀ k (h₁ : k < r.1.length) (h₂ : k < pairs.length),
          SourceOf r.2 (target pairs[k].1.id) pairs[k].2 r.1[k]
  | [], s => by
    rw [run_mapM_nil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, rfl, fun _ h => absurd h (by simp)⟩
  | (named, value) :: pairs, s => by
    rw [run_mapM_cons, run_bindInput]
    obtain ⟨r1, p1, o1, i1, s1, h1, src⟩ := bindInput_spec (target named.id) value s
    obtain ⟨r2, p2, o2, i2, s2, h2, len, srcs⟩ :=
      run_bindInputs target pairs (s.bindInput (target named.id) value).2
    refine ⟨r2.trans r1, p2.trans p1, o2.trans o1, i2.trans i1, s2.trans s1,
      fun id home h => h2 _ _ (h1 _ _ h), by simpa using len, fun k hk₁ hk₂ => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact SourceOf.grow h2 src
    | succ k =>
      simp only [List.getElem_cons_succ]
      exact srcs k (by simpa using hk₁) (by simpa using hk₂)

theorem run_call (region : Nat) (inputs : List LinearExpression) (s : StatementBuilder) :
    (call region inputs).run s =
      let r := s.regions[region]!
      let q := ((r.chip.inputs.zip inputs).mapM fun p =>
        bindInput ⟨region, r.invocations, p.1.id⟩ p.2).run s
      (r.chip.outputs.map fun named =>
          LinearExpression.whole (r.chip.committedWidth named.id)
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

/-- **A call.** Run from a state whose region `region` has chip `chip`, with one input of the
chip's width per chip input: the result is the outputs of a new invocation of the region, whose
chip constraints hold and whose inputs equal the values passed, in every statement it grows
into. -/
theorem call_spec (pre : StatementBuilder → Prop) (region : Nat) (chip : Chip)
    (inputs : List LinearExpression) (hpre : ∀ s, pre s → s.HasRegion region chip)
    (hlen : inputs.length = chip.inputs.length)
    (hw : ∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length),
      inputs[k].width = chip.committedWidth chip.inputs[k].id) :
    StatementSpec pre (call region inputs)
      (fun s outs t => t.publicWidths = s.publicWidths ∧
        t.privateInputs.size = s.privateInputs.size ∧ t.regions.size = s.regions.size ∧
        outs = chip.outputs.map (fun o => LinearExpression.whole (chip.committedWidth o.id)
          (.invocation ⟨region, (s.regions[region]!).invocations, o.id⟩)))
      (fun outs F vec pubBits => ∃ inv,
        outs = chip.outputs.map (fun o =>
          LinearExpression.whole (chip.committedWidth o.id) (.invocation ⟨region, inv, o.id⟩)) ∧
        chip.Holds (fun id => vec ⟨region, inv, id⟩) ∧
        ∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length), ∀ row < 64,
          row < chip.committedWidth chip.inputs[k].id →
          vec ⟨region, inv, chip.inputs[k].id⟩ row = F.eval vec pubBits inputs[k] row) := by
  intro s hs hp
  obtain ⟨hr, hchip⟩ := hpre s hp
  rw [run_call]
  dsimp only
  generalize hR0 : s.regions[region]! = R0 at hchip ⊢
  subst hchip
  obtain ⟨qr, qp, qo, qi, qs, qh, qlen, qsrc⟩ :=
    run_bindInputs (fun c => ⟨region, R0.invocations, c⟩) (R0.chip.inputs.zip inputs) s
  generalize hq : ((R0.chip.inputs.zip inputs).mapM fun p =>
    bindInput ⟨region, R0.invocations, p.1.id⟩ p.2).run s = q at qr qp qo qi qs qh qlen qsrc ⊢
  have hzip : (R0.chip.inputs.zip inputs).length = R0.chip.inputs.length := by simp [hlen]
  have hsrcsize : R0.inputSources.size = R0.invocations * R0.chip.inputs.length := by
    have := hs region hr; rwa [hR0] at this
  -- The region after the call.
  have hnew : (q.2.regions.modify region fun r' =>
      { r' with inputSources := r'.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 })[region]! =
      { R0 with inputSources := R0.inputSources ++ q.1.toArray,
                invocations := R0.invocations + 1 } := by
    have hR0' : s.regions[region] = R0 := by rw [← getElem!_pos s.regions region hr]; exact hR0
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
  refine ⟨?wf, ?grows, ⟨qp, qs, hsize, rfl⟩, ?sem⟩
  case wf =>
    intro r hrlt
    rw [hsize] at hrlt
    by_cases hre : r = region
    · subst hre; rw [hnew]; simp [hsrcsize, qlen, hzip, Nat.succ_mul]
    · rw [hold r hre]; exact hs r hrlt
  case grows =>
    refine ⟨by rw [hsize]; exact Nat.le_refl _, fun r hrlt => ?_, by simp [qo], qh, by simp [qi]⟩
    by_cases hre : r = region
    · subst hre; rw [hnew, hR0]
      exact ⟨rfl, Nat.le_succ _, by simp⟩
    · rw [hold r hre]; exact ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩
  case sem =>
    rintro F ⟨vec, pubBits⟩ hG hH
    change F.Holds vec pubBits at hH
    refine ⟨R0.invocations, rfl, ?_, ?_⟩
    · -- The chip's constraints hold on the new invocation.
      have hrF : region < F.regions.size := Nat.lt_of_lt_of_le (by rw [hsize]; exact hr) hG.regions
      obtain ⟨hc, hi, -⟩ := hG.region region (by rw [hsize]; exact hr)
      rw [hnew] at hc hi
      have := hH.1 region R0.invocations hrF (by simp at hi; omega)
      rwa [hc] at this
    · intro k h₁ h₂ row h64 hrow
      have hk : k < (R0.chip.inputs.zip inputs).length := by rw [hzip]; exact h₁
      have hsrc := qsrc k (by rw [qlen]; exact hk) hk
      simp only [List.getElem_zip] at hsrc
      -- The source, in the statement the call grows into.
      have hsrcF := SourceOf.grow (t := F) (fun id home h => hG.homes id home h) hsrc
      rcases hsrcF with hexp | ⟨id, -, hwhole, hhome⟩
      · -- An expression: its copy constraint makes the input equal it.
        obtain ⟨hc, -, hpre⟩ := hG.region region (by rw [hsize]; exact hr)
        rw [hnew] at hc hpre
        replace hc : (F.regions[region]!).chip = R0.chip := hc
        have hidx : (F.regions[region]!).inputSources[R0.invocations * R0.chip.inputs.length + k]?
            = some (.expression inputs[k]) := by
          rw [← Array.getElem?_toList]
          refine getElem?_of_prefix hpre ?_
          simp only [Array.toList_append]
          rw [List.getElem?_append_right (by simp [hsrcsize]), Array.length_toList, hsrcsize,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by rw [qlen]; exact hk), hexp]
        have hmem : (region, R0.invocations) ∈ F.invocationOrder.toList := by
          obtain ⟨t, ht⟩ := hG.invocationOrder
          rw [← ht]; simp
        refine finish_call F vec pubBits hH.2 hmem (named := R0.chip.inputs[k]) (i := k)
          ?_ ?_ h64 (by rw [hc]; exact hrow)
        · rw [hc, List.mem_zipIdx_iff_getElem?]; simp [h₁]
        · rw [hc]
          obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hidx
          rw [getElem!_pos (F.regions[region]!).inputSources _ hlt]
          exact heq
      · -- A private input living here: its value is this input's.
        rw [hwhole]
        simp only [StatementBuilder.eval, LinearExpression.eval, LinearExpression.whole,
          termsAt_cons, termsAt_nil, bitAt_whole, Nat.zero_testBit, Bool.xor_false]
        have hrw : row < inputs[k].width := by rw [hw k h₁ h₂]; exact hrow
        simp only [hrw, decide_true, Bool.true_and, StatementBuilder.val, hhome]

/-! ## Calls through a chip's interface -/

/-- A run of a chip's inputs or outputs of one width: their committed vectors, in order. -/
structure Segment where
  width : Nat
  ids   : List Nat
  deriving DecidableEq

/-- Each committed vector of `segments`, with its width, in order. -/
def Segment.flatten (segments : List Segment) : List (Nat × Nat) :=
  segments.flatMap fun g => g.ids.map (·, g.width)

/-- A chip's interface: its inputs and its outputs, in declaration order, in segments. A call
passes one list of values per input segment. -/
structure Interface where
  inputs  : List Segment
  outputs : List Segment
  deriving DecidableEq

/-- `I` is `chip`'s interface. A chip's proof checks this once, in the kernel. -/
def Interface.Of (I : Interface) (chip : Chip) : Prop :=
  chip.inputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.inputs ∧
  chip.outputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.outputs

instance (I : Interface) (chip : Chip) : Decidable (I.Of chip) := by
  unfold Interface.Of; infer_instance

/-- The outputs of invocation `inv` of region `region`, as interface `I` lists them. -/
def Interface.outputValues (I : Interface) (region inv : Nat) : List LinearExpression :=
  (Segment.flatten I.outputs).map fun (id, w) => .whole w (.invocation ⟨region, inv, id⟩)

/-- Vector `id` of invocation `inv` of region `region` equals `x` below width `w`, in `F`. -/
def InputIs (F : StatementBuilder) (vec : InvocationVector → Bits) (pubBits : Nat → Bits)
    (region inv w id : Nat) (x : LinearExpression) : Prop :=
  ∀ row < w, row < 64 → vec ⟨region, inv, id⟩ row = F.eval vec pubBits x row

/-- Segments related to lists of values one by one, flattened, are related element by element. -/
theorem forall₂_flatten {R : Nat × Nat → LinearExpression → Prop} :
    ∀ {segments : List Segment} {args : List (List LinearExpression)},
      Forall₂ (fun g xs => g.ids.length = xs.length) segments args →
      (Forall₂ R (Segment.flatten segments) args.flatten ↔
        Forall₂ (fun g xs => Forall₂ (fun id x => R (id, g.width) x) g.ids xs) segments args)
  | _, _, .nil => ⟨fun _ => .nil, fun _ => .nil⟩
  | g :: _, xs :: _, .cons hlen rest => by
    simp only [Segment.flatten, List.flatMap_cons, List.flatten_cons] at rest ⊢
    have hl : (g.ids.map (·, g.width)).length = xs.length := by simpa using hlen
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := h.split hl
      refine .cons ?_ ((forall₂_flatten rest).mp h₂)
      have := (forall₂_map_left_iff (R := R) (f := (·, g.width))).mp h₁
      exact this
    · intro h
      obtain ⟨h₁, h₂⟩ := forall₂_cons_iff.mp h
      exact Forall₂.append (forall₂_map_left_iff.mpr h₁) ((forall₂_flatten rest).mpr h₂)

/-- Values of the widths of segments one by one, flattened, have the flattened widths. -/
theorem map_width_flatten :
    ∀ {segments : List Segment} {args : List (List LinearExpression)},
      Forall₂ (fun g xs => xs.map (·.width) = g.ids.map fun _ => g.width) segments args →
      args.flatten.map (·.width) = (Segment.flatten segments).map Prod.snd
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    simp only [List.flatten_cons, List.map_append, h, Segment.flatten, List.flatMap_cons,
      List.map_map, Function.comp_def]
    rw [map_width_flatten rest]
    simp [Segment.flatten]

/-- **A call, through its chip's interface.** With one list of values per input segment, of its
widths: the outputs are the new invocation's, its chip's constraints hold on its vectors, and
each input vector equals its value, below its width, segment by segment. -/
theorem callChip_spec (pre : StatementBuilder → Prop) (region : Nat) (chip : Chip) (I : Interface)
    (hI : I.Of chip) (args : List (List LinearExpression))
    (hpre : ∀ s, pre s → s.HasRegion region chip)
    (hw : Forall₂ (fun g xs => xs.map (·.width) = g.ids.map fun _ => g.width) I.inputs args) :
    StatementSpec pre (call region args.flatten)
      (fun s outs t => t.publicWidths = s.publicWidths ∧
        t.privateInputs.size = s.privateInputs.size ∧ t.regions.size = s.regions.size ∧
        outs = I.outputValues region (s.regions[region]!).invocations)
      (fun outs F vec pubBits => ∃ inv, outs = I.outputValues region inv ∧
        chip.Holds (fun id => vec ⟨region, inv, id⟩) ∧
        Forall₂ (fun g xs => Forall₂ (InputIs F vec pubBits region inv g.width) g.ids xs)
          I.inputs args) := by
  have hcount : Forall₂ (fun g xs => g.ids.length = xs.length) I.inputs args :=
    hw.imp fun g xs h => by simpa using (congrArg List.length h).symm
  -- The widths, flattened, are the chip's input widths.
  have hwidths : args.flatten.map (·.width) =
      chip.inputs.map fun n => chip.committedWidth n.id := by
    rw [map_width_flatten hw, ← hI.1, List.map_map]; rfl
  have hlen : args.flatten.length = chip.inputs.length := by
    have := congrArg List.length hwidths
    simp only [List.length_map] at this
    exact this
  have hflat : chip.inputs.length = (Segment.flatten I.inputs).length := by
    simpa using congrArg List.length hI.1
  refine Logic.mono (call_spec pre region chip args.flatten hpre hlen fun k h₁ h₂ => ?_)
    (fun _ h => h) ?_ ?_
  · have := congrArg (·[k]?) hwidths
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem h₁,
      Option.map_some, Option.some.injEq] at this
    exact this
  · rintro s outs t - - ⟨hp, hs, hr, houts⟩
    exact ⟨hp, hs, hr, by rw [houts, Interface.outputValues, ← hI.2]; simp⟩
  · rintro s outs F e - - - ⟨inv, houts, hholds, hinputs⟩
    refine ⟨inv, by rw [houts, Interface.outputValues, ← hI.2]; simp, hholds, ?_⟩
    refine (forall₂_flatten (R := fun p x => InputIs F e.1 e.2 region inv p.2 p.1 x)
      hcount).mp (forall₂_of_getElem (by omega) fun k h₁ h₂ => ?_)
    have hk : k < chip.inputs.length := by omega
    have hentry : (Segment.flatten I.inputs)[k] =
        (chip.inputs[k].id, chip.committedWidth chip.inputs[k].id) := by
      simp only [← hI.1, List.getElem_map]
    rw [hentry]
    exact fun row hrow h64 => hinputs k hk h₂ row h64 hrow

/-- Values passed for a segment of `n` vectors of `w` bits have its widths. -/
theorem widths_of_values {w n : Nat} (xs : Vector (Value w) n) (ids : Fin n → Nat) :
    (xs.toList.map (·.expr)).map (·.width) = (List.ofFn ids).map fun _ => w := by
  apply List.ext_getElem (by simp)
  intro k _ _
  simp [Value.width_eq]

/-- A value passed for a segment of one vector of `w` bits has its width. -/
theorem widths_of_value {w : Nat} (x : Value w) (id : Nat) :
    [x.expr].map (·.width) = [id].map fun _ => w := by
  simp [Value.width_eq]

/-- A segment of input vectors `ids k` equal to values `xs`: their words are the vectors'. -/
theorem wordsOf_of_inputs {F : StatementBuilder} {vec : InvocationVector → Bits}
    {pubBits : Nat → Bits} {region inv w n : Nat} (ids : Fin n → Nat) (xs : Vector (Value w) n)
    (hw : w ≤ 64)
    (h : Forall₂ (InputIs F vec pubBits region inv w) (List.ofFn ids) (xs.toList.map (·.expr))) :
    wordsOf F vec pubBits xs = Vector.ofFn fun k => toWord w (vec ⟨region, inv, ids k⟩) := by
  apply Vector.ext; intro k hk
  have := h.getElem k (by simpa using hk) (by simpa using hk)
  simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList] at this
  simp only [wordsOf, wordOf, Vector.getElem_ofFn]
  exact toWord_congr fun i hi => (this i hi (by omega)).symm

/-- An input vector `id` equal to `w`-bit value `x`: its word is the vector's. -/
theorem InputIs.wordOf {F : StatementBuilder} {vec : InvocationVector → Bits}
    {pubBits : Nat → Bits} {region inv w id : Nat} {x : Value w} (hw : w ≤ 64)
    (h : InputIs F vec pubBits region inv w id x.expr) :
    wordOf F vec pubBits x = toWord w (vec ⟨region, inv, id⟩) :=
  toWord_congr fun i hi => (h i hi (by omega)).symm

/-- An input vector `id` equal to bit `x`: its bit is the vector's. -/
theorem InputIs.bit {F : StatementBuilder} {vec : InvocationVector → Bits} {pubBits : Nat → Bits}
    {region inv id : Nat} {x : Value 1} (h : InputIs F vec pubBits region inv 1 id x.expr) :
    F.eval vec pubBits x.expr 0 = vec ⟨region, inv, id⟩ 0 :=
  (h 0 (by decide) (by decide)).symm

/-- Output `k` of a call, as `outputsAs` types it, is the call's output `k`, if that has the
width. -/
theorem outputsAs_expr {w n : Nat} {outs : List LinearExpression} (k : Nat) (hk : k < n)
    (hk' : k < outs.length) (hw : outs[k].width = w) : (outputsAs w n outs)[k].expr = outs[k] := by
  simp only [outputsAs, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk', Option.getD_some, Value.ofExpr, dite_eq_left hw]

/-- The outputs of a call whose first output segment is `n` vectors `ids k` of `w` bits, as
`outputsAs` types them: their words are the vectors'. -/
theorem wordsOf_outputsAs (F : StatementBuilder) (vec : InvocationVector → Bits)
    (pubBits : Nat → Bits) {I : Interface} {region inv w n : Nat} (ids : Fin n → Nat)
    {rest : List Segment} (hI : I.outputs = ⟨w, List.ofFn ids⟩ :: rest) :
    wordsOf F vec pubBits (outputsAs w n (I.outputValues region inv)) =
      Vector.ofFn fun k => toWord w (vec ⟨region, inv, ids k⟩) := by
  apply Vector.ext; intro k hk
  have hk' : k < (I.outputValues region inv).length := by
    simp [Interface.outputValues, Segment.flatten, hI]; omega
  have hentry : (I.outputValues region inv)[k] =
      .whole w (.invocation ⟨region, inv, ids ⟨k, hk⟩⟩) := by
    simp only [Interface.outputValues, Segment.flatten, hI, List.flatMap_cons, List.getElem_map]
    rw [List.getElem_append_left (by simpa using hk)]
    simp
  simp only [wordsOf, wordOf, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [outputsAs_expr k hk hk' (by rw [hentry]; rfl), hentry]
  exact toWord_congr fun i hi => eval_whole _ _ _ _ _ hi

end Arithmetization
