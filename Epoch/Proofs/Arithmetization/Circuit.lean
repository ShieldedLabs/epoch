import Epoch.Arithmetization.Circuit
import Epoch.Proofs.Arithmetization.Program
import Epoch.Proofs.Arithmetization.Addition
import Epoch.Proofs.Lists

/-!
# What a circuit's copy constraints mean

A copy constraint holds when, on each of its 64 rows, the XOR of its committed placements is its
constant XOR its public placements. This file shows that `normalize` keeps the XOR a list of
placements makes, bit by bit, and so that the copy constraints `finish` writes say what the
builder meant: each call input fed by an expression equals the expression, and each public
output equals its value, with every private input read where it lives.

It then gives circuit programs specifications in the program logic of
`Epoch/Proofs/Arithmetization/Program.lean`, which chip programs share (`CircuitSpec` is its
instance), and each operation its specification. `callTyped_spec` is a call through its chip's
interface: a chip's proof checks the interface once, in the kernel, and every call to it then
gets, segment by segment, that its input vectors are the values passed, and its outputs.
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
  simp only [LinearExpression.eval, ← hsplit]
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
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(region, invocation), hmem, ?_⟩)
  simp only [CircuitBuilder.callConstraints]
  exact List.mem_filterMap.mpr ⟨(named, i), hni, by simp [hsrc]⟩

/-- If the finished circuit's copy constraints hold, each public output equals its value,
below its width. -/
theorem finish_publicOutput (s : CircuitBuilder) (e : Assignment)
    (h : ∀ c ∈ s.finish.copyConstraints, c.Holds e.vec e.pubBits)
    {id : Nat} {x : LinearExpression} (hmem : (id, x) ∈ s.publicOutputs.toList)
    {row : Nat} (h64 : row < 64) (hw : row < x.width) :
    e.pubBits id row = x.eval (s.val e) row := by
  refine equate_holds s e x (.publicValue id) _ (h _ ?_) h64 hw
  simp only [CircuitBuilder.finish]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(id, x), hmem, rfl⟩)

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
output, each private input's home, and the call order, adding only after them. -/
structure CircuitBuilder.Grows (s t : CircuitBuilder) : Prop where
  regions : s.regions.size ≤ t.regions.size
  region : ∀ r < s.regions.size, (t.regions[r]!).chip = (s.regions[r]!).chip ∧
    (s.regions[r]!).invocations ≤ (t.regions[r]!).invocations ∧
    (s.regions[r]!).inputSources.toList <+: (t.regions[r]!).inputSources.toList
  publicOutputs : s.publicOutputs.toList <+: t.publicOutputs.toList
  homes : ∀ id home, s.home? id = some home → t.home? id = some home
  invocationOrder : s.invocationOrder.toList <+: t.invocationOrder.toList

theorem CircuitBuilder.Grows.refl (s : CircuitBuilder) : s.Grows s :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun _ _ h => h, List.prefix_refl _⟩

theorem CircuitBuilder.Grows.trans {s t u : CircuitBuilder} (h₁ : s.Grows t) (h₂ : t.Grows u) :
    s.Grows u := by
  refine ⟨Nat.le_trans h₁.regions h₂.regions, fun r hr => ?_,
    h₁.publicOutputs.trans h₂.publicOutputs,
    fun id home h => h₂.homes id home (h₁.homes id home h),
    h₁.invocationOrder.trans h₂.invocationOrder⟩
  obtain ⟨c₁, i₁, p₁⟩ := h₁.region r hr
  obtain ⟨c₂, i₂, p₂⟩ := h₂.region r (Nat.lt_of_lt_of_le hr h₁.regions)
  exact ⟨c₂.trans c₁, Nat.le_trans i₁ i₂, p₁.trans p₂⟩

/-- Region `region` of `s` exists and has chip `chip`. -/
def CircuitBuilder.HasRegion (region : Nat) (chip : Chip) (s : CircuitBuilder) : Prop :=
  region < s.regions.size ∧ (s.regions[region]!).chip = chip

theorem CircuitBuilder.HasRegion.grow {region : Nat} {chip : Chip} {s t : CircuitBuilder}
    (h : s.HasRegion region chip) (hG : s.Grows t) : t.HasRegion region chip :=
  ⟨Nat.lt_of_lt_of_le h.1 hG.regions, (hG.region region h.1).1.trans h.2⟩

/-- What gadgets need of a circuit and keep: the public values have widths `P`. A gadget's calls
find their regions, so the frame names none. -/
def Frame (P : Array Nat) (s : CircuitBuilder) : Prop := s.publicWidths = P

/-- The frame holds in a state with the same public values. -/
theorem Frame.grow {P : Array Nat} {s t : CircuitBuilder} (h : Frame P s)
    (hp : t.publicWidths = s.publicWidths) : Frame P t :=
  hp.trans h

/-! ## Values as words -/

/-- The `w`-bit word a value holds, in a finished circuit. -/
abbrev wordOf {w : Nat} (F : CircuitBuilder) (e : Assignment) (v : Value w) : BitVec w :=
  toWord w (F.eval e v.expr)

/-- The words of a vector of values. -/
abbrev wordsOf {w n : Nat} (F : CircuitBuilder) (e : Assignment) (v : Vector (Value w) n) :
    Vector (BitVec w) n :=
  Vector.ofFn fun k => wordOf F e v[k]

theorem eval_whole (F : CircuitBuilder) (e : Assignment) (w : Nat) (o : Origin) {row : Nat}
    (h : row < w) : F.eval e (.whole w o) row = F.val e o row := by
  simp [LinearExpression.eval, LinearExpression.whole, bitAt_whole, h]

theorem eval_constant (F : CircuitBuilder) (e : Assignment) (w n row : Nat) :
    F.eval e (Value.constant w n).expr row = (decide (row < w) && n.testBit row) := by
  simp [LinearExpression.eval, Value.constant, Nat.testBit_mod_two_pow]

theorem wordOf_constant (F : CircuitBuilder) (e : Assignment) (w n : Nat) :
    wordOf F e (Value.constant w n) = BitVec.ofNat w n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  simp [wordOf, eval_constant, hi]

/-! ## Specifications -/

/-- The circuit builder's states, as specifications see them, with assignments of bits. -/
def circuitLogic : Logic CircuitBuilder Assignment where
  WF    := CircuitBuilder.WF
  Grows := CircuitBuilder.Grows
  refl  := CircuitBuilder.Grows.refl
  trans := CircuitBuilder.Grows.trans
  Holds := CircuitBuilder.Holds

/-- A specification of circuit program `prog` (see `Logic.Spec`). -/
abbrev CircuitSpec {α : Type} (pre : CircuitBuilder → Prop) (prog : CircuitM α)
    (R : CircuitBuilder → α → CircuitBuilder → Prop)
    (φ : α → CircuitBuilder → Assignment → Prop) : Prop :=
  circuitLogic.Spec pre prog R φ

theorem run_mapM_nil {α β : Type} (f : α → CircuitM β) (s : CircuitBuilder) :
    (([] : List α).mapM f).run s = ([], s) := rfl

theorem run_mapM_cons {α β : Type} (f : α → CircuitM β) (a : α) (l : List α)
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
    (privateInput w).run s =
      (Value.whole w (.privateInput s.privateInputs.size),
       { s with privateInputs := s.privateInputs.push (w, none) }) := rfl

/-- A private input is the whole of the next private input, and keeps the frame. -/
theorem privateInput_spec (P : Array Nat) (w : Nat) :
    CircuitSpec (Frame P) (privateInput w)
      (fun s v t => Frame P t ∧ v = .whole w (.privateInput s.privateInputs.size) ∧
        t.privateInputs.size = s.privateInputs.size + 1)
      (fun _ _ _ => True) := by
  intro s hs hF
  rw [run_privateInput]
  have g : s.Grows { s with privateInputs := s.privateInputs.push (w, none) } :=
    ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩,
      List.prefix_refl _, fun _ _ h => home?_push s _ h, List.prefix_refl _⟩
  exact ⟨hs, g, ⟨hF.grow rfl, rfl, by simp⟩, fun _ _ _ _ => trivial⟩

/-- `n` private inputs are the wholes of the next `n`, and keep the frame. -/
theorem privateInputs_spec (P : Array Nat) (w : Nat) :
    ∀ n, CircuitSpec (Frame P) (privateInputs n w)
      (fun s v t => Frame P t ∧
        (∀ i : Fin n, v[i] = .whole w (.privateInput (s.privateInputs.size + i))) ∧
        t.privateInputs.size = s.privateInputs.size + n)
      (fun _ _ _ => True)
  | 0 => by
    intro s hs hF
    simp only [privateInputs, Vector.ofFnM_zero]
    exact ⟨hs, CircuitBuilder.Grows.refl s, ⟨hF, fun i => i.elim0, rfl⟩,
      fun _ _ _ _ => trivial⟩
  | n + 1 => by
    have hsplit : privateInputs (n + 1) w = (do
        let as ← privateInputs n w
        let a ← privateInput w
        Pure.pure (as.push a)) := by
      simp only [privateInputs]; rw [Vector.ofFnM_succ]
    refine Logic.Spec.intro fun s wf hF => ?_
    rw [hsplit]
    refine Logic.step (privateInputs_spec P w n) wf hF fun as t wf _ ⟨hF, has, ht⟩ => ?_
    refine Logic.step (privateInput_spec P w) wf hF fun a u wf _ ⟨hF, ha, hu⟩ => ?_
    refine Logic.done wf ⟨hF, fun i => ?_, by rw [hu, ht]; omega⟩ fun _ _ _ _ _ _ => trivial
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ha, ht]
    · have := has j
      simp only [Fin.getElem_fin, Fin.val_castSucc] at this ⊢
      rw [Vector.getElem_push_lt j.isLt]; exact this

theorem run_regionOf (T : TypedChip) (s : CircuitBuilder) :
    (regionOf T).run s = match s.regionOf? T with
      | some region => (region, s)
      | none => (s.regions.size, { s with regions := s.regions.push ⟨T.name, T.chip, 0, #[]⟩ }) :=
  rfl

/-- The region of a chip: one with its chip, found or added. -/
theorem regionOf_spec (pre : CircuitBuilder → Prop) (T : TypedChip) :
    CircuitSpec pre (regionOf T)
      (fun s r t => t.HasRegion r T.chip ∧ t.privateInputs = s.privateInputs ∧
        t.publicWidths = s.publicWidths)
      (fun _ _ _ => True) := by
  intro s hs _
  rw [run_regionOf]
  split
  next region hfind =>
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hs, CircuitBuilder.Grows.refl s, ⟨⟨hlt, by simp only; rw [getElem!_pos s.regions region hlt]; exact hp.2⟩,
      rfl, rfl⟩, fun _ _ _ _ => trivial⟩
  next =>
    refine ⟨fun r hr => ?_, ⟨by simp, fun r hr => ?_, List.prefix_refl _,
      fun _ _ h => h, List.prefix_refl _⟩, ⟨⟨by simp, ?_⟩, rfl, rfl⟩,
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

/-- **A composite chip.** Its specification is its body's, for a result about what scopes do
not record. -/
theorem composite_spec {α : Type} {pre : CircuitBuilder → Prop} {name : String}
    {body : CircuitM α} {R : CircuitBuilder → α → CircuitBuilder → Prop}
    {φ : α → CircuitBuilder → Assignment → Prop}
    (hR : ∀ s a t (scopes : Array Scope), R s a t → R s a { t with scopes := scopes })
    (h : CircuitSpec pre body R φ) : CircuitSpec pre (composite name body) R φ := by
  intro s hs hp
  obtain ⟨wf, g, r, sem⟩ := h s hs hp
  exact ⟨wf, ⟨g.regions, g.region, g.publicOutputs, g.homes, g.invocationOrder⟩, hR _ _ _ _ r,
    fun F e hG => sem F e ⟨hG.regions, hG.region, hG.publicOutputs, hG.homes, hG.invocationOrder⟩⟩

/-- The `w`-bit word public value `p` holds, under assignment `e`. -/
abbrev publicWordOf {w : Nat} (e : Assignment) (p : PublicValue w) : BitVec w :=
  toWord w (e.pubBits p.id)

/-- The words of a vector of public values. -/
abbrev publicWordsOf {w n : Nat} (e : Assignment) (ps : Vector (PublicValue w) n) :
    Vector (BitVec w) n :=
  Vector.ofFn fun k => publicWordOf e ps[k]

theorem run_publishOne {w : Nat} (value : Value w) (s : CircuitBuilder) :
    (publishOne value).run s =
      (⟨s.publicWidths.size⟩,
       { s with publicWidths := s.publicWidths.push w
                publicOutputs := s.publicOutputs.push (s.publicWidths.size, value.expr) }) := rfl

/-- One public output is the next public value, after `P`, and its word is its value's. -/
theorem publishOne_spec (P : Array Nat) {w : Nat} (hw : w ≤ 64)
    (value : Value w) :
    CircuitSpec (Frame P) (publishOne value)
      (fun s p t => Frame (P.push w) t ∧ p.id = P.size ∧
        t.privateInputs = s.privateInputs)
      (fun p F e => publicWordOf e p = wordOf F e value) := by
  intro s hs hF
  rw [run_publishOne]
  have g : s.Grows { s with publicWidths := s.publicWidths.push w
                            publicOutputs := s.publicOutputs.push
                              (s.publicWidths.size, value.expr) } :=
    ⟨Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _, List.prefix_refl _⟩, by simp,
      fun _ _ h => h, List.prefix_refl _⟩
  refine ⟨hs, g, ⟨by simp [Frame, show s.publicWidths = P from hF], by simp [show s.publicWidths = P from hF], rfl⟩,
    fun F e hG hH => toWord_congr fun row hrow => ?_⟩
  refine finish_publicOutput F e hH.2 ?_ (by omega) (by rw [value.width_eq]; exact hrow)
  obtain ⟨t, ht⟩ := hG.publicOutputs
  rw [← ht]
  simp

theorem push_append_replicate (P : Array Nat) (n w : Nat) :
    (P ++ Array.replicate n w).push w = P ++ Array.replicate (n + 1) w := by
  apply Array.toList_inj.mp
  simp [List.replicate_succ']

/-- **Public outputs.** Making `n` values of `w` bits public: they are the next `n` public
values, after `P`, and each one's word is its value's. -/
theorem publicOutput_spec (P : Array Nat) {w : Nat} (hw : w ≤ 64) :
    ∀ {n} (values : Vector (Value w) n), CircuitSpec (Frame P) (publicOutput values)
      (fun s ps t => Frame (P ++ Array.replicate n w) t ∧
        (∀ k : Fin n, ps[k].id = P.size + k) ∧ t.privateInputs = s.privateInputs)
      (fun ps F e => publicWordsOf e ps = wordsOf F e values)
  | 0, values => by
    refine Logic.Spec.intro fun s wf hF => ?_
    simp only [publicOutput, Vector.ofFnM_zero]
    exact Logic.done wf ⟨by simpa using hF, fun k => k.elim0, rfl⟩
      fun _ _ _ _ => Vector.ext fun k hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, values => by
    have hsplit : publicOutput values = (do
        let ps ← publicOutput values.pop
        let p ← publishOne values[n]
        Pure.pure (ps.push p)) := by
      simp only [publicOutput]; rw [Vector.ofFnM_succ]; simp
    refine Logic.Spec.intro fun s wf hF => ?_
    rw [hsplit]
    refine Logic.step (publicOutput_spec P hw values.pop) wf hF
      fun ps t wf _ ⟨hF, hps, ht⟩ => ?_
    refine Logic.step (publishOne_spec _ hw values[n]) wf hF
      fun p u wf _ ⟨hF, hp, hu⟩ => ?_
    refine Logic.done wf ⟨push_append_replicate P n w ▸ hF, fun k => ?_, hu.trans ht⟩
      fun _ _ _ _ hfirst hlast => ?_
    · refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [hp]
      · have := hps j
        simp only [Fin.getElem_fin, Fin.val_castSucc] at this ⊢
        rw [Vector.getElem_push_lt j.isLt]; exact this
    · apply Vector.ext; intro k hk
      have hfirst := congrArg (·[k]?) hfirst
      by_cases hkn : k < n
      · simp only [Vector.getElem?_ofFn] at hfirst
        simp [hkn, Vector.getElem_push_lt hkn] at hfirst ⊢
        exact hfirst
      · have : k = n := by omega
        subst this
        simp [hlast]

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
    (s : CircuitBuilder) :
    (bindInput target value).run s = s.bindInput target value := rfl

theorem bindInput_spec (target : InvocationVector) (value : LinearExpression)
    (s : CircuitBuilder) :
    let r := s.bindInput target value
    r.2.regions = s.regions ∧ r.2.publicWidths = s.publicWidths ∧
      r.2.publicOutputs = s.publicOutputs ∧ r.2.invocationOrder = s.invocationOrder ∧
      r.2.privateInputs.size = s.privateInputs.size ∧
      (∀ id home, s.home? id = some home → r.2.home? id = some home) ∧
      (r.1 = .expression value ∨ ∃ id, r.1 = .privateInput id ∧
        value = .whole value.width (.privateInput id) ∧ r.2.home? id = some target) := by
  simp only [CircuitBuilder.bindInput]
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
          · simp only [CircuitBuilder.home?] at h' ⊢
            by_cases hid : id' = id
            · subst hid; simp [hp] at h'
            · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne
                (Ne.symm hid)]
              exact h'
          · simp [CircuitBuilder.home?, Array.getElem?_setIfInBounds_self_of_lt hlt]
        · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, .inl rfl⟩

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

/-- What binding a call's inputs does. -/
theorem run_bindInputs (target : Nat → InvocationVector) :
    ∀ (pairs : List (NamedVector × LinearExpression)) (s : CircuitBuilder),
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

theorem run_callRegion (region : Nat) (inputs : List LinearExpression) (s : CircuitBuilder) :
    (callRegion region inputs).run s =
      let r := s.regions[region]!
      let q := (bindInputs region r.invocations r.chip inputs).run s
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

/-- **A call of a region.** Run from a state whose region `region` has chip `chip`, with one input of the
chip's width per chip input: the result is the outputs of a new invocation of the region, whose
chip constraints hold and whose inputs equal the values passed, in every circuit it grows
into. -/
theorem call_spec (pre : CircuitBuilder → Prop) (region : Nat) (chip : Chip)
    (inputs : List LinearExpression) (hpre : ∀ s, pre s → s.HasRegion region chip)
    (hlen : inputs.length = chip.inputs.length)
    (hw : ∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length),
      inputs[k].width = chip.committedWidth chip.inputs[k].id) :
    CircuitSpec pre (callRegion region inputs)
      (fun s outs t => t.publicWidths = s.publicWidths ∧
        t.privateInputs.size = s.privateInputs.size ∧ t.regions.size = s.regions.size ∧
        outs = chip.outputs.map (fun o => LinearExpression.whole (chip.committedWidth o.id)
          (.invocation ⟨region, (s.regions[region]!).invocations, o.id⟩)))
      (fun outs F e => ∃ inv,
        outs = chip.outputs.map (fun o =>
          LinearExpression.whole (chip.committedWidth o.id) (.invocation ⟨region, inv, o.id⟩)) ∧
        chip.Holds (fun id => e.vec ⟨region, inv, id⟩) ∧
        ∀ k (h₁ : k < chip.inputs.length) (h₂ : k < inputs.length), ∀ row < 64,
          row < chip.committedWidth chip.inputs[k].id →
          e.vec ⟨region, inv, chip.inputs[k].id⟩ row = F.eval e inputs[k] row) := by
  intro s hs hp
  obtain ⟨hr, hchip⟩ := hpre s hp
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
    rintro F e hG hH
    change F.Holds e at hH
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
      -- The source, in the circuit the call grows into.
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
        refine finish_call F e hH.2 hmem (named := R0.chip.inputs[k]) (i := k)
          ?_ ?_ h64 (by rw [hc]; exact hrow)
        · rw [hc, List.mem_zipIdx_iff_getElem?]; simp [h₁]
        · rw [hc]; exact hidx
      · -- A private input living here: its value is this input's.
        rw [hwhole]
        simp only [CircuitBuilder.eval, LinearExpression.eval, LinearExpression.whole,
          termsAt_cons, termsAt_nil, bitAt_whole, Nat.zero_testBit, Bool.xor_false]
        have hrw : row < inputs[k].width := by rw [hw k h₁ h₂]; exact hrow
        simp only [hrw, decide_true, Bool.true_and, CircuitBuilder.val, hhome]

/-! ## Calls through a chip's interface -/

/-- Vector `id` of invocation `inv` of region `region` equals `x` below width `w`, in `F`. -/
def InputIs (F : CircuitBuilder) (e : Assignment) (region inv w id : Nat)
    (x : LinearExpression) : Prop :=
  ∀ row < w, row < 64 → e.vec ⟨region, inv, id⟩ row = F.eval e x row

/-- The input vectors of invocation `inv` of region `region` equal the values passed for
`segments`, segment by segment. -/
def InputsAre (F : CircuitBuilder) (e : Assignment) (region inv : Nat) :
    (segments : List Segment) → Values segments → Prop
  | [], () => True
  | g :: _, (xs, rest) =>
    (∀ k : Fin g.count, InputIs F e region inv g.width g.ids[k] xs[k].expr) ∧
      InputsAre F e region inv _ rest

/-- Values for segments have the segments' widths, flattened. -/
theorem widths_exprs : ∀ {segments : List Segment} (inputs : Values segments),
    inputs.exprs.map (·.width) = (Segment.flatten segments).map Prod.snd
  | [], () => rfl
  | g :: _, (xs, rest) => by
    have ih := widths_exprs rest
    simp only [Values.exprs, Segment.flatten, List.flatMap_cons, List.map_append,
      List.map_map] at ih ⊢
    rw [ih]
    congr 1
    apply List.ext_getElem (by simp)
    intro k _ _
    simp [Value.width_eq]

/-- Values related element by element to segments' vectors, flattened, are related segment by
segment. -/
theorem inputsAre_of_flatten (F : CircuitBuilder) (e : Assignment) (region inv : Nat) :
    ∀ {segments : List Segment} (inputs : Values segments),
      Forall₂ (fun (p : Nat × Nat) x => InputIs F e region inv p.2 p.1 x)
        (Segment.flatten segments) inputs.exprs → InputsAre F e region inv segments inputs
  | [], (), _ => trivial
  | g :: _, (xs, rest), h => by
    simp only [Segment.flatten, List.flatMap_cons, Values.exprs] at h
    obtain ⟨h₁, h₂⟩ := h.split (by simp)
    refine ⟨fun k => ?_, inputsAre_of_flatten F e region inv rest h₂⟩
    have := h₁.getElem k (by simp) (by simp)
    simpa using this

/-- Segments with no vectors have the same values in every invocation. -/
theorem values_of_of_flatten_nil : ∀ {segments : List Segment},
    Segment.flatten segments = [] → ∀ region inv inv',
      Values.of segments region inv = Values.of segments region inv'
  | [], _, _, _, _ => rfl
  | g :: _, h, region, inv, inv' => by
    simp only [Segment.flatten, List.flatMap_cons, List.append_eq_nil_iff] at h
    have hg : g.count = 0 := by simpa using congrArg List.length h.1
    simp only [Values.of]
    congr 1
    · apply Vector.ext; intro k hk; omega
    · exact values_of_of_flatten_nil h.2 region inv inv'

/-- The output values of an invocation do not depend on it if there are none, and otherwise
name it. -/
theorem values_of_eq {segments : List Segment} {region inv inv' : Nat}
    (h : (Segment.flatten segments).map (fun p => LinearExpression.whole p.2
        (.invocation ⟨region, inv, p.1⟩)) =
      (Segment.flatten segments).map (fun p => LinearExpression.whole p.2
        (.invocation ⟨region, inv', p.1⟩))) :
    Values.of segments region inv = Values.of segments region inv' := by
  cases hflat : Segment.flatten segments with
  | nil => exact values_of_of_flatten_nil hflat region inv inv'
  | cons p ps =>
    rw [hflat] at h
    have hinv : inv = inv' := by
      simp [LinearExpression.whole, Placement.whole] at h
      exact h.1
    rw [hinv]

theorem run_get (s : CircuitBuilder) : (get : CircuitM CircuitBuilder).run s = (s, s) := rfl

/-- A call of a region, through its chip's interface. -/
theorem callRegionTyped_spec (pre : CircuitBuilder → Prop) (region : Nat) (chip : Chip)
    (I : Interface) (hI : I.Of chip) (inputs : Values I.inputs)
    (hpre : ∀ s, pre s → s.HasRegion region chip) :
    CircuitSpec pre (callRegionTyped region I inputs)
      (fun s _ t => t.publicWidths = s.publicWidths ∧
        t.privateInputs.size = s.privateInputs.size ∧ t.regions.size = s.regions.size)
      (fun outs F e => ∃ inv, outs = Values.of I.outputs region inv ∧
        chip.Holds (fun id => e.vec ⟨region, inv, id⟩) ∧
        InputsAre F e region inv I.inputs inputs) := by
  -- The widths passed are the chip's.
  have hwidths :
      inputs.exprs.map (·.width) = chip.inputs.map fun n => chip.committedWidth n.id := by
    rw [widths_exprs, ← hI.1, List.map_map]; rfl
  have hlen : inputs.exprs.length = chip.inputs.length := by
    have := congrArg List.length hwidths
    simp only [List.length_map] at this
    exact this
  have hflat : chip.inputs.length = (Segment.flatten I.inputs).length := by
    simpa using congrArg List.length hI.1
  have hcall := call_spec pre region chip inputs.exprs hpre hlen fun k h₁ h₂ => by
    have := congrArg (·[k]?) hwidths
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem h₁,
      Option.map_some, Option.some.injEq] at this
    exact this
  refine Logic.Spec.intro fun s wf hp => ?_
  have hget : s.regions.getD region default = s.regions[region]! := by
    rw [getElem!_pos s.regions region (hpre s hp).1]; simp [Array.getD, (hpre s hp).1]
  show circuitLogic.Post s _ [] _ ((callRegion region inputs.exprs >>= fun _ =>
      pure (Values.of I.outputs region (s.regions.getD region default).invocations)).run s)
  rw [hget]
  refine Logic.step hcall wf hp fun outs t wf _ ⟨hP, hS, hR, houts⟩ => ?_
  refine Logic.done wf ⟨hP, hS, hR⟩ fun F e _ _ ⟨inv, houts', hholds, hinputs⟩ => ?_
  refine ⟨inv, values_of_eq ?_, hholds, inputsAre_of_flatten F e region inv inputs
    (forall₂_of_getElem (by omega) fun k h₁ h₂ => ?_)⟩
  · have := houts.symm.trans houts'
    simp only [← hI.2, List.map_map]
    exact this
  · have hk : k < chip.inputs.length := by omega
    have hentry : (Segment.flatten I.inputs)[k] =
        (chip.inputs[k].id, chip.committedWidth chip.inputs[k].id) := by
      simp only [← hI.1, List.getElem_map]
    rw [hentry]
    exact fun row hrow h64 => hinputs k hk h₂ row h64 hrow

/-- **A call of a chip.** Its outputs are the output vectors of an invocation of a region of
the chip, whose constraints hold on its vectors and whose input vectors equal the values
passed. -/
theorem callTyped_spec (pre : CircuitBuilder → Prop) (T : TypedChip)
    (inputs : Values T.interface.inputs) :
    CircuitSpec pre (callTyped T inputs)
      (fun s _ t => t.publicWidths = s.publicWidths ∧
        t.privateInputs.size = s.privateInputs.size)
      (fun outs F e => ∃ region inv, outs = Values.of T.interface.outputs region inv ∧
        T.chip.Holds (fun id => e.vec ⟨region, inv, id⟩) ∧
        InputsAre F e region inv T.interface.inputs inputs) := by
  refine Logic.Spec.intro fun s wf hp => ?_
  unfold callTyped
  refine Logic.step (regionOf_spec pre T) wf hp fun region t wf _ ⟨hreg, hpi, hpw⟩ => ?_
  refine Logic.last (callRegionTyped_spec (fun u => u = t) region T.chip T.interface T.checks.1
    inputs fun _ h => h ▸ hreg) wf rfl fun _ u wf _ ⟨hP, hS, _⟩ =>
      ⟨⟨hP.trans hpw, by rw [hS, hpi]⟩, fun _ _ _ _ _ ⟨inv, h⟩ => ⟨region, inv, h⟩⟩

/-- Input vectors `ids k` equal to values `xs`: their words are the vectors'. -/
theorem wordsOf_of_inputs {F : CircuitBuilder} {e : Assignment} {region inv w n : Nat}
    {ids : Fin n → Nat} {xs : Vector (Value w) n} (hw : w ≤ 64)
    (h : ∀ k : Fin n, InputIs F e region inv w (Vector.ofFn ids)[k] xs[k].expr) :
    wordsOf F e xs = Vector.ofFn fun k => toWord w (e.vec ⟨region, inv, ids k⟩) := by
  apply Vector.ext; intro k hk
  have := h ⟨k, hk⟩
  simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this
  simp only [wordsOf, wordOf, Vector.getElem_ofFn]
  exact toWord_congr fun i hi => (this i hi (by omega)).symm

/-- An input vector `id` equal to `w`-bit value `x`: its word is the vector's. -/
theorem wordOf_of_input {F : CircuitBuilder} {e : Assignment} {region inv w id : Nat}
    {x : Value w} (hw : w ≤ 64)
    (h : ∀ k : Fin 1, InputIs F e region inv w #v[id][k] #v[x][k].expr) :
    wordOf F e x = toWord w (e.vec ⟨region, inv, id⟩) :=
  toWord_congr fun i hi => (h 0 i hi (by omega)).symm

/-- An input vector `id` equal to bit `x`: its bit is the vector's. -/
theorem bit_of_input {F : CircuitBuilder} {e : Assignment} {region inv id : Nat} {x : Value 1}
    (h : ∀ k : Fin 1, InputIs F e region inv 1 #v[id][k] #v[x][k].expr) :
    F.eval e x.expr 0 = e.vec ⟨region, inv, id⟩ 0 :=
  (h 0 0 (by decide) (by decide)).symm

/-- The words of output vectors `ids k` of an invocation, as values: the vectors'. -/
theorem wordsOf_outputs (F : CircuitBuilder) (e : Assignment) (region inv w n : Nat)
    (ids : Fin n → Nat) :
    wordsOf F e (Vector.ofFn fun k : Fin n =>
        Value.whole w (.invocation ⟨region, inv, (Vector.ofFn ids)[k]⟩)) =
      Vector.ofFn fun k => toWord w (e.vec ⟨region, inv, ids k⟩) := by
  apply Vector.ext; intro k hk
  simp only [wordsOf, wordOf, Vector.getElem_ofFn, Fin.getElem_fin]
  refine toWord_congr fun i hi => ?_
  rw [Value.whole_expr, eval_whole _ _ _ _ hi]
  rfl

end Arithmetization
