import Epoch.Proofs.Arithmetization.Completeness

/-!
# A chip reads only bits below widths

A well-formed chip's expressions and constraints read only bits below the widths of what they
read (`Chip.WidthsFit`), so its constraints mean the same on two assignments that agree below
each committed vector's width (`Chip.holds_congr`). Lowering keeps a vector's bits below its width
in its columns and puts other vectors' bits above it, so this is what lets an assignment and the
witness that encodes it satisfy a chip alike.
-/

namespace Arithmetization

/-! ## The map of widths -/

theorem NatMap.get?_eq (m : NatMap) (k : Nat) :
    m.get? k = if k = 0 then m.value
      else if k % 2 = 1 then m.one.get? (k / 2) else m.two.get? (k / 2 - 1) := by
  cases m <;> simp [NatMap.get?, NatMap.value, NatMap.one, NatMap.two]

theorem NatMap.get?_insertFuel (x : Nat) : ∀ (fuel : Nat) (m : NatMap) (k k' : Nat), k < fuel →
    (NatMap.insertFuel x fuel m k).get? k' = if k' = k then some x else m.get? k'
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, k', h => by
    rw [NatMap.get?_eq m k']
    by_cases hk : k = 0
    · subst hk
      simp only [NatMap.insertFuel, ↓reduceIte, NatMap.get?]
      by_cases hk' : k' = 0 <;> simp [hk']
    · by_cases hodd : k % 2 = 1
      · simp only [NatMap.insertFuel, hk, hodd, ↓reduceIte, NatMap.get?]
        have ih := NatMap.get?_insertFuel x fuel m.one (k / 2) (k' / 2) (by omega)
        by_cases hk' : k' = 0
        · simp [hk', show ¬ (0 = k) from fun h => hk h.symm]
        · by_cases hodd' : k' % 2 = 1
          · simp only [hk', hodd', ↓reduceIte, ih]
            by_cases he : k' = k
            · simp [he]
            · simp [he, show ¬ (k' / 2 = k / 2) from by omega]
          · simp [hk', hodd', show ¬ (k' = k) from by omega]
      · simp only [NatMap.insertFuel, hk, hodd, ↓reduceIte, NatMap.get?]
        have ih := NatMap.get?_insertFuel x fuel m.two (k / 2 - 1) (k' / 2 - 1) (by omega)
        by_cases hk' : k' = 0
        · simp [hk', show ¬ (0 = k) from fun h => hk h.symm]
        · by_cases hodd' : k' % 2 = 1
          · simp [hk', hodd', show ¬ (k' = k) from by omega]
          · simp only [hk', hodd', ↓reduceIte, ih]
            by_cases he : k' = k
            · simp [he]
            · simp [he, show ¬ (k' / 2 - 1 = k / 2 - 1) from by omega]

theorem NatMap.get?_insert (m : NatMap) (k x k' : Nat) :
    (m.insert k x).get? k' = if k' = k then some x else m.get? k' :=
  NatMap.get?_insertFuel x (k + 1) m k k' (by omega)

/-! ## Widths of positions -/

/-- The width of position `x` of `es`, or 0 past them. -/
def widthAt (es : List Expression) (x : Nat) : Nat := (es[x]?.map (·.width)).getD 0

theorem Op.widthsFit_congr {op : Op} {j : Nat} (h : op.readsBelow j = true)
    (committedWidths : List Nat) {f g : Nat → Nat} (hfg : ∀ x < j, f x = g x) (w : Nat) :
    op.widthsFit committedWidths f w = op.widthsFit committedWidths g w := by
  cases op with
  | committed _ | constant _ => rfl
  | xor a b =>
    simp only [Op.readsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Op.widthsFit, hfg a h.1, hfg b h.2]
  | rotateRight x _ | shiftLeft x _ | broadcast x | slice x _ =>
    simp only [Op.readsBelow, decide_eq_true_eq] at h
    simp only [Op.widthsFit, hfg x h]

/-- The pass from position `pre.length` over `rest`: if its map holds the widths of the positions
before, it ends with the widths of all, and each expression's operation fits the widths of the
positions before it. -/
theorem widthsFitFrom_spec (committedWidths : List Nat) (es : List Expression) :
    ∀ (pre rest : List Expression) (m W : NatMap), es = pre ++ rest →
      (∀ x, m.get? x = if x < pre.length then es[x]?.map (·.width) else none) →
      widthsFitFrom committedWidths m pre.length rest = some W →
      (∀ x, W.get? x = es[x]?.map (·.width)) ∧
        ∀ (k : Nat) (e : Expression), rest[k]? = some e →
          e.op.widthsFit committedWidths
            (fun x => if x < pre.length + k then widthAt es x else 0) e.width = true
  | pre, [], m, W, hes, hm, hW => by
    simp only [widthsFitFrom, Option.some.injEq] at hW
    subst hW
    refine ⟨fun x => ?_, fun k e h => by simp at h⟩
    rw [hm x]
    subst hes
    by_cases hx : x < pre.length
    · simp [hx]
    · simp [hx]
  | pre, e :: rest, m, W, hes, hm, hW => by
    simp only [widthsFitFrom] at hW
    split at hW
    · next hfit =>
      have hes' : es = (pre ++ [e]) ++ rest := by simp [hes]
      have he : es[pre.length]? = some e := by simp [hes]
      have hm' : ∀ x, (m.insert pre.length e.width).get? x =
          if x < (pre ++ [e]).length then es[x]?.map (·.width) else none := by
        intro x
        rw [NatMap.get?_insert, hm x]
        simp only [List.length_append, List.length_singleton]
        by_cases hx : x = pre.length
        · simp [hx, he]
        · by_cases hlt : x < pre.length
          · simp [hx, hlt, show x < pre.length + 1 from by omega]
          · simp [hx, hlt, show ¬ (x < pre.length + 1) from by omega]
      have ih := widthsFitFrom_spec committedWidths es (pre ++ [e]) rest
        (m.insert pre.length e.width) W hes' hm' (by simpa using hW)
      refine ⟨ih.1, fun k e' h => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        rw [← hfit]
        congr 1
        funext x
        simp only [Nat.add_zero, NatMap.width, hm x, widthAt]
        split <;> simp
      | succ k =>
        have := ih.2 k e' (by simpa using h)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    · cases hW

/-- Each expression of a chip that fits reads only bits below the widths of what it reads. -/
theorem widthsFit_at {chip : Chip} (hR : readsEarlierFrom 0 chip.expressions = true)
    (h : chip.WidthsFit = true) {j : Nat} {e : Expression} (he : chip.expressions[j]? = some e) :
    e.op.widthsFit chip.committedWidths (widthAt chip.expressions) e.width = true := by
  unfold Chip.WidthsFit at h
  split at h
  · next W hW =>
    have hs := widthsFitFrom_spec chip.committedWidths chip.expressions [] chip.expressions
      .empty W rfl (fun x => by simp [NatMap.get?]) hW
    have := hs.2 j e he
    rw [Op.widthsFit_congr (readsEarlierFrom_getElem? hR he) _ (g := widthAt chip.expressions)
      (fun x hx => by split <;> first | rfl | (simp at *; omega))] at this
    simpa using this
  · cases h

/-- Each AND constraint of a chip that fits reads only bits below its sides' widths. -/
theorem constraintsFit_of {chip : Chip} (h : chip.WidthsFit = true) {c : AndConstraint}
    (hc : c ∈ chip.andConstraints) :
    c.width ≤ widthAt chip.expressions c.a ∧ c.width ≤ widthAt chip.expressions c.b ∧
      c.width ≤ widthAt chip.expressions c.c := by
  unfold Chip.WidthsFit at h
  split at h
  · next W hW =>
    have hs := widthsFitFrom_spec chip.committedWidths chip.expressions [] chip.expressions
      .empty W rfl (fun x => by simp [NatMap.get?]) hW
    have hwidth : ∀ x, W.width x = widthAt chip.expressions x := fun x => by
      simp [NatMap.width, hs.1 x, widthAt]
    have := List.all_eq_true.mp h c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, hwidth] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · cases h

/-! ## Congruence -/

/-- The value at a position of `es` is its expression's operation on the values. -/
theorem value_at {es : List Expression} (hR : readsEarlierFrom 0 es = true) (v : Nat → Bits)
    {j : Nat} {e : Expression} (h : es[j]? = some e) :
    value v es j = e.op.eval v (value v es) e.width := by
  have hat : ({ expressions := es.reverse } : BuildState).At j e := by
    simpa [BuildState.At] using h
  have hR' : ({ expressions := es.reverse } : BuildState).ReadsEarlier := fun j e h =>
    by simpa using readsEarlierFrom_getElem? hR (by simpa [BuildState.At] using h)
  unfold value
  simpa [BuildState.val] using val_at (v := v) hR' hat

/-- A well-formed chip's values below each position's width depend only on its committed
vectors' bits below their widths. -/
theorem value_congr {chip : Chip} (hwf : chip.WellFormed = true) {v v' : Nat → Bits}
    (hv : ∀ id, ∀ i < chip.committedWidths.getD id 0, v id i = v' id i) :
    ∀ j, ∀ i < widthAt chip.expressions j,
      value v chip.expressions j i = value v' chip.expressions j i := by
  have hR := Chip.WellFormed.readsEarlier hwf
  have hW := Chip.WellFormed.widthsFit hwf
  intro j
  refine Nat.strongRecOn j ?_
  intro j ih i hi
  cases he : chip.expressions[j]? with
  | none => simp [widthAt, he] at hi
  | some e =>
    have hiw : i < e.width := by simpa [widthAt, he] using hi
    have hfit := widthsFit_at hR hW he
    have hreads := readsEarlierFrom_getElem? hR he
    rw [value_at hR v he, value_at hR v' he]
    cases hop : e.op with
    | committed id =>
      rw [hop] at hfit
      simp only [Op.widthsFit, decide_eq_true_eq] at hfit
      exact hv id i (by omega)
    | constant _ => rfl
    | xor a b =>
      rw [hop] at hfit hreads
      simp only [Op.widthsFit, Op.readsBelow, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add]
        at hfit hreads
      simp only [Op.eval, ih a hreads.1 i (by omega), ih b hreads.2 i (by omega)]
    | rotateRight x n =>
      rw [hop] at hfit hreads
      simp only [Op.widthsFit, Op.readsBelow, decide_eq_true_eq, Nat.zero_add] at hfit hreads
      simp only [Op.eval]
      exact ih x hreads _ (by have := Nat.mod_lt (i + n) (show 0 < e.width by omega); omega)
    | shiftLeft x n =>
      rw [hop] at hfit hreads
      simp only [Op.widthsFit, Op.readsBelow, decide_eq_true_eq, Nat.zero_add] at hfit hreads
      simp only [Op.eval]
      split
      · exact ih x hreads _ (by omega)
      · rfl
    | broadcast x =>
      rw [hop] at hfit hreads
      simp only [Op.widthsFit, Op.readsBelow, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        Nat.zero_add] at hfit hreads
      simp only [Op.eval]
      exact ih x hreads 0 (by omega)
    | slice x low =>
      rw [hop] at hfit hreads
      simp only [Op.widthsFit, Op.readsBelow, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        Nat.zero_add] at hfit hreads
      simp only [Op.eval]
      exact ih x hreads (i + low) (by omega)

/-- **A well-formed chip's constraints read only bits below widths**: they hold on two
assignments that agree below each committed vector's width alike. -/
theorem Chip.holds_congr {chip : Chip} (hwf : chip.WellFormed = true) {v v' : Nat → Bits}
    (hv : ∀ id, ∀ i < chip.committedWidths.getD id 0, v id i = v' id i) :
    chip.Holds v ↔ chip.Holds v' := by
  have hc := value_congr hwf hv
  have hW := Chip.WellFormed.widthsFit hwf
  unfold Chip.Holds
  refine forall_congr' fun c => imp_congr_right fun hmem => forall_congr' fun i =>
    imp_congr_right fun hi => ?_
  obtain ⟨ha, hb, hcc⟩ := constraintsFit_of hW hmem
  rw [hc c.a i (by omega), hc c.b i (by omega), hc c.c i (by omega)]

end Arithmetization
