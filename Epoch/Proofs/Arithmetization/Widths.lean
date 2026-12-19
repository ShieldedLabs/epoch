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

/-! ## Widths of positions -/

/-- The width of position `x` of `es`, or 0 past them. -/
def widthAt (es : List Expression) (x : Nat) : Nat := (es[x]?.map (·.width)).getD 0

/-- Packed widths, each below 128, unpack to the widths. -/
theorem packedWidth_packWidths : ∀ (ws : List Nat), (∀ w ∈ ws, w < 128) → ∀ j : Nat,
    packedWidth (packWidths ws) j = ws.getD j 0
  | [], _, j => by simp [packWidths, packedWidth]
  | w :: ws, h, 0 => by
    have hw := h w (by simp)
    simp only [packWidths, packedWidth, Nat.mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]
    omega
  | w :: ws, h, j + 1 => by
    have hw := h w (by simp)
    have ih := packedWidth_packWidths ws (fun w hw => h w (by simp [hw])) j
    simp only [packedWidth, packWidths, List.getD_cons_succ] at ih ⊢
    rw [show 7 * (j + 1) = 7 + 7 * j from by omega, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow _ 7, show (packWidths ws * 128 + w) / 2 ^ 7 = packWidths ws from by
        omega]
    exact ih

/-- What a chip that fits says of its widths, with each width as itself. -/
theorem widthsFit_unpacked {chip : Chip} (h : chip.WidthsFit = true) :
    (∀ e ∈ chip.expressions, e.op.widthsFit (fun id => chip.committedWidths.getD id 0)
        (widthAt chip.expressions) e.width = true) ∧
      ∀ c ∈ chip.andConstraints, c.width ≤ widthAt chip.expressions c.a ∧
        c.width ≤ widthAt chip.expressions c.b ∧ c.width ≤ widthAt chip.expressions c.c := by
  simp only [Chip.WidthsFit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcommitted, hexpressions⟩, hconstraints⟩ := h
  have hw : packedWidth (packWidths (chip.expressions.map (·.width))) = widthAt chip.expressions :=
    funext fun x => by
      rw [packedWidth_packWidths _ (fun w hw => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        exact (hexpressions e he).1)]
      simp [widthAt, List.getD_eq_getElem?_getD]
  have hc : packedWidth (packWidths chip.committedWidths) =
      fun id => chip.committedWidths.getD id 0 :=
    funext (packedWidth_packWidths _ hcommitted)
  rw [hw, hc] at hexpressions
  rw [hw] at hconstraints
  exact ⟨fun e he => (hexpressions e he).2, fun c hc => by
    have := hconstraints c hc
    exact ⟨this.1.1, this.1.2, this.2⟩⟩

/-- Each expression of a chip that fits reads only bits below the widths of what it reads. -/
theorem widthsFit_at {chip : Chip} (h : chip.WidthsFit = true) {j : Nat} {e : Expression}
    (he : chip.expressions[j]? = some e) :
    e.op.widthsFit (fun id => chip.committedWidths.getD id 0) (widthAt chip.expressions)
      e.width = true :=
  (widthsFit_unpacked h).1 e (List.mem_of_getElem? he)

/-- Each AND constraint of a chip that fits reads only bits below its sides' widths. -/
theorem constraintsFit_of {chip : Chip} (h : chip.WidthsFit = true) {c : AndConstraint}
    (hc : c ∈ chip.andConstraints) :
    c.width ≤ widthAt chip.expressions c.a ∧ c.width ≤ widthAt chip.expressions c.b ∧
      c.width ≤ widthAt chip.expressions c.c :=
  (widthsFit_unpacked h).2 c hc

/-! ## Congruence -/

/-- A masked parity reads only the bits its mask sets. -/
theorem maskedParity_congr (f g : Nat → Bool) (mask : Nat) :
    ∀ n : Nat, (∀ m, mask.testBit m = true → f m = g m) →
      maskedParity f mask n = maskedParity g mask n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [maskedParity, maskedParity_congr f g mask n h]
    cases hm : mask.testBit n
    · rfl
    · rw [h n hm]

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
    have hfit := widthsFit_at hW he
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
    | place x low width =>
      rw [hop] at hfit hreads
      simp only [Op.widthsFit, Op.readsBelow, decide_eq_true_eq, Nat.zero_add] at hfit hreads
      simp only [Op.eval]
      by_cases hin : low ≤ i ∧ i < low + width
      · simp only [hin, and_self, decide_true, Bool.true_and]
        exact ih x hreads (i - low) (by omega)
      · simp [hin]
    | linear x masks =>
      rw [hop] at hfit hreads
      simp only [Op.widthsFit, Op.readsBelow, decide_eq_true_eq, Nat.zero_add, List.all_eq_true]
        at hfit hreads
      simp only [Op.eval]
      refine maskedParity_congr _ _ _ 64 fun n hn => ih x hreads n ?_
      -- A set bit of a mask below `2 ^ width` is below the width.
      by_cases hmem : i < masks.length
      · have hlt := hfit (masks.getD i 0) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmem]
          exact List.getElem_mem hmem)
        exact Nat.lt_of_not_le fun hle => by
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
            (Nat.pow_le_pow_right (by decide) hle))] at hn
          cases hn
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hn
        simp at hn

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
