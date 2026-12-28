import Epoch.Arithmetization.Compile
import Epoch.Proofs.R1CS
import Epoch.Proofs.Arithmetization.Flatten

/-!
# One chip, lowered

What the gates and ports of a lowered chip say of one invocation's words:

- `form_eval`: a row's form, on the columns, is the row's term in the frame's own environment.
- `lower_gatesHold`: the gates hold exactly when every row of the layout does.
- `layout_rows`: every row of the layout holds exactly when the rows of the chip's log do.
- `lower_io`: a port reads the columns it names.
-/

namespace Arithmetization

open R1CS

/-! ## Forms -/

/-- A form's value: the XOR of its columns' bits and its constant. -/
def RowForm.eval (bit : Nat → Bool) (f : RowForm) : Bool := xorList (f.cols.map bit) ^^ f.const

theorem xorList_cancelAdjacent (bit : Nat → Bool) : ∀ cols : List Nat,
    xorList ((cancelAdjacent cols).map bit) = xorList (cols.map bit)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold cancelAdjacent
    split
    · rename_i h
      subst h
      simp [xorList_cancelAdjacent bit rest]
    · simp [xorList_cancelAdjacent bit (b :: rest)]
termination_by cols => cols.length

theorem xorList_cancelPairs (bit : Nat → Bool) (cols : List Nat) :
    xorList ((cancelPairs cols).map bit) = xorList (cols.map bit) := by
  rw [cancelPairs, xorList_cancelAdjacent]
  exact xorList_perm ((List.mergeSort_perm cols _).map bit)

/-- The environment of one frame whose columns hold `bit`: each committed vector's bits are its
columns', and everything else is zero. -/
def ChipLayout.env (l : ChipLayout) (bit : Nat → Bool) : Env
  | .vec 0 id => fun i =>
    match l.column? id i with
    | some c => bit c
    | none => false
  | _ => fun _ => false

/-- **A row's form is its term**, in the frame's own environment. -/
theorem form_eval (l : ChipLayout) (bit : Nat → Bool) (t : Term) (row : Nat) :
    (l.form t row).eval bit = t.eval (l.env bit) row := by
  simp only [ChipLayout.form, RowForm.eval, xorList_cancelPairs, Linear.eval]
  congr 1
  induction t.terms with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨source, sl, dl, len⟩ := p
    rw [List.filterMap_cons, termsAt_cons, ← ih]
    simp only [Placement.bitAt]
    by_cases h : dl ≤ row ∧ row < dl + len
    · simp only [h, and_self, ↓reduceIte, decide_true, Bool.true_and]
      cases source with
      | vec frame id =>
        cases frame with
        | succ frame => simp [ChipLayout.env]
        | zero =>
          simp only [ChipLayout.env]
          cases l.column? id (sl + (row - dl)) <;> simp
    · simp [h]

/-! ## Operands -/

theorem foldl_xor_refs {n : Nat} (words : Fin n → Word) (cols : List Nat) (a : Bool) :
    (cols.filterMap (columnRef? n)).foldl (fun acc r => acc ^^ (words r.word).getLsbD r.bit.val) a =
      (a ^^ xorList (cols.map (columnBit words))) := by
  induction cols generalizing a with
  | nil => simp
  | cons c cs ih =>
    by_cases h : c / 64 < n
    · simp only [List.filterMap_cons, columnRef?, h, ↓reduceDIte, List.foldl_cons, ih,
        List.map_cons, xorList_cons, columnBit, Bool.xor_assoc]
    · simp only [List.filterMap_cons, columnRef?, h, ↓reduceDIte, ih, List.map_cons, xorList_cons,
        columnBit, Bool.false_xor]

/-- Lane `k` of an operand built from forms is the form's value. -/
theorem lane_operandOfForms {n : Nat} (words : Fin n → Word) (F : Lane → RowForm) (k : Lane) :
    (evalLocalOperand words (operandOfForms n F)).getLsbD k.val =
      (F k).eval (columnBit words) := by
  simp only [evalLocalOperand, operandOfForms, Array.getElem_ofFn, BitVec.getLsbD_xor,
    getLsbD_pack64, RowForm.eval, List.foldl_toArray, foldl_xor_refs, Bool.false_xor]

/-! ## Gates -/

/-- A row holds on the columns `bit`. -/
def RowOK (bit : Nat → Bool) (r : RowForm × RowForm × RowForm) : Prop :=
  (r.1.eval bit && r.2.1.eval bit) = r.2.2.eval bit

theorem rowOK_default (bit : Nat → Bool) : RowOK bit default := rfl

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- The rows of a layout fit its gates. -/
theorem rows_size_le (l : ChipLayout) : l.rows.size ≤ 64 * 2 ^ l.gateLog := by
  have := le_two_pow_ceilLog2 ((l.rows.size + 63) / 64)
  unfold ChipLayout.gateLog
  omega

/-- **The gates of a lowered chip hold exactly when every row of its layout does.** -/
theorem lower_gatesHold (l : ChipLayout) (name : String) (ports : List PortSpec)
    (w : Witness (l.lower name ports).wordLog) :
    (l.lower name ports).GatesHold w ↔ ∀ r ∈ l.rows, RowOK (columnBit w) r := by
  have side : ∀ (pick : RowForm × RowForm × RowForm → RowForm)
      (op : Fin (2 ^ l.gateLog) → LocalOperand (2 ^ l.wordLog))
      (_ : ∀ g, op g = operandOfForms (2 ^ l.wordLog) fun k =>
        pick (l.rows.getD (64 * g.val + k.val) default))
      (g : Fin (2 ^ l.gateLog)) (k : Lane),
      (evalLocalOperand w (op g)).getLsbD k.val =
        (pick (l.rows.getD (64 * g.val + k.val) default)).eval (columnBit w) :=
    fun pick op hop g k => by rw [hop g]; exact lane_operandOfForms w _ k
  have ha := side (·.1) (l.lower name ports).a fun g => by simp [ChipLayout.lower]
  have hb := side (·.2.1) (l.lower name ports).b fun g => by simp [ChipLayout.lower]
  have hc := side (·.2.2) (l.lower name ports).c fun g => by simp [ChipLayout.lower]
  have lane : ∀ (g : Fin (2 ^ l.gateLog)) (k : Lane),
      ((evalLocalOperand w ((l.lower name ports).a g) &&&
          evalLocalOperand w ((l.lower name ports).b g)).getLsbD k.val =
        (evalLocalOperand w ((l.lower name ports).c g)).getLsbD k.val) ↔
      RowOK (columnBit w) (l.rows.getD (64 * g.val + k.val) default) := by
    intro g k
    rw [BitVec.getLsbD_and, ha, hb, hc]
    rfl
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hr
    have hsize := rows_size_le l
    have := (lane ⟨i / 64, by omega⟩ ⟨i % 64, Nat.mod_lt _ (by decide)⟩).mp
      (congrArg (fun x => BitVec.getLsbD x (i % 64)) (h ⟨i / 64, by
        show i / 64 < 2 ^ l.gateLog
        omega⟩))
    simpa [Nat.div_add_mod, hi] using this
  · intro h g
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    refine (lane g ⟨k, hk⟩).mpr ?_
    by_cases hi : 64 * g.val + k < l.rows.size
    · simpa [Array.getD, hi] using h _ (Array.getElem_mem hi)
    · simpa [Array.getD, hi] using rowOK_default (columnBit w)

/-! ## Rows -/

theorem foldl_rows (l : ChipLayout) (bit : Nat → Bool) :
    ∀ (es : List Entry) (rows : Array (RowForm × RowForm × RowForm)),
      (∀ r ∈ es.foldl l.rowStep rows, RowOK bit r) ↔
        (∀ r ∈ rows, RowOK bit r) ∧ Entry.RowsHold (l.env bit) es
  | [], rows => by simp
  | e :: es, rows => by
    rw [List.foldl_cons, foldl_rows l bit es, rowsHold_cons, ← and_assoc]
    refine and_congr_left fun _ => ?_
    cases e with
    | row a b c width =>
      simp only [ChipLayout.rowStep, ChipLayout.addRows, Array.mem_append, Array.mem_replicate, Array.mem_ofFn,
        Entry.RowHolds]
      constructor
      · intro h
        refine ⟨fun r hr => h r (.inl (.inl hr)), fun i hi => ?_⟩
        have := h _ (.inr ⟨⟨i, hi⟩, rfl⟩)
        simpa [RowOK, form_eval] using this
      · rintro ⟨h₁, h₂⟩ r (((hr | ⟨-, rfl⟩) | ⟨i, rfl⟩))
        · exact h₁ r hr
        · exact rowOK_default bit
        · simpa [RowOK, form_eval] using h₂ i.val i.isLt
    | align columns gates =>
      cases gates with
      | false => cases columns <;> simp [Entry.RowHolds, ChipLayout.rowStep]
      | true =>
        simp only [ChipLayout.rowStep, Array.mem_append, Array.mem_replicate, Entry.RowHolds,
          and_true]
        constructor
        · intro h r hr
          exact h r (.inl hr)
        · rintro h r (hr | ⟨-, rfl⟩)
          · exact h r hr
          · exact rowOK_default bit
    | _ => simp [Entry.RowHolds, ChipLayout.rowStep]

/-- **Every row of a chip's layout holds exactly when the rows of its log do**, in the
environment of a frame whose columns are those. -/
theorem layout_rows (chip : ChipBody) (bit : Nat → Bool) :
    (∀ r ∈ chip.layout.rows, RowOK bit r) ↔ Entry.RowsHold (chip.columns.env bit) chip.body := by
  simp only [ChipBody.layout]
  rw [foldl_rows chip.columns bit chip.body #[]]
  simp

/-! ## Ports -/

theorem lower_numIO (l : ChipLayout) (name : String) (ports : List PortSpec) :
    (l.lower name ports).numIO = ports.length := by
  simp [ChipLayout.lower]

/-- **What a port reads.** Lane `k` of a port is the column it names for that lane, on the lanes
it covers, and zero elsewhere. -/
theorem lower_io (l : ChipLayout) (name : String) (ports : List PortSpec)
    (w : Witness (l.lower name ports).wordLog) (p : Fin (l.lower name ports).numIO)
    (hp : p.val < ports.length) {k : Nat} (hk : k < 64) :
    (evalLocalOperand w ((l.lower name ports).io p)).getLsbD k =
      (decide (ports[p.val].lane ≤ k ∧ k < ports[p.val].lane + ports[p.val].length) &&
        columnBit w (ports[p.val].column + (k - ports[p.val].lane))) := by
  have hio : (l.lower name ports).io p = operandOfForms (2 ^ l.wordLog) fun j : Lane =>
      if ports[p.val].lane ≤ j.val ∧ j.val < ports[p.val].lane + ports[p.val].length then
        ⟨[ports[p.val].column + (j.val - ports[p.val].lane)], false⟩
      else default := by
    simp [ChipLayout.lower]
  rw [hio]
  refine (lane_operandOfForms w _ ⟨k, hk⟩).trans ?_
  dsimp only
  split
  · rename_i h; simp [RowForm.eval, h]
  · rename_i h; simp [RowForm.eval, h]; rfl

end Arithmetization
