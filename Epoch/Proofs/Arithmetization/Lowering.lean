import Epoch.Arithmetization.Lowering
import Epoch.Proofs.R1CS

/-!
# Soundness of lowering

If the gates of `chip.lower` hold on an invocation's words, the AND constraints of `chip` hold on
the committed vectors those words hold (`Chip.decode`).
-/

namespace Arithmetization

open R1CS

/-! ## Evaluating forms -/

/-- The XOR of the bits at `cols`. -/
def xorColumns (bit : Nat → Bool) (cols : List Nat) : Bool :=
  cols.foldl (fun acc c => acc ^^ bit c) false

/-- A form's value: the XOR of its columns' bits and its constant. -/
def Form.eval (bit : Nat → Bool) (f : Form) : Bool := xorColumns bit f.cols ^^ f.const

theorem foldl_xor (bit : Nat → Bool) (cols : List Nat) (a : Bool) :
    cols.foldl (fun acc c => acc ^^ bit c) a = (a ^^ xorColumns bit cols) := by
  induction cols generalizing a with
  | nil => simp [xorColumns]
  | cons c cs ih =>
    simp only [List.foldl_cons, xorColumns]
    rw [ih, ih (false ^^ bit c)]
    cases a <;> cases bit c <;> simp

@[simp] theorem xorColumns_nil (bit : Nat → Bool) : xorColumns bit [] = false := rfl

@[simp] theorem xorColumns_cons (bit : Nat → Bool) (c : Nat) (cs : List Nat) :
    xorColumns bit (c :: cs) = (bit c ^^ xorColumns bit cs) := by
  simp only [xorColumns, List.foldl_cons]
  rw [foldl_xor]
  cases bit c <;> simp [xorColumns]

theorem xorColumns_addColumns (bit : Nat → Bool) (xs ys : List Nat) :
    xorColumns bit (addColumns xs ys) = (xorColumns bit xs ^^ xorColumns bit ys) := by
  induction xs, ys using addColumns.induct with
  | case1 ys => simp [addColumns]
  | case2 xs h => cases xs <;> simp_all [addColumns]
  | case3 xs y ys ih =>
    simp only [addColumns, ite_true, ih, xorColumns_cons]
    cases bit y <;> cases xorColumns bit xs <;> cases xorColumns bit ys <;> simp
  | case4 x xs y ys h₁ h₂ ih =>
    simp only [addColumns, h₁, h₂, ite_false, ite_true, xorColumns_cons, ih]
    cases bit x <;> cases bit y <;> cases xorColumns bit xs <;> cases xorColumns bit ys <;> simp
  | case5 x xs y ys h₁ h₂ ih =>
    simp only [addColumns, h₁, h₂, ite_false, xorColumns_cons, ih]
    cases bit x <;> cases bit y <;> cases xorColumns bit xs <;> cases xorColumns bit ys <;> simp

theorem Form.eval_add (bit : Nat → Bool) (f g : Form) :
    (f.add g).eval bit = (f.eval bit ^^ g.eval bit) := by
  simp only [Form.eval, Form.add, xorColumns_addColumns]
  cases xorColumns bit f.cols <;> cases xorColumns bit g.cols <;> cases f.const <;>
    cases g.const <;> rfl

/-- **Forms compute values.** Each bit's form, evaluated on the invocation's columns, is the bit's
value on the committed vectors those columns hold. -/
theorem eval_formRev (col : Nat → Nat) (bit : Nat → Bool) (es : List Expression) (j i : Nat) :
    (formRev col es j i).eval bit = valueRev (fun id i => bit (col id + i)) es j i := by
  induction es generalizing j i with
  | nil => rfl
  | cons e rest ih =>
    simp only [formRev, valueRev]
    split
    · cases e.op with
      | committed id => simp [Op.form, Op.eval, Form.eval]
      | constant c => simp [Op.form, Op.eval, Form.eval]
      | xor a b => simp only [Op.form, Op.eval, Form.eval_add, ih]
      | rotateRight x n => simp only [Op.form, Op.eval, ih]
      | shiftLeft x n =>
        simp only [Op.form, Op.eval]
        split
        · exact ih _ _
        · rfl
      | broadcast x => simp only [Op.form, Op.eval, ih]
      | slice x low => simp only [Op.form, Op.eval, ih]
    · exact ih _ _

/-! ## The form table -/

theorem size_formTableRev (col : Nat → Nat) (es : List Expression) :
    (formTableRev col es).size = es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [formTableRev, ih]

/-- Every entry of the form table is the form `formRev` gives. -/
theorem formTableRev_entry (col : Nat → Nat) (es : List Expression) :
    ∀ j i f, ((formTableRev col es)[j]?.bind fun fs => fs[i]?) = some f →
      f = formRev col es j i := by
  induction es with
  | nil => intro j i f h; simp [formTableRev] at h
  | cons e rest ih =>
    intro j i f h
    have hlookup : lookupForm col rest (formTableRev col rest) = formRev col rest := by
      funext j' i'
      unfold lookupForm
      split
      · rename_i f' hf'; exact ih j' i' f' hf'
      · rfl
    simp only [formTableRev, Array.getElem?_push, size_formTableRev] at h
    simp only [formRev]
    split at h
    · rename_i hj
      simp only [Option.bind_some, Array.getElem?_ofFn] at h
      split at h
      · cases h; simp only [hj, ↓reduceIte, hlookup]
      · cases h
    · rename_i hj
      simp only [hj, ↓reduceIte]
      exact ih j i f h

theorem lookupForm_formTableRev (col : Nat → Nat) (es : List Expression) :
    lookupForm col es (formTableRev col es) = formRev col es := by
  funext j i
  unfold lookupForm
  split
  · rename_i f hf; exact formTableRev_entry col es j i f hf
  · rfl

/-! ## Rows -/

/-- Constraints whose rows fit from `cursor` start at or after it, end by the bound, and come in
order without overlapping. -/
theorem rowsFitFrom_spec (bound : Nat) (cs : List PlacedConstraint) : ∀ cursor : Nat,
    rowsFitFrom bound cursor cs = true → ∀ k (hk : k < cs.length),
      cursor ≤ cs[k].row ∧ cs[k].row + cs[k].width ≤ bound ∧
      ∀ l (hl : l < cs.length), k < l → cs[k].row + cs[k].width ≤ cs[l].row := by
  induction cs with
  | nil => intro _ _ k hk; simp at hk
  | cons c cs ih =>
    intro cursor h k hk
    simp only [rowsFitFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have rest := ih _ h₃
    cases k with
    | zero =>
      refine ⟨h₁, h₂, fun l hl hkl => ?_⟩
      cases l with
      | zero => omega
      | succ l => exact (rest l (by simpa using hl)).1
    | succ k =>
      obtain ⟨r₁, r₂, r₃⟩ := rest k (by simpa using hk)
      refine ⟨by simp only [List.getElem_cons_succ]; omega, r₂, fun l hl hkl => ?_⟩
      cases l with
      | zero => omega
      | succ l => exact r₃ l (by simpa using hl) (by omega)

theorem length_placeConstraints : ∀ (cursor : Nat) (cs : List AndConstraint),
    (placeConstraints cursor cs).length = cs.length
  | _, [] => rfl
  | _, _ :: cs => by simp [placeConstraints, length_placeConstraints _ cs]

/-- Placing a constraint keeps it. -/
theorem placeConstraints_getElem : ∀ (cursor : Nat) (cs : List AndConstraint) (k : Nat)
    (hk : k < (placeConstraints cursor cs).length),
    ((placeConstraints cursor cs)[k]).toAndConstraint =
      cs[k]'(by rwa [length_placeConstraints] at hk)
  | _, [], _, hk => by simp [placeConstraints] at hk
  | _, _ :: _, 0, _ => rfl
  | _, _ :: cs, k + 1, hk => by
    simp only [placeConstraints, List.getElem_cons_succ]
    exact placeConstraints_getElem _ cs k _

/-- Row `row + i` of a placed constraint holds that constraint's bit `i`. -/
theorem rowForm_at (chip : Chip) (hfit : chip.RowsFit = true)
    (table : Array (Array Form)) (side : AndConstraint → Nat)
    {ci : Nat} (hci : ci < chip.placedConstraints.length) {i : Nat}
    (hi : i < chip.placedConstraints[ci].width) :
    chip.rowForm table chip.placedConstraints side (chip.placedConstraints[ci].row + i) =
      lookupForm chip.column chip.expressions.reverse table
        (side chip.placedConstraints[ci].toAndConstraint) i := by
  have spec := rowsFitFrom_spec _ _ 0 hfit
  have hfind : chip.placedConstraints.find?
      (fun c => decide (c.row ≤ chip.placedConstraints[ci].row + i ∧
        chip.placedConstraints[ci].row + i < c.row + c.width)) =
        some chip.placedConstraints[ci] := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp; omega, ci, hci, rfl, fun j hj => ?_⟩
    have := (spec j (by omega)).2.2 ci hci hj
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and, Nat.not_lt]
    intro _; omega
  simp only [Chip.rowForm]
  rw [hfind]
  simp

theorem foldl_xor_filterMap {numWords : Nat} (words : Fin numWords → Word) (cols : List Nat)
    (a : Bool) :
    (cols.filterMap fun c =>
        if h : c / 64 < numWords then
          some (⟨⟨c / 64, h⟩, ⟨c % 64, Nat.mod_lt _ (by decide)⟩⟩ :
            LocalBitRef numWords)
        else none).foldl (fun acc r => acc ^^ (words r.word).getLsbD r.bit.val) a =
      (a ^^ xorColumns (columnBit words) cols) := by
  induction cols generalizing a with
  | nil => simp
  | cons c cs ih =>
    by_cases h : c / 64 < numWords
    · simp only [List.filterMap_cons, h, ↓reduceDIte, List.foldl_cons, ih, xorColumns_cons,
        columnBit]
      cases a <;> cases (words ⟨c / 64, h⟩).getLsbD (c % 64) <;> simp
    · simp only [List.filterMap_cons, h, ↓reduceDIte, ih, xorColumns_cons, columnBit]
      simp

/-- Lane `k` of an operand built from forms is the form's value. -/
theorem lane_operandOfForms {numWords : Nat} (words : Fin numWords → Word) (F : Lane → Form)
    (k : Lane) :
    (evalLocalOperand words (operandOfForms numWords F)).getLsbD k.val =
      (F k).eval (columnBit words) := by
  simp only [evalLocalOperand, operandOfForms, Array.getElem_ofFn, BitVec.getLsbD_xor,
    getLsbD_pack64, Form.eval, Form.refs, List.foldl_toArray]
  rw [foldl_xor_filterMap]
  simp

/-! ## Soundness -/

/-- Gate `g` of the lowered chip, on side `side`: lane `k` is the form of row `64 * g + k`. -/
theorem getElem_gateOperands (chip : Chip) (table : Array (Array Form))
    (placed : List PlacedConstraint) (side : AndConstraint → Nat) (numWords count g : Nat)
    (hg : g < count) :
    (chip.gateOperands table placed side numWords count)[g]'(by
        simp [Chip.gateOperands, hg]) =
      operandOfForms numWords fun k => chip.rowForm table placed side (64 * g + k.val) := by
  simp [Chip.gateOperands]

/-- **Lowering is sound.** If the constraints of `chip` fit its chip's gates and the gates hold on
an invocation's words, every AND constraint of `chip` holds on the committed vectors the words
hold. -/
theorem six_le_layoutBits (cursor : Nat) : 6 ≤ layoutBits cursor := Nat.le_max_left _ _

/-- The rows of `chip` are its gates' lanes: `2 ^ rowBits = 2 ^ gateLog * 64`. -/
theorem two_pow_rowBits (chip : Chip) : 2 ^ chip.rowBits = 2 ^ (chip.rowBits - 6) * 64 := by
  have : 6 ≤ chip.rowBits := six_le_layoutBits _
  rw [show 64 = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega

/-- **Lowering is sound.** If one invocation of the lowered chip satisfies its gates, the chip's
constraints hold on the committed vectors its words hold. -/
theorem lower_sound (chip : Chip) (name : String) (ports : List PortSpec)
    (hfit : chip.RowsFit = true) (w : Witness (chip.lower name ports).wordLog)
    (h : (chip.lower name ports).GatesHold w) :
    chip.Holds (chip.decode w) := by
  intro c hc i hi
  obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
  have hpi : ci < chip.placedConstraints.length := by
    rw [Chip.placedConstraints, length_placeConstraints]; exact hci
  have hp : chip.placedConstraints[ci].toAndConstraint = chip.andConstraints[ci] :=
    placeConstraints_getElem 0 chip.andConstraints ci hpi
  rw [← hp] at hi ⊢
  obtain ⟨-, hend, -⟩ := rowsFitFrom_spec _ _ 0 hfit ci hpi
  generalize hrdef : chip.placedConstraints[ci].row + i = r
  have hr : r < 2 ^ (chip.rowBits - 6) * 64 := by rw [← two_pow_rowBits]; omega
  have hg : r / 64 < 2 ^ (chip.lower name ports).gateLog := by
    show r / 64 < 2 ^ (chip.rowBits - 6)
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hr
  have hgate := h ⟨r / 64, hg⟩
  have hlane := congrArg (fun x => x.getLsbD (r % 64)) hgate
  simp only [BitVec.getLsbD_and] at hlane
  -- Each side's lane `r % 64` of gate `r / 64` is that side's bit `i`.
  have key : ∀ side : AndConstraint → Nat,
      (evalLocalOperand w (operandOfForms (2 ^ (chip.columnBits - 6)) fun k =>
        chip.rowForm chip.formTable chip.placedConstraints side (64 * (r / 64) + k.val))).getLsbD
          (r % 64) =
        value (chip.decode w) chip.expressions (side chip.placedConstraints[ci].toAndConstraint)
          i := by
    intro side
    refine (lane_operandOfForms (numWords := 2 ^ (chip.columnBits - 6)) w _
      ⟨r % 64, Nat.mod_lt _ (by decide)⟩).trans ?_
    simp only [Nat.div_add_mod]
    rw [← hrdef, rowForm_at chip hfit _ side hpi hi, Chip.formTable,
      lookupForm_formTableRev, eval_formRev]
    rfl
  have ka := key (·.a)
  have kb := key (·.b)
  have kc := key (·.c)
  change (_ && _) = _ at hlane
  have hg' : r / 64 < 2 ^ (chip.rowBits - 6) := hg
  simp only [Chip.lower, getElem_gateOperands _ _ _ _ _ _ _ hg'] at hlane
  rw [← ka, ← kb, ← kc]
  exact hlane

/-- **What a port reads.** Lane `k` of port `p` is bit `low + (k - lane)` of its committed
vector, on the lanes the port covers, and zero elsewhere. -/
theorem lower_io_getLsbD (chip : Chip) (name : String) (ports : List PortSpec)
    (w : Fin (2 ^ (chip.lower name ports).wordLog) → Word) (p : Fin ports.length) {k : Nat}
    (hk : k < 64) :
    (evalLocalOperand w ((chip.lower name ports).io p)).getLsbD k =
      (decide (ports[p].lane ≤ k ∧ k < ports[p].lane + ports[p].length) &&
        chip.decode w ports[p].id (ports[p].low + (k - ports[p].lane))) := by
  refine (lane_operandOfForms w _ ⟨k, hk⟩).trans ?_
  dsimp only
  split
  · rename_i h; simp [Form.eval, h, Chip.decode, Nat.add_assoc]
  · rename_i h; simp [Form.eval, Form.zero, h]

end Arithmetization
