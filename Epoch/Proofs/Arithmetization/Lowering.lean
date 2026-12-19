import Epoch.Arithmetization.Lowering
import Epoch.Proofs.R1CS
import Epoch.Proofs.Arithmetization.Circuit

/-!
# Soundness of lowering

If the gates of `chip.lower` hold on an invocation's words, the AND constraints of `chip` hold on
the committed vectors those words hold (`Chip.decode`). For a circuit: if the system it lowers
to is satisfied, every invocation's chip constraints and every copy constraint hold on the
vectors the witness holds (`Circuit.lower_sound`), and each public word is its value,
zero-extended (`Circuit.publicInput_canonical`, `Circuit.encodeWords_decodeWords`).
-/

namespace Arithmetization

open R1CS

/-! ## Evaluating forms -/

/-- The XOR of the bits at `cols`. -/
abbrev xorColumns (bit : Nat → Bool) (cols : List Nat) : Bool := xorList (cols.map bit)

/-- A form's value: the XOR of its columns' bits and its constant. -/
def Form.eval (bit : Nat → Bool) (f : Form) : Bool := xorColumns bit f.cols ^^ f.const

@[simp] theorem xorColumns_nil (bit : Nat → Bool) : xorColumns bit [] = false := rfl

@[simp] theorem xorColumns_cons (bit : Nat → Bool) (c : Nat) (cs : List Nat) :
    xorColumns bit (c :: cs) = (bit c ^^ xorColumns bit cs) := rfl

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

theorem eval_maskedForm (bit : Nat → Bool) (f : Nat → Form) (g : Nat → Bool) (mask : Nat)
    (h : ∀ n, (f n).eval bit = g n) :
    ∀ n : Nat, (maskedForm f mask n).eval bit = maskedParity g mask n
  | 0 => rfl
  | n + 1 => by
    simp only [maskedForm, maskedParity]
    split
    · next hm => rw [Form.eval_add, eval_maskedForm bit f g mask h n, h n, hm, Bool.true_and]
    · next hm =>
      rw [eval_maskedForm bit f g mask h n, Bool.not_eq_true] at *
      simp [hm]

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
      | place x low width =>
        simp only [Op.form, Op.eval]
        split
        · next h => simp [h, ih]
        · next h => simp [h, Form.zero, Form.eval]
      | linear x masks =>
        simp only [Op.form, Op.eval]
        exact eval_maskedForm bit _ _ _ (fun n => ih x n) 64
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

/-- Position `r` of the row owners of constraints placed from `cursor` is the constraint that
holds row `cursor + r`. -/
theorem rowOwners_placeConstraints : ∀ (cs : List AndConstraint) (cursor r : Nat),
    ((placeConstraints cursor cs).flatMap fun c => List.replicate c.width c)[r]? =
      (placeConstraints cursor cs).find? fun c => c.row ≤ cursor + r ∧ cursor + r < c.row + c.width
  | [], _, _ => by simp [placeConstraints]
  | c :: cs, cursor, r => by
    simp only [placeConstraints, List.flatMap_cons, List.find?_cons]
    by_cases hr : r < c.width
    · have : cursor + r < cursor + c.width := by omega
      simp [List.getElem?_append_left, hr, this]
    · have hge : ¬ cursor + r < cursor + c.width := by omega
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hr)]
      simp only [List.length_replicate, Nat.le_add_right, hge, and_false, decide_false]
      rw [rowOwners_placeConstraints cs (cursor + c.width) (r - c.width)]
      congr 1
      funext p
      rw [show cursor + c.width + (r - c.width) = cursor + r from by omega]

/-- Each row's owner is the constraint placed over it. -/
theorem rowOwners_getElem? (chip : Chip) (r : Nat) :
    (rowOwners chip.placedConstraints)[r]? =
      chip.placedConstraints.find? fun c => c.row ≤ r ∧ r < c.row + c.width := by
  have := rowOwners_placeConstraints chip.andConstraints 0 r
  simpa [rowOwners, Chip.placedConstraints] using this

/-- Row `row + i` of a placed constraint holds that constraint's bit `i`. -/
theorem rowForm_at (chip : Chip) (hfit : chip.RowsFit = true)
    (lookup : Nat → Nat → Form) (side : AndConstraint → Nat)
    {ci : Nat} (hci : ci < chip.placedConstraints.length) {i : Nat}
    (hi : i < chip.placedConstraints[ci].width) :
    rowForm lookup (rowOwners chip.placedConstraints) side (chip.placedConstraints[ci].row + i) =
      lookup (side chip.placedConstraints[ci].toAndConstraint) i := by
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
  simp only [rowForm]
  rw [rowOwners_getElem?, hfind]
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
theorem getElem_gateOperands (lookup : Nat → Nat → Form)
    (owners : Array PlacedConstraint) (side : AndConstraint → Nat) (numWords count g : Nat)
    (hg : g < count) :
    (gateOperands lookup owners side numWords count)[g]'(by
        simp [gateOperands, hg]) =
      operandOfForms numWords fun k => rowForm lookup owners side (64 * g + k.val) := by
  simp [gateOperands]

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
        rowForm (lookupForm chip.column chip.expressions.reverse chip.formTable)
          (rowOwners chip.placedConstraints) side (64 * (r / 64) + k.val))).getLsbD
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
  simp only [Chip.lower, getElem_gateOperands _ _ _ _ _ _ hg'] at hlane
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

/-! ## Circuits: ports -/

/-- Each region's ports in `P` start each region's ports in `P'`. -/
def PortsGrow (P P' : Array (List PortSpec)) : Prop :=
  P.size = P'.size ∧ ∀ r : Nat, P[r]! <+: P'[r]!

theorem PortsGrow.refl (P : Array (List PortSpec)) : PortsGrow P P :=
  ⟨rfl, fun _ => List.prefix_refl _⟩

theorem PortsGrow.trans {P P' P'' : Array (List PortSpec)} (h₁ : PortsGrow P P')
    (h₂ : PortsGrow P' P'') : PortsGrow P P'' :=
  ⟨h₁.1.trans h₂.1, fun r => (h₁.2 r).trans (h₂.2 r)⟩

theorem portIndex_spec (ports : List PortSpec) (port : PortSpec) :
    ports <+: (portIndex ports port).1 ∧
      (portIndex ports port).1[(portIndex ports port).2]? = some port := by
  unfold portIndex
  split
  · rename_i i h
    refine ⟨List.prefix_refl _, ?_⟩
    obtain ⟨hi, heq, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only at heq ⊢
    rw [List.getElem?_eq_getElem hi]
    simpa using heq
  · exact ⟨List.prefix_append _ _, by simp⟩

/-- What a port reference of placement `p` must say, against the final ports `P`: its region and
invocation are `p`'s, and in a region of `P`, its port is `p`'s. -/
def RefOf (P : Array (List PortSpec)) (p : Placement InvocationVector) (ref : Nat × Nat × Nat) :
    Prop :=
  ref.1 = p.source.region ∧ ref.2.1 = p.source.invocation ∧
    (p.source.region < P.size → P[p.source.region]![ref.2.2]? = some p.port)

theorem RefOf.grow {P P' : Array (List PortSpec)} (h : PortsGrow P P')
    {p : Placement InvocationVector} {ref : Nat × Nat × Nat} (hr : RefOf P p ref) :
    RefOf P' p ref := by
  refine ⟨hr.1, hr.2.1, fun hlt => ?_⟩
  exact getElem?_of_prefix (h.2 _) (hr.2.2 (h.1 ▸ hlt))

theorem portStep_spec (acc : Array (List PortSpec) × List (Nat × Nat × Nat))
    (p : Placement InvocationVector) :
    PortsGrow acc.1 (portStep acc p).1 ∧
      ∃ ref, (portStep acc p).2 = ref :: acc.2 ∧ RefOf (portStep acc p).1 p ref := by
  obtain ⟨hpre, hget⟩ := portIndex_spec acc.1[p.source.region]! p.port
  simp only [portStep]
  refine ⟨⟨by simp, fun r => ?_⟩, _, rfl, rfl, rfl, fun hlt => ?_⟩
  · by_cases hlt : p.source.region < acc.1.size
    · by_cases hr : p.source.region = r
      · subst hr; rw [Array.getElem!_set!_self _ _ _ hlt]; exact hpre
      · rw [Array.getElem!_set!_ne _ _ _ _ hr]; exact List.prefix_refl _
    · have : acc.1.set! p.source.region (portIndex acc.1[p.source.region]! p.port).1 = acc.1 := by
        simp [Array.setIfInBounds, hlt]
      rw [this]; exact List.prefix_refl _
  · simp only [Array.size_set!] at hlt
    rw [Array.getElem!_set!_self _ _ _ hlt]; exact hget

theorem foldl_portStep (ps : List (Placement InvocationVector)) :
    ∀ (acc : Array (List PortSpec) × List (Nat × Nat × Nat)),
      PortsGrow acc.1 (ps.foldl portStep acc).1 ∧
        ∃ refs, (ps.foldl portStep acc).2 = refs.reverse ++ acc.2 ∧
          Forall₂ (RefOf (ps.foldl portStep acc).1) ps refs := by
  induction ps with
  | nil => intro acc; exact ⟨PortsGrow.refl _, [], by simp, .nil⟩
  | cons p ps ih =>
    intro acc
    obtain ⟨hg, ref, h2, href⟩ := portStep_spec acc p
    obtain ⟨hg', refs, h2', hrefs⟩ := ih (portStep acc p)
    refine ⟨hg.trans hg', ref :: refs, ?_, .cons (href.grow hg') hrefs⟩
    simp only [List.foldl_cons, h2', h2, List.reverse_cons, List.append_assoc]
    rfl

/-- What the check of copy constraint `c` must say, against the final ports `P`. -/
def CheckOf (P : Array (List PortSpec)) (c : CopyConstraint) (raw : RawCheck) : Prop :=
  raw.publicBits = c.publicBits ∧ raw.constant = c.constant ∧
    Forall₂ (RefOf P) c.committed raw.ports

theorem foldl_checkStep (cs : List CopyConstraint) :
    ∀ (acc : Array (List PortSpec) × List RawCheck),
      PortsGrow acc.1 (cs.foldl checkStep acc).1 ∧
        ∃ raws, (cs.foldl checkStep acc).2 = raws.reverse ++ acc.2 ∧
          Forall₂ (CheckOf (cs.foldl checkStep acc).1) cs raws := by
  induction cs with
  | nil => intro acc; exact ⟨PortsGrow.refl _, [], by simp, .nil⟩
  | cons c cs ih =>
    intro acc
    obtain ⟨hg, refs, h2, hrefs⟩ := foldl_portStep c.committed (acc.1, [])
    have hstep : checkStep acc c =
        ((c.committed.foldl portStep (acc.1, [])).1,
         ⟨refs, c.publicBits, c.constant⟩ :: acc.2) := by
      simp only [checkStep, h2, List.append_nil, List.reverse_reverse]
    obtain ⟨hg', raws, h2', hraws⟩ := ih (checkStep acc c)
    rw [hstep] at hg' h2' hraws
    rw [List.foldl_cons, hstep]
    refine ⟨hg.trans hg', ⟨refs, c.publicBits, c.constant⟩ :: raws, ?_, .cons ?_ hraws⟩
    · rw [h2']; simp
    · exact ⟨rfl, rfl, hrefs.imp fun _ _ h => h.grow hg'⟩

theorem assignPorts_spec (n : Nat) (cs : List CopyConstraint) :
    (assignPorts n cs).1.size = n ∧
      Forall₂ (CheckOf (assignPorts n cs).1) cs (assignPorts n cs).2 := by
  obtain ⟨hg, raws, h2, hraws⟩ := foldl_checkStep cs (Array.replicate n [], [])
  simp only [assignPorts]
  refine ⟨by rw [← hg.1]; simp, ?_⟩
  rw [h2]; simpa using hraws

/-! ## Circuits: what an I/O check reads -/

theorem toIOCheck?_spec {pubWords : Nat} {regions : Array R1CS.Region} {c : RawCheck}
    {ch : IOCheck pubWords regions} (h : c.toIOCheck? pubWords regions = some ch) :
    ∃ ports bits, c.ports.mapM (portRef? regions) = some ports ∧
      c.publicBits.mapM (publicRef? pubWords) = some bits ∧
      ch = { chipPorts := ports.toArray, pub := publicOperand bits c.constant } := by
  unfold RawCheck.toIOCheck? at h
  cases hp : c.ports.mapM (portRef? regions) with
  | none => simp [hp] at h
  | some ports =>
    cases hb : c.publicBits.mapM (publicRef? pubWords) with
    | none => simp [hp, hb] at h
    | some bits =>
      simp only [hp, hb] at h
      exact ⟨ports, bits, rfl, rfl, Option.some.inj (h.symm.trans rfl)⟩

theorem portRef?_spec {regions : Array R1CS.Region} {raw : Nat × Nat × Nat}
    {ref : ChipIORef regions} (h : portRef? regions raw = some ref) :
    ref.region.val = raw.1 ∧ ref.inv.val = raw.2.1 ∧ ref.port.val = raw.2.2 := by
  obtain ⟨r, inv, p⟩ := raw
  unfold portRef? at h
  dsimp only at h
  by_cases hr : r < regions.size
  · simp only [hr, ↓reduceDIte] at h
    by_cases hi : inv < regions[r].invocations
    · simp only [hi, ↓reduceDIte] at h
      by_cases hp : p < regions[r].chip.numIO
      · simp only [hp, ↓reduceDIte] at h; cases h; exact ⟨rfl, rfl, rfl⟩
      · simp [hp] at h
    · simp [hi] at h
  · simp [hr] at h

theorem publicRef?_spec {pubWords : Nat} {raw : Nat × Nat × Nat}
    {out : Nat × LocalBitRef pubWords} (h : publicRef? pubWords raw = some out) :
    out.1 = raw.1 ∧ out.2.word.val = raw.2.1 ∧ out.2.bit.val = raw.2.2 := by
  obtain ⟨lane, word, bit⟩ := raw
  unfold publicRef? at h
  dsimp only at h
  by_cases hw : word < pubWords ∧ bit < 64
  · simp only [hw, and_self, ↓reduceDIte] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · simp only [hw, ↓reduceDIte] at h; contradiction

theorem foldl_filterMap_lane {pubWords : Nat} (f : LocalBitRef pubWords → Bool) (row : Nat) :
    ∀ (bits : List (Nat × LocalBitRef pubWords)) (init : Bool),
      (bits.filterMap fun (lane, ref) => if lane = row then some ref else none).foldl
          (fun acc r => acc ^^ f r) init =
        (init ^^ xorList (bits.map fun (lane, ref) => decide (lane = row) && f ref))
  | [], init => by simp
  | (lane, ref) :: bits, init => by
    by_cases h : lane = row
    · simp only [List.filterMap_cons, h, ↓reduceIte, List.foldl_cons,
        foldl_filterMap_lane f row bits, List.map_cons, xorList_cons, decide_true, Bool.true_and]
      simp
    · simp only [List.filterMap_cons, h, ↓reduceIte, foldl_filterMap_lane f row bits,
        List.map_cons, xorList_cons, decide_false, Bool.false_and, Bool.false_xor]

/-- Bit `row` of a public operand: its bits on that lane, and its constant's bit. -/
theorem publicOperand_getLsbD {pubWords : Nat} (pub : PublicInput pubWords)
    (bits : List (Nat × LocalBitRef pubWords)) (constant : Nat) {row : Nat} (h64 : row < 64) :
    (evalLocalOperand pub (publicOperand bits constant)).getLsbD row =
      (xorList (bits.map fun (lane, ref) => decide (lane = row) && (pub ref.word).getLsbD ref.bit)
        ^^ constant.testBit row) := by
  simp only [evalLocalOperand, publicOperand, BitVec.getLsbD_xor]
  rw [getLsbD_pack64 _ ⟨row, h64⟩]
  simp only [Array.getElem_ofFn, List.foldl_toArray']
  rw [foldl_filterMap_lane, BitVec.getLsbD_ofNat]
  simp [h64]

/-- Bit `row` of an I/O check: its public operand's, XOR its ports'. -/
theorem evalIOCheck_getLsbD (C : ChipSystem) (pub : PublicInput C.publicWords)
    (W : Witness C.wordLog) (ch : IOCheck C.publicWords C.regions) (row : Nat) :
    (C.evalIOCheck pub W ch).getLsbD row =
      ((evalLocalOperand pub ch.pub).getLsbD row ^^
        xorList (ch.chipPorts.toList.map fun ref => (C.evalPort W ref).getLsbD row)) := by
  unfold ChipSystem.evalIOCheck
  rw [← Array.foldl_toList]
  generalize evalLocalOperand pub ch.pub = init
  induction ch.chipPorts.toList generalizing init with
  | nil => simp
  | cons ref refs ih => rw [List.foldl_cons, ih]; simp

/-- The public bits a list of placements places, read at `row`, are their XOR. -/
theorem xorList_publicBits (val : Nat → Bits) (row : Nat) :
    ∀ (publics : List (Placement Nat)),
      xorList ((publics.flatMap fun p =>
          (List.range p.length).map fun t => (p.destinationLow + t, p.source, p.sourceLow + t)).map
        fun (lane, word, bit) => decide (lane = row) && val word bit) =
        termsAt val publics row
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.map_append, xorList_append, xorList_publicBits val row ps,
      termsAt_cons, List.map_map]
    congr 1
    rw [show ((fun (x : Nat × Nat × Nat) => decide (x.1 = row) && val x.2.1 x.2.2) ∘
        fun t => (p.destinationLow + t, p.source, p.sourceLow + t)) =
        fun t => decide (p.destinationLow + t = row) && val p.source (p.sourceLow + t) from rfl,
      xorList_range]
    rfl

/-! ## Circuits: soundness of lowering -/

theorem size_chipRegions (S : Circuit) : S.chipRegions.size = S.regions.size := by
  simp [Circuit.chipRegions]

theorem chipRegions_chip (S : Circuit) (r : Nat) (h : r < S.chipRegions.size) :
    S.chipRegions[r].chip = (S.regions[r]!).chip.lower (S.regions[r]!).name S.ports[r]! := by
  have h' : r < S.regions.size := by rwa [size_chipRegions] at h
  simp [Circuit.chipRegions, getElem!_pos S.regions r h']

theorem chipRegions_invocations (S : Circuit) (r : Nat) (h : r < S.chipRegions.size) :
    S.chipRegions[r].invocations = (S.regions[r]!).invocations := by
  have h' : r < S.regions.size := by rwa [size_chipRegions] at h
  simp [Circuit.chipRegions, getElem!_pos S.regions r h']

/-- `lower_io_getLsbD`, for a chip known to be a lowered one. -/
theorem io_getLsbD_of_eq {R : R1CS.Chip} {chip : Chip} {name : String} {ports : List PortSpec}
    (hR : R = chip.lower name ports) (w : Fin (2 ^ R.wordLog) → Word) (p : Fin R.numIO)
    {port : PortSpec} (hp : ports[p.val]? = some port) {k : Nat} (hk : k < 64) :
    (evalLocalOperand w (R.io p)).getLsbD k =
      (decide (port.lane ≤ k ∧ k < port.lane + port.length) &&
        chip.decode w port.id (port.low + (k - port.lane))) := by
  subst hR
  obtain ⟨pv, hpv⟩ := p
  have hlt : pv < ports.length := hpv
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hp
  have h := lower_io_getLsbD chip name ports w ⟨pv, hlt⟩ hk
  simp only [Fin.getElem_fin, hp] at h
  exact h

/-- `lower_sound`, for a chip known to be a lowered one. -/
theorem holds_of_eq {R : R1CS.Chip} {chip : Chip} {name : String} {ports : List PortSpec}
    (hR : R = chip.lower name ports) (hfit : chip.RowsFit = true) (w : Fin (2 ^ R.wordLog) → Word)
    (h : R.GatesHold w) : chip.Holds (chip.decode w) := by
  subst hR; exact lower_sound chip name ports hfit w h

/-- **What a lowered circuit is.** If `S` lowers to `C`, then `C` is `S`'s shape, regions and
the checks its raw checks become, and its chips' rows fit them. Proofs about `C` start here. -/
theorem Circuit.lower_cases (S : Circuit) {C : ChipSystem} (hC : S.lower = some C)
    {motive : ChipSystem → Prop}
    (h : ∀ (l : List (IOCheck S.publicWidths.size S.chipRegions))
      (hv : ChipSystem.Valid S.shape S.chipRegions l.toArray),
      S.regions.all (·.chip.RowsFit) = true →
      S.rawChecks.mapM (·.toIOCheck? S.publicWidths.size S.chipRegions) = some l →
      motive (ChipSystem.ofValid S.shape S.chipRegions l.toArray hv)) :
    motive C := by
  unfold Circuit.lower at hC
  by_cases hfit : S.privatesHomed = true ∧ S.errors.isEmpty = true ∧
      S.regions.all (·.chip.RowsFit) = true
  case neg => simp only [hfit, ↓reduceIte, reduceCtorEq] at hC
  simp only [hfit, and_self, ↓reduceIte] at hC
  cases hl : S.rawChecks.mapM (·.toIOCheck? S.publicWidths.size S.chipRegions) with
  | none => simp [hl] at hC
  | some l =>
  simp only [hl] at hC
  unfold checkedSystem at hC
  split at hC
  case isFalse => contradiction
  rename_i hv
  cases hC
  exact h l hv hfit.2.2 hl

/-- **Lowering a circuit is sound.** If the chip system a circuit lowers to is satisfied,
every invocation's chip constraints hold on its vectors, every copy constraint holds, and each
public word's bits above its value's width are zero. -/
theorem Circuit.lower_sound (S : Circuit) {C : ChipSystem} (hC : S.lower = some C)
    (pub : PublicInput C.publicWords) (W : Witness C.wordLog) (hsat : C.Satisfies pub W) :
    (∀ r inv, r < S.regions.size → inv < (S.regions[r]!).invocations →
      (S.regions[r]!).chip.Holds fun id => vectorBits S C W ⟨r, inv, id⟩) ∧
    (∀ c ∈ S.copyConstraints, c.Holds (vectorBits S C W) (publicBits C pub)) ∧
    (∀ j, j < S.publicWidths.size → ∀ i, S.publicWidths[j]! ≤ i → i < 64 →
      publicBits C pub j i = false) := by
  revert pub W hsat
  refine S.lower_cases hC (motive := fun C => ∀ (pub : PublicInput C.publicWords)
    (W : Witness C.wordLog), C.Satisfies pub W →
    (∀ r inv, r < S.regions.size → inv < (S.regions[r]!).invocations →
      (S.regions[r]!).chip.Holds fun id => vectorBits S C W ⟨r, inv, id⟩) ∧
    (∀ c ∈ S.copyConstraints, c.Holds (vectorBits S C W) (publicBits C pub)) ∧
    (∀ j, j < S.publicWidths.size → ∀ i, S.publicWidths[j]! ≤ i → i < 64 →
      publicBits C pub j i = false)) ?_
  intro l _ hfit hl pub W hsat
  obtain ⟨hchips, hchecks⟩ := (ChipSystem.satisfies_iff _ pub W).mp hsat
  have hlist := forall₂_of_mapM_eq_some hl
  refine ⟨?_, ?_, ?_⟩
  · -- Every invocation's constraints hold.
    intro r inv hr hinv
    have hr' : r < S.chipRegions.size := by rwa [size_chipRegions]
    have hi' : inv < S.chipRegions[r].invocations := by rwa [chipRegions_invocations]
    have hrows : (S.regions[r]!).chip.RowsFit = true := by
      rw [getElem!_pos S.regions r hr]
      exact (Array.all_eq_true.mp hfit) r hr
    have h := holds_of_eq (chipRegions_chip S r hr') hrows _ (hchips ⟨r, hr'⟩ ⟨inv, hi'⟩)
    have hv : (fun id => vectorBits S _ W ⟨r, inv, id⟩) =
        (S.regions[r]!).chip.decode (ChipSystem.sliceWitness _ W ⟨r, hr'⟩ ⟨inv, hi'⟩) := by
      funext id; simp only [vectorBits, hr', hi', ↓reduceDIte]; rfl
    rw [hv]; exact h
  · -- Every copy constraint holds: its check is zero.
    intro c hc row h64
    obtain ⟨hPsize, hF⟩ := assignPorts_spec S.regions.size S.copyConstraints
    obtain ⟨raw, hraw, hpubBits, hconst, hrefs⟩ := exists_of_forall₂_mem hF hc
    obtain ⟨ch, hch, hto⟩ :=
      exists_of_forall₂_mem hlist (List.mem_append_left _ hraw : raw ∈ S.rawChecks)
    obtain ⟨ports, bits, hports, hbits, rfl⟩ := toIOCheck?_spec hto
    have hz : BitVec.getLsbD _ row = BitVec.getLsbD 0#64 row :=
      congrArg (BitVec.getLsbD · row) (hchecks _ hch)
    rw [evalIOCheck_getLsbD _ pub W _ row, BitVec.getLsbD_zero] at hz
    have hop := publicOperand_getLsbD pub bits raw.constant h64
    rw [hop] at hz
    -- The public bits are the public placements.
    have hpub : xorList (bits.map fun (lane, ref) => decide (lane = row) &&
        (pub ref.word).getLsbD ref.bit) = termsAt (publicBits _ pub) c.publics row := by
      rw [← map_eq_of_forall₂ (f := fun (x : Nat × Nat × Nat) =>
          decide (x.1 = row) && publicBits _ pub x.2.1 x.2.2) ?_
          (forall₂_of_mapM_eq_some hbits), hpubBits]
      · exact xorList_publicBits _ row c.publics
      · intro a b hab
        obtain ⟨h1, h2, h3⟩ := publicRef?_spec hab
        obtain ⟨lane, ⟨word, hword⟩, bit⟩ := b
        obtain ⟨lane', word', bit'⟩ := a
        simp only at h1 h2 h3
        subst h1 h2 h3
        simp [publicBits, hword]
    -- The ports are the committed placements.
    have hport : xorList (ports.toArray.toList.map fun ref =>
        (ChipSystem.evalPort _ W ref).getLsbD row) =
        termsAt (vectorBits S _ W) c.committed row := by
      rw [List.toList_toArray, termsAt]
      refine congrArg xorList (map_eq_of_forall₂ ?_ (hrefs.compose
        (forall₂_of_mapM_eq_some hports))).symm
      intro p ref ⟨rawRef, ⟨h1, h2, h3⟩, href⟩
      obtain ⟨g1, g2, g3⟩ := portRef?_spec href
      obtain ⟨⟨r, hr⟩, ⟨inv, hi⟩, ⟨port, hport⟩⟩ := ref
      obtain ⟨rr, ri, rp⟩ := rawRef
      obtain ⟨⟨sr, si, committed⟩, sl, dl, len⟩ := p
      simp only at g1 g2 g3 h1 h2 h3
      subst g1 g2 g3 h1 h2
      have hp := h3 (by rw [hPsize, ← size_chipRegions]; exact hr)
      have hio := io_getLsbD_of_eq (chipRegions_chip S r hr)
        (ChipSystem.sliceWitness _ W ⟨r, hr⟩ ⟨inv, hi⟩) ⟨port, hport⟩ hp h64
      have hi' : inv < S.chipRegions[r].invocations := hi
      simp only [Placement.bitAt, vectorBits]
      rw [dite_eq_left hr, dite_eq_left hi']
      exact hio.symm
    rw [hpub, hport, hconst] at hz
    revert hz
    cases termsAt (vectorBits S _ W) c.committed row <;>
      cases termsAt (publicBits _ pub) c.publics row <;> cases c.constant.testBit row <;> simp
  · -- Each public word's bits above its value's width are zero: its pin check is zero.
    intro j hj i hlo hhi
    have hw : S.publicWidths[j]! < 64 := by omega
    have hmem : (⟨[], (List.range (64 - S.publicWidths[j]!)).map fun t =>
        (S.publicWidths[j]! + t, j, S.publicWidths[j]! + t), 0⟩ : RawCheck) ∈ S.rawChecks := by
      refine List.mem_append_right _ ?_
      simp only [pinChecks]
      refine List.mem_filterMap.mpr ⟨(S.publicWidths[j]!, j), ?_, by simp [hw]⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hj]
    obtain ⟨ch, hch, hto⟩ := exists_of_forall₂_mem hlist hmem
    obtain ⟨ports, bits, hports, hbits, rfl⟩ := toIOCheck?_spec hto
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hports
    subst hports
    have hz : BitVec.getLsbD _ i = BitVec.getLsbD 0#64 i :=
      congrArg (BitVec.getLsbD · i) (hchecks _ hch)
    rw [evalIOCheck_getLsbD _ pub W _ i, BitVec.getLsbD_zero] at hz
    have hop := publicOperand_getLsbD pub bits 0 hhi
    rw [hop] at hz
    rw [← map_eq_of_forall₂ (f := fun (x : Nat × Nat × Nat) =>
        decide (x.1 = i) && publicBits _ pub x.2.1 x.2.2) ?_ (forall₂_of_mapM_eq_some hbits)] at hz
    · simp only [List.map_map] at hz
      rw [show ((fun (x : Nat × Nat × Nat) => decide (x.1 = i) && publicBits _ pub x.2.1 x.2.2) ∘
          fun t => (S.publicWidths[j]! + t, j, S.publicWidths[j]! + t)) =
          fun t => decide (S.publicWidths[j]! + t = i) &&
            publicBits _ pub j (S.publicWidths[j]! + t) from rfl, xorList_range] at hz
      have hin : S.publicWidths[j]! ≤ i ∧ i < S.publicWidths[j]! + (64 - S.publicWidths[j]!) := by
        omega
      have hsum : S.publicWidths[j]! + (i - S.publicWidths[j]!) = i := by omega
      simp only [hin, hsum, Nat.zero_testBit, Bool.xor_false, List.map_nil, xorList_nil] at hz
      exact hz
    · intro a b hab
      obtain ⟨h1, h2, h3⟩ := publicRef?_spec hab
      obtain ⟨lane, ⟨word, hword⟩, bit⟩ := b
      obtain ⟨lane', word', bit'⟩ := a
      simp only at h1 h2 h3
      subst h1 h2 h3
      simp [publicBits, hword]

/-- A lowered circuit has one public word per public value. -/
theorem Circuit.lower_publicWords (S : Circuit) {C : ChipSystem} (hC : S.lower = some C) :
    C.publicWords = S.publicWidths.size :=
  S.lower_cases hC (motive := fun C => C.publicWords = S.publicWidths.size)
    fun _ _ _ _ => rfl

/-- **A satisfiable public input is canonical.** Each public word's bits at or above its value's
width are zero, so the word is its value, zero-extended. -/
theorem Circuit.publicInput_canonical (S : Circuit) {C : ChipSystem} (hC : S.lower = some C)
    (pub : PublicInput C.publicWords) (W : Witness C.wordLog) (hsat : C.Satisfies pub W)
    (j : Fin C.publicWords) (i : Nat) (hi : S.publicWidths[j.val]! ≤ i) :
    (pub j).getLsbD i = false := by
  by_cases h64 : i < 64
  · have hj : j.val < S.publicWidths.size := Circuit.lower_publicWords S hC ▸ j.isLt
    have := (Circuit.lower_sound S hC pub W hsat).2.2 j.val hj i hi h64
    simpa [publicBits, j.isLt] using this
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- **Decoding a satisfiable public input and encoding it again gives it back**, for a circuit
whose public values are `n` words of `w` bits. So each such circuit's public input is the
encoding of the words it states. -/
theorem Circuit.encodeWords_decodeWords (S : Circuit) {C : ChipSystem} (hC : S.lower = some C)
    {w n : Nat} (hw : S.publicWidths.toList = List.replicate n w)
    (pub : PublicInput C.publicWords) (W : Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodeWords C (decodeWords w n C pub) = pub := by
  have hn : C.publicWords = n := by
    rw [Circuit.lower_publicWords S hC, ← Array.length_toList, hw, List.length_replicate]
  funext j
  have hj : j.val < n := hn ▸ j.isLt
  have hwj : S.publicWidths[j.val]! = w := by
    have := congrArg (fun l : List Nat => l[j.val]?) hw
    simp only [Array.getElem?_toList, List.getElem?_replicate, hj, ↓reduceIte] at this
    rw [getElem!_pos S.publicWidths j.val (Array.getElem?_eq_some_iff.mp this).1]
    exact Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans this)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeWords, decodeWords, publicWord, hj, j.isLt, ↓reduceDIte, Vector.getElem_ofFn,
    BitVec.getLsbD_setWidth]
  by_cases hiw : i < w
  · simp [hiw, hi]
  · rw [Circuit.publicInput_canonical S hC pub W hsat j i (by rw [hwj]; omega)]
    simp [hiw]

end Arithmetization
