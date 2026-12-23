import Epoch.Proofs.Arithmetization.Compiled
import Epoch.Proofs.R1CS

/-!
# The exported system accepts what the compiled system accepts

`exportedSystem_holds` and `exportedSystem_lifts`: the system over one vector that the
exporter writes, with the unit and the public words as the verifier's prefix, is satisfied on a
public input's prefix exactly when the circuit's system is satisfied on the public input. The
steps:

- an operand over the vector has the value of the system's operand on the witness the vector
  holds from its offset (`eval_vectorOperand`), so the vector satisfies one system exactly
  when that witness satisfies the other (`vectorSystem_satisfies`);
- a chip system reads no word past its last region (`ChipSystem.satisfies_of_agree`), so a
  witness cut there, as the exporter writes it, satisfies it still.
-/

namespace Arithmetization

open R1CS

/-- The witness a vector holds from word `offset`: zero past the vector's end. -/
def fromVector {wordLog : Nat} (numWords offset : Nat) (z : Witness wordLog) :
    Fin numWords → Word :=
  fun u => if h : offset + u.val < 2 ^ wordLog then z ⟨offset + u.val, h⟩ else 0#64

/-- A reference over the vector reads what the system's reference reads; one the vector does
not have reads zero. -/
theorem readBit_vectorRef {p w k : Nat} {pad : Nat} (offset : Nat) {pub : PublicInput p}
    {v : PublicInput (1 + p + pad)} (hv : Prefixed pad v pub)
    (z : Witness k) (ref : BitRef p (2 ^ w)) :
    ((vectorRef pad offset k ref).elim false (readBit v z)) =
      readBit pub (fromVector (2 ^ w) offset z) ref := by
  obtain ⟨word, bit⟩ := ref
  cases word with
  | pub j => simp [vectorRef, readBit, hv.2 j]
  | wit u =>
    by_cases h : offset + u.val < 2 ^ k
    · simp [vectorRef, readBit, fromVector, h]
    · simp [vectorRef, readBit, fromVector, h]

/-- A form over the vector has the value of the system's form. -/
theorem evalBitForm_vector {p w k : Nat} {pad : Nat} (offset : Nat) {pub : PublicInput p}
    {v : PublicInput (1 + p + pad)} (hv : Prefixed pad v pub)
    (z : Witness k) (f : BitForm p (2 ^ w)) :
    evalBitForm v z (f.filterMap (vectorRef pad offset k)) =
      evalBitForm pub (fromVector (2 ^ w) offset z) f := by
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filterMap]
  generalize f.toList = l
  generalize false = acc
  induction l generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filterMap_cons, List.foldl_cons, ← readBit_vectorRef offset hv z r]
    cases hr : vectorRef pad offset k r with
    | none => simpa using ih acc
    | some r' => simpa using ih _

/-- An operand over the vector has the value of the system's operand. -/
theorem eval_vectorOperand {p w k : Nat} {pad : Nat} (offset : Nat) (unit : Bool)
    {pub : PublicInput p} {v : PublicInput (1 + p + pad)} (hv : Prefixed pad v pub)
    (z : Witness k) (op : Operand p (2 ^ w)) :
    evalOperand v z (vectorOperand pad offset k unit op) =
      evalOperand pub (fromVector (2 ^ w) offset z) op := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let l : Lane := ⟨i, hi⟩
  rw [show i = l.val from rfl, evalOperand_getLsbD, evalOperand_getLsbD]
  simp only [vectorOperand, evalBitForm_append, evalBitForm_vector offset hv]
  cases unit
  · simp
  · cases hc : op.const.getLsbD l.val
    · simp
    · have unit : (v ⟨0, by omega⟩)[0] = true := by
        rw [← BitVec.getLsbD_eq_getElem]; exact hv.1
      simp [evalBitForm, readBit, unit]

/-- **A vector satisfies the system over it exactly when the witness it holds satisfies the
system.** -/
theorem vectorSystem_satisfies (S : System) {pad : Nat} (offset k : Nat)
    {pub : PublicInput S.publicWords} {v : PublicInput (1 + S.publicWords + pad)}
    (hv : Prefixed pad v pub) (z : Witness k) :
    (vectorSystem S pad offset k).Satisfies v z ↔
      S.Satisfies pub (fromVector (2 ^ S.wordLog) offset z) := by
  unfold System.Satisfies System.GatesHold System.CopiesHold
  simp only [vectorSystem, eval_vectorOperand offset _ hv]

/-! ## A chip system reads no word past its last region -/

theorem le_foldl_max {α : Type} (f : α → Nat) : ∀ (l : List α) (init : Nat),
    init ≤ l.foldl (fun m r => max m (f r)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun m r => max m (f r)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | y :: ys, init => by
    have ih := le_foldl_max f ys (max init (f y))
    refine ⟨by have := ih.1; simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := ih.1; omega
    · exact ih.2 x hx

/-- Every region ends within the words used. -/
theorem wordEnd_le_wordsUsed (C : ChipSystem) (r : Fin C.regions.size) :
    C.regions[r].wordEnd ≤ wordsUsed C := by
  unfold wordsUsed
  rw [← Array.foldl_toList]
  exact (le_foldl_max (fun r : Region => r.wordEnd) C.regions.toList 0).2 _
    (Array.getElem_mem_toList r.isLt)

/-- Witnesses that agree on the words used hold the same in every invocation. -/
theorem _root_.R1CS.ChipSystem.sliceWitness_of_agree (C : ChipSystem) (W₁ W₂ : Witness C.wordLog)
    (h : ∀ u : Fin (2 ^ C.wordLog), u.val < wordsUsed C → W₁ u = W₂ u) :
    C.sliceWitness W₁ = C.sliceWitness W₂ := by
  funext r i u
  refine h _ ?_
  have hend := wordEnd_le_wordsUsed C r
  have hi := Nat.mul_le_mul_right C.regions[r].chip.numWords i.isLt
  have hu : u.val < C.regions[r].chip.numWords := u.isLt
  rw [Nat.succ_mul] at hi
  show C.regions[r].wordBase + i.val * C.regions[r].chip.numWords + u.val < wordsUsed C
  unfold Region.wordEnd at hend
  omega

/-- Witnesses that agree on the words used satisfy a chip system alike. -/
theorem _root_.R1CS.ChipSystem.satisfies_of_agree (C : ChipSystem) (pub : PublicInput C.publicWords)
    (W₁ W₂ : Witness C.wordLog)
    (h : ∀ u : Fin (2 ^ C.wordLog), u.val < wordsUsed C → W₁ u = W₂ u) :
    C.Satisfies pub W₁ → C.Satisfies pub W₂ := by
  rw [C.satisfies_iff, C.satisfies_iff]
  unfold ChipSystem.evalIOCheck ChipSystem.evalPort
  rw [C.sliceWitness_of_agree W₁ W₂ h]
  exact id

/-! ## The exported system -/

/-- **A vector that satisfies the system a chip system is exported as holds a witness that
satisfies the chip system,** from the offset, on the public words a verifier gave. -/
theorem exportedSystem_holds (C : ChipSystem) (forProver : Bool) {pub : PublicInput C.publicWords}
    {v : PublicInput (1 + C.publicWords + exportPad C forProver)}
    (hv : Prefixed (exportPad C forProver) v pub) (z : Witness (exportWordLog C forProver))
    (hz : (exportedSystem C forProver).Satisfies v z) :
    C.toSystem.Satisfies pub (fromVector (2 ^ C.wordLog) (exportOffset C forProver) z) :=
  (vectorSystem_satisfies C.toSystem _ _ hv z).mp hz

theorem offset_past (C : ChipSystem) (forProver : Bool) :
    1 + C.publicWords + exportPad C forProver ≤ exportOffset C forProver := by
  unfold exportOffset
  generalize hL : C.regions.foldl (fun m r => max m r.chip.numWords) 1 = L
  have h1 : 1 ≤ L := by
    rw [← hL, ← Array.foldl_toList]
    exact (le_foldl_max (fun r : Region => r.chip.numWords) C.regions.toList 1).1
  generalize 1 + C.publicWords + exportPad C forProver = N
  show N ≤ L * ((N + L - 1) / L)
  have h2 := Nat.div_add_mod (N + L - 1) L
  have h3 := Nat.mod_lt (N + L - 1) (show 0 < L by omega)
  omega

/-- **A witness that satisfies a chip system is held by a vector that satisfies the system it
is exported as,** on any words a verifier may give: the vector holds the witness's words that
the chip system uses. -/
theorem exportedSystem_lifts (C : ChipSystem) (forProver : Bool) {pub : PublicInput C.publicWords}
    {v : PublicInput (1 + C.publicWords + exportPad C forProver)}
    (hv : Prefixed (exportPad C forProver) v pub) (W : Witness C.wordLog)
    (hW : C.toSystem.Satisfies pub W) :
    ∃ z : Witness (exportWordLog C forProver), (exportedSystem C forProver).Satisfies v z ∧
      (∀ (j : Fin _) (hj : j.val < 2 ^ exportWordLog C forProver), z ⟨j.val, hj⟩ = v j) ∧
      1 + C.publicWords + exportPad C forProver ≤ 2 ^ exportWordLog C forProver ∧
      ∀ u : Fin (2 ^ C.wordLog), u.val < wordsUsed C →
        fromVector (2 ^ C.wordLog) (exportOffset C forProver) z u = W u := by
  let offset := exportOffset C forProver
  have hfit : offset + wordsUsed C ≤ 2 ^ exportWordLog C forProver :=
    Nat.le_trans (le_two_pow_ceilLog2 _)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  let z : Witness (exportWordLog C forProver) := fun i =>
    if h : offset ≤ i.val ∧ i.val - offset < 2 ^ C.wordLog then W ⟨i.val - offset, h.2⟩
    else if h : i.val < 1 + C.publicWords + exportPad C forProver then v ⟨i.val, h⟩ else 0#64
  have past : 1 + C.publicWords + exportPad C forProver ≤ offset := offset_past C forProver
  have agree : ∀ u : Fin (2 ^ C.wordLog), u.val < wordsUsed C →
      fromVector (2 ^ C.wordLog) offset z u = W u := fun u hu => by
    have h1 : offset + u.val < 2 ^ exportWordLog C forProver := by omega
    have h2 : offset + u.val - offset = u.val := by omega
    simp [fromVector, z, h1, h2, u.isLt]
  refine ⟨z, (vectorSystem_satisfies C.toSystem offset _ hv z).mpr ?_, fun j hj => ?_, by omega, agree⟩
  · exact C.satisfies_of_agree pub W _ (fun u hu => (agree u hu).symm) hW
  · have hn : ¬ (offset ≤ j.val ∧ j.val - offset < 2 ^ C.wordLog) := by have := j.isLt; omega
    simp [z, hn]

end Arithmetization
