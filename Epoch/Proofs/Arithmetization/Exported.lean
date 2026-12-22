import Epoch.Proofs.Arithmetization.Compiled
import Epoch.Proofs.R1CS

/-!
# The exported system accepts what the compiled system accepts

`Circuit.exported_prefixes`: the system over one vector that the exporter writes, with the
unit and the public words as the verifier's prefix, accepts a public input's prefix exactly
when the circuit's system accepts the public input. The steps:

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

theorem prefixOf_zero {p : Nat} (pad : Nat) (pub : PublicInput p) (h : 0 < 1 + p + pad) :
    prefixOf pad pub ⟨0, h⟩ = 1#64 := by simp [prefixOf]

theorem prefixOf_succ {p : Nat} (pad : Nat) (pub : PublicInput p) (j : Fin p)
    (h : 1 + j.val < 1 + p + pad) : prefixOf pad pub ⟨1 + j.val, h⟩ = pub j := by
  have hj := j.isLt
  simp [prefixOf, show 1 + j.val - 1 = j.val by omega, hj]

/-- A reference over the vector reads what the system's reference reads; one the vector does
not have reads zero. -/
theorem readBit_vectorRef {p w k : Nat} (pad offset : Nat) (pub : PublicInput p)
    (z : Witness k) (ref : BitRef p (2 ^ w)) :
    ((vectorRef pad offset k ref).elim false (readBit (prefixOf pad pub) z)) =
      readBit pub (fromVector (2 ^ w) offset z) ref := by
  obtain ⟨word, bit⟩ := ref
  cases word with
  | pub j => simp [vectorRef, readBit, prefixOf_succ]
  | wit u =>
    by_cases h : offset + u.val < 2 ^ k
    · simp [vectorRef, readBit, fromVector, h]
    · simp [vectorRef, readBit, fromVector, h]

/-- A form over the vector has the value of the system's form. -/
theorem evalBitForm_vector {p w k : Nat} (pad offset : Nat) (pub : PublicInput p)
    (z : Witness k) (f : BitForm p (2 ^ w)) :
    evalBitForm (prefixOf pad pub) z (f.filterMap (vectorRef pad offset k)) =
      evalBitForm pub (fromVector (2 ^ w) offset z) f := by
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filterMap]
  generalize f.toList = l
  generalize false = acc
  induction l generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filterMap_cons, List.foldl_cons, ← readBit_vectorRef pad offset pub z r]
    cases hr : vectorRef pad offset k r with
    | none => simpa using ih acc
    | some r' => simpa using ih _

/-- An operand over the vector has the value of the system's operand. -/
theorem eval_vectorOperand {p w k : Nat} (pad offset : Nat) (unit : Bool)
    (pub : PublicInput p) (z : Witness k) (op : Operand p (2 ^ w)) :
    evalOperand (prefixOf pad pub) z (vectorOperand pad offset k unit op) =
      evalOperand pub (fromVector (2 ^ w) offset z) op := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let l : Lane := ⟨i, hi⟩
  rw [show i = l.val from rfl, evalOperand_getLsbD, evalOperand_getLsbD]
  simp only [vectorOperand, evalBitForm_append, evalBitForm_vector]
  cases unit
  · simp
  · cases hc : op.const.getLsbD l.val
    · simp
    · simp [evalBitForm, readBit, prefixOf_zero]

/-- **A vector satisfies the system over it exactly when the witness it holds satisfies the
system.** -/
theorem vectorSystem_satisfies (S : System) (pad offset k : Nat)
    (pub : PublicInput S.publicWords) (z : Witness k) :
    (vectorSystem S pad offset k).Satisfies (prefixOf pad pub) z ↔
      S.Satisfies pub (fromVector (2 ^ S.wordLog) offset z) := by
  unfold System.Satisfies System.GatesHold System.CopiesHold
  simp only [vectorSystem, eval_vectorOperand]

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

/-- Witnesses that agree on the words used satisfy a chip system alike. -/
theorem _root_.R1CS.ChipSystem.satisfies_of_agree (C : ChipSystem) (pub : PublicInput C.publicWords)
    (W₁ W₂ : Witness C.wordLog)
    (h : ∀ u : Fin (2 ^ C.wordLog), u.val < wordsUsed C → W₁ u = W₂ u) :
    C.Satisfies pub W₁ → C.Satisfies pub W₂ := by
  have hs : C.sliceWitness W₁ = C.sliceWitness W₂ := by
    funext r i u
    refine h _ ?_
    have hend := wordEnd_le_wordsUsed C r
    have hi := Nat.mul_le_mul_right C.regions[r].chip.numWords i.isLt
    have hu : u.val < C.regions[r].chip.numWords := u.isLt
    rw [Nat.succ_mul] at hi
    show C.regions[r].wordBase + i.val * C.regions[r].chip.numWords + u.val < wordsUsed C
    unfold Region.wordEnd at hend
    omega
  rw [C.satisfies_iff, C.satisfies_iff]
  unfold ChipSystem.evalIOCheck ChipSystem.evalPort
  rw [hs]
  exact id

/-! ## The exported system -/

/-- **The system a chip system is exported as accepts a public input's prefix exactly when the
chip system accepts the public input.** -/
theorem exportedSystem_prefixes (C : ChipSystem) (forProver : Bool) :
    (exportedSystem C forProver).Prefixes C.toSystem := by
  refine ⟨exportPad C forProver, rfl, fun pub => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, (vectorSystem_satisfies C.toSystem _ _ _ pub z).mp hz⟩
  · rintro ⟨W, hW⟩
    let offset := exportOffset C forProver
    have hfit : offset + wordsUsed C ≤ 2 ^ exportWordLog C forProver :=
      Nat.le_trans (le_two_pow_ceilLog2 _)
        (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    let z : Witness (exportWordLog C forProver) := fun i =>
      if h : offset ≤ i.val ∧ i.val - offset < 2 ^ C.wordLog then W ⟨i.val - offset, h.2⟩
      else 0#64
    refine ⟨z, (vectorSystem_satisfies C.toSystem _ offset _ pub z).mpr ?_⟩
    refine C.satisfies_of_agree pub W _ (fun u hu => ?_) hW
    have h1 : offset + u.val < 2 ^ exportWordLog C forProver := by omega
    have h2 : offset + u.val - offset = u.val := by omega
    simp [fromVector, z, h1, h2, u.isLt]
    rfl

/-- **The system a circuit is exported as accepts a public input's prefix exactly when the
circuit's system accepts the public input.** -/
theorem Circuit.exported_prefixes (circuit : Circuit) (forProver : Bool) :
    (circuit.exported forProver).Prefixes circuit.flat := by
  rw [circuit.exported_eq, circuit.flat_eq]
  exact exportedSystem_prefixes circuit.compiled forProver

end Arithmetization
