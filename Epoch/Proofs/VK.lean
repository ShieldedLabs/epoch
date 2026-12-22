import Epoch.Check.VK
import Epoch.Proofs.Arithmetization.Chip
import Epoch.Proofs.Arithmetization.Exported

/-!
# A verifying key that passes its check is its circuit's

`VK.check_prefixes`: bytes `VK.check` accepts are a system that accepts exactly the prefixes of
the public inputs the circuit's system accepts. The steps: forms with the same references, up to
order and equal pairs, have the same value (`sameForm_eval`), so two systems that `same` accepts
hold of the same vectors (`same_prefixes`); checks of nothing change nothing
(`padCopies_prefixes`); and the rest is `Circuit.exported_prefixes`.
-/

namespace VK

open R1CS Arithmetization

/-- Word `j` of a vector, zero past its end. -/
def wordAt {n : Nat} (v : Fin n → Word) (j : Nat) : Word := if h : j < n then v ⟨j, h⟩ else 0#64

theorem wordAt_val {n : Nat} (v : Fin n → Word) (j : Fin n) : wordAt v j.val = v j := by
  simp [wordAt]

/-- The bit that the reference of number `k` reads. -/
def bitOf {p w : Nat} (pub : PublicInput p) (W : Witness w) (k : Nat) : Bool :=
  if k % 2 = 0 then (wordAt pub (k / 2 / 64)).getLsbD (k / 2 % 64)
  else (wordAt W (k / 2 / 64)).getLsbD (k / 2 % 64)

theorem bitOf_key {p w : Nat} (pub : PublicInput p) (W : Witness w) (r : BitRef p (2 ^ w)) :
    bitOf pub W (key r) = readBit pub W r := by
  obtain ⟨word, bit⟩ := r
  have hb := bit.isLt
  cases word with
  | pub j =>
    have parity : 2 * (64 * j.val + bit.val) % 2 = 0 := by omega
    have word : 2 * (64 * j.val + bit.val) / 2 / 64 = j.val := by omega
    have lane : 2 * (64 * j.val + bit.val) / 2 % 64 = bit.val := by omega
    simp only [bitOf, key, readBit, parity, word, lane, wordAt_val, ite_true]
  | wit j =>
    have parity : ¬ (2 * (64 * j.val + bit.val) + 1) % 2 = 0 := by omega
    have word : (2 * (64 * j.val + bit.val) + 1) / 2 / 64 = j.val := by omega
    have lane : (2 * (64 * j.val + bit.val) + 1) / 2 % 64 = bit.val := by omega
    simp only [bitOf, key, readBit, parity, word, lane, wordAt_val, ite_false]

theorem foldl_xor {α : Type} (f : α → Bool) (l : List α) (acc : Bool) :
    l.foldl (fun a r => a ^^ f r) acc = (acc ^^ xorList (l.map f)) := by
  induction l generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih]

theorem eval_keys {p w : Nat} (pub : PublicInput p) (W : Witness w) (form : BitForm p (2 ^ w)) :
    evalBitForm pub W form = xorList ((keys form).map (bitOf pub W)) := by
  unfold evalBitForm keys
  rw [← Array.foldl_toList, foldl_xor, List.map_map]
  simp only [Function.comp_def, bitOf_key, Bool.false_xor]

theorem sameForm_eval {x y : List Nat} (h : sameForm x y = true) (bit : Nat → Bool) :
    xorList (x.map bit) = xorList (y.map bit) := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · rw [eq_of_beq h]
  · rw [← xorList_cancelPairs bit x, ← xorList_cancelPairs bit y, eq_of_beq h]

theorem allBelow_iff {n : Nat} {holds : Nat → Bool} (h : allBelow n holds = true) :
    ∀ i < n, holds i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases last : i = n
    · rw [last]; exact h.left
    · exact ih h.right i (by omega)

theorem sameOperand_eval {p w : Nat} {x y : Operand p (2 ^ w)} (h : sameOperand x y = true)
    (pub : PublicInput p) (W : Witness w) : evalOperand pub W x = evalOperand pub W y := by
  simp only [sameOperand, Bool.and_eq_true] at h
  have const := eq_of_beq h.left
  have lanes (k : Lane) : evalBitForm pub W (x.lanes k) = evalBitForm pub W (y.lanes k) := by
    have := allBelow_iff h.right k.val k.isLt
    simp only [k.isLt, dite_true] at this
    rw [eval_keys, eval_keys]
    exact sameForm_eval this _
  unfold evalOperand
  simp only [lanes, const]

theorem sameSide_eval {p w g : Nat} {x y : OperandVector p (2 ^ w) g} (h : sameSide x y = true)
    (pub : PublicInput p) (W : Witness w) (r : Fin g) :
    evalOperand pub W (x r) = evalOperand pub W (y r) := by
  have := allBelow_iff h r.val r.isLt
  simp only [r.isLt, dite_true] at this
  exact sameOperand_eval this pub W

/-- Systems that `same` accepts accept the same public inputs. -/
theorem same_prefixes {S T U : System} (h : same S T = true) (prefixes : T.Prefixes U) :
    S.Prefixes U := by
  obtain ⟨shape, a, b, c, copy⟩ := S
  obtain ⟨shape', a', b', c', copy'⟩ := T
  unfold same at h
  split at h
  · rename_i shapes
    cases shapes
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hcopy⟩ := h
    obtain ⟨pad, words, accepts⟩ := prefixes
    refine ⟨pad, words, fun pub => Iff.trans ?_ (accepts pub)⟩
    unfold System.Accepts System.Satisfies System.GatesHold System.CopiesHold
    simp only [sameSide_eval ha, sameSide_eval hb, sameSide_eval hc, sameSide_eval hcopy]
  · cases h

/-- Checks of nothing change nothing. -/
theorem padCopies_prefixes {S U : System} {copyLog : Nat} (more : S.copyLog ≤ copyLog)
    (prefixes : S.Prefixes U) : (padCopies S copyLog).Prefixes U := by
  obtain ⟨pad, words, accepts⟩ := prefixes
  refine ⟨pad, words, fun pub => Iff.trans ?_ (accepts pub)⟩
  have most : S.numCopies ≤ 2 ^ copyLog := Nat.pow_le_pow_right (by omega) more
  refine exists_congr fun W => and_congr Iff.rfl ⟨fun holds p => ?_, fun holds p => ?_⟩
  · have := holds ⟨p.val, Nat.lt_of_lt_of_le p.isLt most⟩
    simpa [padCopies] using this
  · by_cases own : p.val < S.numCopies
    · simpa [padCopies, own] using holds ⟨p.val, own⟩
    · simp only [padCopies, own, dite_false]
      exact evalOperand_zero _ _

/-- **Bytes that pass the check are a system that accepts the circuit's public inputs**, each as
the prefix the verifier gives, and no others. -/
theorem check_prefixes (circuit : Circuit) (forProver : Bool) (bytes : ByteArray)
    (h : check circuit forProver bytes = true) :
    ∃ S, readSystem bytes = some S ∧ S.Prefixes circuit.flat := by
  unfold check at h
  split at h
  · rename_i S read
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨S, read, same_prefixes h.right
      (padCopies_prefixes h.left (circuit.exported_prefixes forProver))⟩
  · cases h

/-- **Bytes that pass the check as the key of a circuit for `Spec` are a circuit for `Spec`,**
over one vector: the system `readSystem` reads of them accepts, between the unit and the
padding, exactly the encodings of the statements that have a witness meeting `Spec`. -/
theorem check_decides {Stmt SemWit : Type} {publicWords : Nat} (circuit : Circuit)
    (forProver : Bool) (bytes : ByteArray) (encodePublic : Stmt → PublicInput publicWords)
    (Spec : Stmt → SemWit → Prop) (h : check circuit forProver bytes = true)
    (decides : circuit.flat.Decides encodePublic Spec) :
    ∃ S, readSystem bytes = some S ∧ S.DecidesAsPrefix encodePublic Spec := by
  obtain ⟨S, read, pad, words, prefixes⟩ := check_prefixes circuit forProver bytes h
  obtain ⟨rfl, accepts⟩ := decides
  exact ⟨S, read, pad, words, fun pub => (prefixes pub).trans (accepts pub)⟩

end VK
