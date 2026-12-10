import R1CS

/-!
# Proofs, Decidability, & Invariance Lemmas for `R1CS`

All proof machinery for `R1CS` lives here so `lean/R1CS.lean` stays purely
declarative and human-auditable.
-/

namespace R1CS

/-! ## 1. Bit & Operand Evaluation Lemmas -/

@[simp] theorem getLsbD_pack64 (lane : Lane → Bool) (k : Lane) :
    (pack64 lane).getLsbD k.val = lane k := by
  rw [pack64, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [k.isLt]

@[simp] theorem evalOperand_getLsbD {wordLog : Nat} (W : Witness wordLog) (operand : Operand) (k : Lane) :
    (evalOperand W operand).getLsbD k.val = evalBitForm W (operand k) :=
  getLsbD_pack64 _ k

@[simp] theorem evalBitForm_empty {wordLog : Nat} (W : Witness wordLog) :
    evalBitForm W #[] = false := rfl

theorem evalBitForm_append {wordLog : Nat} (W : Witness wordLog) (xs ys : BitForm) :
    evalBitForm W (xs ++ ys) = (evalBitForm W xs ^^ evalBitForm W ys) := by
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append]
  suffices ∀ (l : List BitRef) (b : Bool),
      l.foldl (fun acc ref => acc ^^ W.read ref) b =
        (b ^^ l.foldl (fun acc ref => acc ^^ W.read ref) false) by
    rw [this ys.toList]
  intro l
  induction l with
  | nil => intro b; simp
  | cons r rs ih =>
    intro b
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ W.read r), ih (W.read r), Bool.xor_assoc]

/-! ## 2. Decidability & Unreferenced-Word Invariance -/

instance (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) :
    Decidable (S.PublicHolds pub W) := by
  unfold System.PublicHolds; infer_instance

instance (S : System) (W : Witness S.wordLog) :
    Decidable (S.GatesHold W) := by
  unfold System.GatesHold; infer_instance

instance (S : System) (W : Witness S.wordLog) :
    Decidable (S.CopiesHold W) := by
  unfold System.CopiesHold; infer_instance

instance (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) :
    Decidable (S.Satisfies pub W) := by
  unfold System.Satisfies; infer_instance

/-- Executable satisfaction checker, sound and complete for `System.Satisfies`. -/
def System.check (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) : Bool :=
  decide (S.Satisfies pub W)

@[simp] theorem System.check_eq_true (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) :
    S.check pub W = true ↔ S.Satisfies pub W :=
  decide_eq_true_iff

/-- Whether logical witness word `w` is referenced anywhere in `S` (or in the public prefix).
Unreferenced words may be omitted or repurposed as ZK mask/pad slots by a proof system. -/
def System.UsesWord (S : System) (w : Nat) : Prop :=
  w < S.publicWords ∨
  (∃ (r : Fin S.numGates) (k : Lane) (ref : BitRef),
    (ref ∈ S.a r k ∨ ref ∈ S.b r k ∨ ref ∈ S.c r k) ∧ ref.word = w) ∨
  (∃ (p : Fin S.numCopies) (k : Lane) (ref : BitRef),
    ref ∈ S.d p k ∧ ref.word = w)

private theorem evalBitForm_congr {wordLog : Nat} {W₁ W₂ : Witness wordLog} {f : BitForm}
    (h : ∀ ref ∈ f, W₁.read ref = W₂.read ref) :
    evalBitForm W₁ f = evalBitForm W₂ f := by
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (l : List BitRef) (hl : ∀ ref ∈ l, W₁.read ref = W₂.read ref) (acc : Bool),
      l.foldl (fun a ref => a ^^ W₁.read ref) acc =
        l.foldl (fun a ref => a ^^ W₂.read ref) acc from
    this f.toList (fun ref hr => h ref (Array.mem_def.mpr hr)) false
  intro l hl acc
  induction l generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons, hl r List.mem_cons_self]
    exact ih (fun ref hr => hl ref (List.mem_cons_of_mem _ hr)) _

/-- Satisfaction depends only on witness words that satisfy `S.UsesWord`. -/
theorem System.satisfies_congr (S : System) (pub : PublicInput S.publicWords)
    {W₁ W₂ : Witness S.wordLog}
    (hAgree : ∀ w : Fin S.numWords, S.UsesWord w.val → W₁ w = W₂ w) :
    S.Satisfies pub W₁ ↔ S.Satisfies pub W₂ := by
  have read_eq : ∀ {ref : BitRef},
      (ref.word < S.publicWords ∨
        (∃ r k, ref ∈ S.a r k ∨ ref ∈ S.b r k ∨ ref ∈ S.c r k) ∨
        (∃ p k, ref ∈ S.d p k)) →
      W₁.read ref = W₂.read ref := by
    intro ref hRef
    unfold Witness.read
    split
    · next hlt =>
      have hUse : S.UsesWord ref.word := by
        rcases hRef with hp | ⟨r, k, habc⟩ | ⟨p, k, hcp⟩
        · exact Or.inl hp
        · exact Or.inr (Or.inl ⟨r, k, ref, habc, rfl⟩)
        · exact Or.inr (Or.inr ⟨p, k, ref, hcp, rfl⟩)
      rw [hAgree ⟨ref.word, hlt⟩ hUse]
    · rfl
  have pub_iff : S.PublicHolds pub W₁ ↔ S.PublicHolds pub W₂ := by
    unfold System.PublicHolds
    constructor <;> rintro ⟨hPos, hLe, hUnit, hWords⟩ <;> refine ⟨hPos, hLe, ?_, ?_⟩
    · rwa [← read_eq (Or.inl hPos)]
    · intro i; rw [← hAgree (i.castLE hLe) (Or.inl i.isLt), hWords i]
    · rwa [read_eq (Or.inl hPos)]
    · intro i; rw [hAgree (i.castLE hLe) (Or.inl i.isLt), hWords i]
  have operand_eq_a (r : Fin S.numGates) : evalOperand W₁ (S.a r) = evalOperand W₂ (S.a r) := by
    unfold evalOperand; congr 1; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inr (Or.inl ⟨r, k, Or.inl hr⟩))
  have operand_eq_b (r : Fin S.numGates) : evalOperand W₁ (S.b r) = evalOperand W₂ (S.b r) := by
    unfold evalOperand; congr 1; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inr (Or.inl ⟨r, k, Or.inr (Or.inl hr)⟩))
  have operand_eq_c (r : Fin S.numGates) : evalOperand W₁ (S.c r) = evalOperand W₂ (S.c r) := by
    unfold evalOperand; congr 1; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inr (Or.inl ⟨r, k, Or.inr (Or.inr hr)⟩))
  have operand_eq_d (p : Fin S.numCopies) : evalOperand W₁ (S.d p) = evalOperand W₂ (S.d p) := by
    unfold evalOperand; congr 1; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inr (Or.inr ⟨p, k, hr⟩))
  unfold System.Satisfies System.GatesHold System.CopiesHold
  simp only [pub_iff, operand_eq_a, operand_eq_b, operand_eq_c, operand_eq_d]

end R1CS
