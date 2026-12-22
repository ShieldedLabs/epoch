import Epoch.R1CS.Chips

/-!
# Proofs, Decidability, & Invariance Lemmas for `R1CS`
-/

namespace R1CS

/-! ## 1. Bit & Operand Evaluation Lemmas -/

@[simp] theorem getLsbD_pack64 (lane : Lane → Bool) (k : Lane) :
    (pack64 lane).getLsbD k.val = lane k := by
  rw [pack64, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [k.isLt]

@[simp] theorem evalOperand_getLsbD {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (operand : Operand pubWords (2 ^ wordLog)) (k : Lane) :
    (evalOperand pub W operand).getLsbD k.val =
      (evalBitForm pub W (operand.lanes k) ^^ operand.const.getLsbD k.val) := by
  unfold evalOperand
  rw [BitVec.getLsbD_xor, getLsbD_pack64]

@[simp] theorem evalLocalOperand_getLsbD {numWords : Nat}
    (words : Fin numWords → Word) (op : LocalOperand numWords) (k : Lane) :
    (evalLocalOperand words op).getLsbD k.val =
      ((op.lanes k).foldl (fun acc r => acc ^^ (words r.word).getLsbD r.bit.val) false ^^
        op.const.getLsbD k.val) := by
  unfold evalLocalOperand
  rw [BitVec.getLsbD_xor, getLsbD_pack64]

@[simp] theorem evalLocalOperand_zero {numWords : Nat} (words : Fin numWords → Word) :
    evalLocalOperand words LocalOperand.zero = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let k : Lane := ⟨i, hi⟩
  rw [show i = k.val from rfl, evalLocalOperand_getLsbD]
  simp [LocalOperand.zero]

@[simp] theorem evalLocalOperand_ofWord {numWords : Nat}
    (words : Fin numWords → Word) (u : Fin numWords) :
    evalLocalOperand words (LocalOperand.ofWord u) = words u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let k : Lane := ⟨i, hi⟩
  rw [show i = k.val from rfl, evalLocalOperand_getLsbD]
  simp [LocalOperand.ofWord]

@[simp] theorem evalBitForm_empty {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog) :
    evalBitForm pub W #[] = false := rfl

theorem evalBitForm_append {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (xs ys : BitForm pubWords (2 ^ wordLog)) :
    evalBitForm pub W (xs ++ ys) = (evalBitForm pub W xs ^^ evalBitForm pub W ys) := by
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append]
  suffices ∀ (l : List (BitRef pubWords (2 ^ wordLog))) (b : Bool),
      l.foldl (fun acc ref => acc ^^ readBit pub W ref) b =
        (b ^^ l.foldl (fun acc ref => acc ^^ readBit pub W ref) false) by
    rw [this ys.toList]
  intro l
  induction l with
  | nil => intro b; simp
  | cons r rs ih =>
    intro b
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ readBit pub W r), ih (readBit pub W r), Bool.xor_assoc]

@[simp] theorem evalOperand_zero {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog) :
    evalOperand pub W Operand.zero = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let k : Lane := ⟨i, hi⟩
  rw [show i = k.val from rfl, evalOperand_getLsbD]
  simp [Operand.zero]

@[simp] theorem evalOperand_xor {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (x y : Operand pubWords (2 ^ wordLog)) :
    evalOperand pub W (Operand.xor x y) = (evalOperand pub W x ^^^ evalOperand pub W y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let k : Lane := ⟨i, hi⟩
  change (evalOperand pub W (Operand.xor x y)).getLsbD k.val =
    (evalOperand pub W x ^^^ evalOperand pub W y).getLsbD k.val
  simp only [BitVec.getLsbD_xor, evalOperand_getLsbD, Operand.xor, evalBitForm_append]
  cases evalBitForm pub W (x.lanes k) <;>
    cases evalBitForm pub W (y.lanes k) <;>
    cases x.const.getLsbD k.val <;>
    cases y.const.getLsbD k.val <;> rfl

/-! ## 2. Decidability & Unreferenced-Word Invariance -/

instance (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) :
    Decidable (S.GatesHold pub W) := by
  unfold System.GatesHold; infer_instance

instance (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) :
    Decidable (S.CopiesHold pub W) := by
  unfold System.CopiesHold; infer_instance

instance (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) :
    Decidable (S.Satisfies pub W) := by
  unfold System.Satisfies; infer_instance

instance (chip : Chip) (w : Witness chip.wordLog) :
    Decidable (chip.GatesHold w) := by
  unfold Chip.GatesHold; infer_instance

/-- Executable satisfaction checker, sound and complete for `System.Satisfies`. -/
def System.check (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) : Bool :=
  decide (S.Satisfies pub W)

@[simp] theorem System.check_eq_true (S : System) (pub : PublicInput S.publicWords) (W : Witness S.wordLog) :
    S.check pub W = true ↔ S.Satisfies pub W :=
  decide_eq_true_iff

/-- Whether private witness word `w` is referenced anywhere in `S`.
Unreferenced private words may be omitted or repurposed as ZK mask/pad slots by a proof system. -/
def System.UsesWitWord (S : System) (w : Fin S.numWords) : Prop :=
  (∃ (r : Fin S.numGates) (k : Lane) (ref : BitRef S.publicWords S.numWords),
    (ref ∈ (S.a r).lanes k ∨ ref ∈ (S.b r).lanes k ∨ ref ∈ (S.c r).lanes k) ∧
    ref.word = .wit w) ∨
  (∃ (p : Fin S.numCopies) (k : Lane) (ref : BitRef S.publicWords S.numWords),
    ref ∈ (S.copy p).lanes k ∧ ref.word = .wit w)

private theorem evalBitForm_congr {pubWords wordLog : Nat}
    {pub : PublicInput pubWords} {W₁ W₂ : Witness wordLog}
    {f : BitForm pubWords (2 ^ wordLog)}
    (h : ∀ ref ∈ f, readBit pub W₁ ref = readBit pub W₂ ref) :
    evalBitForm pub W₁ f = evalBitForm pub W₂ f := by
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (l : List (BitRef pubWords (2 ^ wordLog)))
      (hl : ∀ ref ∈ l, readBit pub W₁ ref = readBit pub W₂ ref) (acc : Bool),
      l.foldl (fun a ref => a ^^ readBit pub W₁ ref) acc =
        l.foldl (fun a ref => a ^^ readBit pub W₂ ref) acc from
    this f.toList (fun ref hr => h ref (Array.mem_def.mpr hr)) false
  intro l hl acc
  induction l generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons, hl r List.mem_cons_self]
    exact ih (fun ref hr => hl ref (List.mem_cons_of_mem _ hr)) _

/-- Satisfaction depends only on private witness words that satisfy `S.UsesWitWord`. -/
theorem System.satisfies_congr (S : System) (pub : PublicInput S.publicWords)
    {W₁ W₂ : Witness S.wordLog}
    (hAgree : ∀ w : Fin S.numWords, S.UsesWitWord w → W₁ w = W₂ w) :
    S.Satisfies pub W₁ ↔ S.Satisfies pub W₂ := by
  have read_eq : ∀ {ref : BitRef S.publicWords S.numWords},
      ((∃ r k, ref ∈ (S.a r).lanes k ∨ ref ∈ (S.b r).lanes k ∨ ref ∈ (S.c r).lanes k) ∨
        (∃ p k, ref ∈ (S.copy p).lanes k)) →
      readBit pub W₁ ref = readBit pub W₂ ref := by
    intro ref hRef
    unfold readBit
    cases hw : ref.word with
    | pub i => rfl
    | wit w =>
      dsimp only
      have hUse : S.UsesWitWord w := by
        rcases hRef with ⟨r, k, habc⟩ | ⟨p, k, hcp⟩
        · exact Or.inl ⟨r, k, ref, habc, hw⟩
        · exact Or.inr ⟨p, k, ref, hcp, hw⟩
      rw [hAgree w hUse]
  have operand_eq_a (r : Fin S.numGates) : evalOperand pub W₁ (S.a r) = evalOperand pub W₂ (S.a r) := by
    unfold evalOperand; congr 2; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inl ⟨r, k, Or.inl hr⟩)
  have operand_eq_b (r : Fin S.numGates) : evalOperand pub W₁ (S.b r) = evalOperand pub W₂ (S.b r) := by
    unfold evalOperand; congr 2; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inl ⟨r, k, Or.inr (Or.inl hr)⟩)
  have operand_eq_c (r : Fin S.numGates) : evalOperand pub W₁ (S.c r) = evalOperand pub W₂ (S.c r) := by
    unfold evalOperand; congr 2; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inl ⟨r, k, Or.inr (Or.inr hr)⟩)
  have operand_eq_copy (p : Fin S.numCopies) : evalOperand pub W₁ (S.copy p) = evalOperand pub W₂ (S.copy p) := by
    unfold evalOperand; congr 2; funext k
    exact evalBitForm_congr fun ref hr => read_eq (Or.inr ⟨p, k, hr⟩)
  unfold System.Satisfies System.GatesHold System.CopiesHold
  simp only [operand_eq_a, operand_eq_b, operand_eq_c, operand_eq_copy]

/-! ## 3. Two-Way Equivalence Between `ChipSystem` and Encapsulated Chip / I/O Satisfaction -/

/-- Local witness slice of invocation `i` in region `r`. -/
def ChipSystem.sliceWitness (C : ChipSystem) (W : Witness C.wordLog)
    (r : Fin C.regions.size) (i : Fin C.regions[r].invocations) :
    Witness C.regions[r].chip.wordLog :=
  C.regions[r].sliceWitness W i (C.regionsFit _ (Array.getElem_mem_toList r.isLt))

/-- Value of a placed `ChipIORef` evaluated on its invocation's local witness slice. -/
def ChipSystem.evalPort (C : ChipSystem) (W : Witness C.wordLog)
    (ref : ChipIORef C.regions) : Word :=
  evalLocalOperand (C.sliceWitness W ref.region ref.inv)
    (C.regions[ref.region].chip.io ref.port)

/-- Semantic evaluation of an `IOCheck`: XOR of its referenced chip I/O ports and `pub`. -/
def ChipSystem.evalIOCheck (C : ChipSystem)
    (pub : PublicInput C.publicWords) (W : Witness C.wordLog)
    (check : IOCheck C.publicWords C.regions) : Word :=
  check.chipPorts.foldl (fun acc ref => acc ^^^ C.evalPort W ref) (evalLocalOperand pub check.pub)

theorem evalOperand_toPublic {pubWords wordLog : Nat}
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (op : LocalOperand pubWords) :
    evalOperand pub W op.toPublic = evalLocalOperand pub op := by
  unfold evalOperand evalLocalOperand LocalOperand.toPublic
  congr 2
  funext k
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  suffices ∀ (l : List (LocalBitRef pubWords)) (b : Bool),
      (l.map fun ref =>
          ({ word := .pub ref.word, bit := ref.bit } :
            BitRef pubWords (2 ^ wordLog))).foldl
        (fun acc ref => acc ^^ readBit pub W ref) b =
      l.foldl (fun acc r => acc ^^ (pub r.word).getLsbD r.bit.val) b from
    this (op.lanes k).toList false
  intro l
  induction l with
  | nil => intro b; rfl
  | cons _ _ ih =>
    intro b
    simp only [List.map_cons, List.foldl_cons, readBit]
    exact ih _

theorem Region.eval_placeOperand {pubWords wordLog : Nat} (reg : Region)
    (pub : PublicInput pubWords) (W : Witness wordLog)
    (i : Fin reg.invocations) (fits : reg.FitsWitness wordLog)
    (op : LocalOperand reg.chip.numWords) :
    evalOperand pub W (reg.placeOperand i fits op) =
      evalLocalOperand (reg.sliceWitness W i fits) op := by
  unfold evalOperand evalLocalOperand Region.placeOperand
  congr 2
  funext k
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  suffices ∀ (l : List (LocalBitRef reg.chip.numWords)) (b : Bool),
      (l.map fun ref =>
          ({ word := .wit (reg.wordIndex i fits ref.word), bit := ref.bit } :
            BitRef pubWords (2 ^ wordLog))).foldl
        (fun acc ref => acc ^^ readBit pub W ref) b =
      l.foldl (fun acc r => acc ^^ ((reg.sliceWitness W i fits) r.word).getLsbD r.bit.val) b from
    this (op.lanes k).toList false
  intro l
  induction l with
  | nil => intro b; rfl
  | cons _ _ ih =>
    intro b
    simp only [List.map_cons, List.foldl_cons, readBit, Region.sliceWitness]
    exact ih _

theorem ChipSystem.eval_ioCheckOperand (C : ChipSystem)
    (pub : PublicInput C.publicWords) (W : Witness C.wordLog)
    (check : IOCheck C.publicWords C.regions) :
    evalOperand pub W (C.ioCheckOperand check) = C.evalIOCheck pub W check := by
  unfold ChipSystem.ioCheckOperand ChipSystem.evalIOCheck
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (l : List (ChipIORef C.regions)) (accOp : Operand C.publicWords C.numWords),
      evalOperand pub W
        (l.foldl
          (fun acc ref =>
            let reg := C.regions[ref.region]
            let fits := C.regionsFit reg (Array.getElem_mem_toList ref.region.isLt)
            Operand.xor acc (reg.placeOperand ref.inv fits (reg.chip.io ref.port)))
          accOp) =
      l.foldl (fun acc ref => acc ^^^ C.evalPort W ref) (evalOperand pub W accOp) by
    rw [this check.chipPorts.toList check.pub.toPublic, evalOperand_toPublic]
  intro l
  induction l with
  | nil => intro accOp; rfl
  | cons ref rs ih =>
    intro accOp
    simp only [List.foldl_cons, ih, evalOperand_xor, Region.eval_placeOperand]
    rfl

private theorem findSome?_eq_of_pairwise {α β : Type} {R : α → α → Prop} {f : α → Option β}
    {xs : List α} (hpw : xs.Pairwise R)
    (hDisj : ∀ a b, R a b → ∀ va vb, f a = some va → f b = some vb → False)
    {x : α} {v : β} (hx : x ∈ xs) (hv : f x = some v) :
    xs.findSome? f = some v := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hHead, hTail⟩
    rcases List.mem_cons.mp hx with rfl | hMem
    · simp [List.findSome?, hv]
    · simp only [List.findSome?]
      cases ha : f a with
      | none => exact ih hTail hMem
      | some va => exact False.elim (hDisj a x (hHead x hMem) va v ha hv)

private theorem exists_of_findSome?_eq_some {α β : Type} {f : α → Option β}
    {xs : List α} {v : β} (h : xs.findSome? f = some v) :
    ∃ x ∈ xs, f x = some v := by
  induction xs with
  | nil => simp [List.findSome?] at h
  | cons a rest ih =>
    simp only [List.findSome?] at h
    cases ha : f a with
    | some va =>
      rw [ha] at h
      injection h with hEq
      exact ⟨a, List.mem_cons_self, by rw [ha, hEq]⟩
    | none =>
      rw [ha] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem operandAt?_bounds {pubWords wordLog : Nat} {reg : Region}
    {fits : reg.FitsWitness wordLog} {s : Side} {r : Nat}
    {op : Operand pubWords (2 ^ wordLog)}
    (h : reg.operandAt? fits s r = some op) :
    reg.gateBase ≤ r ∧ r < reg.gateEnd := by
  unfold Region.operandAt? at h
  split at h
  · next hLow =>
    dsimp only at h
    split at h
    · next hi =>
      have hPos : 0 < reg.chip.numGates := Nat.two_pow_pos reg.chip.gateLog
      have hSubLt : r - reg.gateBase < reg.invocations * reg.chip.numGates :=
        (Nat.div_lt_iff_lt_mul hPos).mp hi
      unfold Region.gateEnd
      exact ⟨hLow, by omega⟩
    · cases h
  · cases h

private theorem operandAt?_at_invocation {pubWords wordLog : Nat} (reg : Region)
    (fits : reg.FitsWitness wordLog) (s : Side)
    (i : Fin reg.invocations) (g : Fin reg.chip.numGates) :
    reg.operandAt? (pubWords := pubWords) fits s
      (reg.gateBase + i.val * reg.chip.numGates + g.val) =
      some (reg.placeOperand i fits (reg.chip.operand s g)) := by
  have hPos : 0 < reg.chip.numGates := Nat.two_pow_pos reg.chip.gateLog
  let rNat := reg.gateBase + i.val * reg.chip.numGates + g.val
  have hLow : reg.gateBase ≤ rNat := by dsimp [rNat]; omega
  have hSub : rNat - reg.gateBase = g.val + reg.chip.numGates * i.val := by
    dsimp [rNat]; rw [Nat.mul_comm i.val reg.chip.numGates]; omega
  have hDiv : (rNat - reg.gateBase) / reg.chip.numGates = i.val := by
    rw [hSub, Nat.add_mul_div_left _ _ hPos, Nat.div_eq_of_lt g.isLt, Nat.zero_add]
  have hFin : Fin.ofNat reg.chip.numGates (rNat - reg.gateBase) = g := by
    apply Fin.ext
    change (rNat - reg.gateBase) % reg.chip.numGates = g.val
    rw [hSub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g.isLt]
  unfold Region.operandAt?
  rw [ite_eq_left hLow]
  dsimp only
  have hi : (rNat - reg.gateBase) / reg.chip.numGates < reg.invocations := by
    rw [hDiv]; exact i.isLt
  rw [dite_eq_left hi]
  have hIdxEq : (⟨(rNat - reg.gateBase) / reg.chip.numGates, hi⟩ : Fin reg.invocations) = i := by
    ext; exact hDiv
  rw [hIdxEq, hFin]

private theorem gateOperand_at_invocation (C : ChipSystem) (s : Side)
    {reg : Region} (hreg : reg ∈ C.regions.toList)
    (i : Fin reg.invocations) (g : Fin reg.chip.numGates) :
    let rNat := reg.gateBase + i.val * reg.chip.numGates + g.val
    have hLt : rNat < C.numGates := by
      have hFit := C.gatesFit reg hreg
      have : (i.val + 1) * reg.chip.numGates ≤ reg.invocations * reg.chip.numGates :=
        Nat.mul_le_mul_right _ i.isLt
      have : i.val * reg.chip.numGates + g.val < (i.val + 1) * reg.chip.numGates := by
        rw [Nat.add_mul, Nat.one_mul]; have := g.isLt; omega
      unfold Region.gateEnd at hFit; dsimp [rNat]; omega
    C.gateOperand s ⟨rNat, hLt⟩ =
      reg.placeOperand i (C.regionsFit reg hreg) (reg.chip.operand s g) := by
  intro rNat hLt
  unfold ChipSystem.gateOperand
  have hPwAttach : C.regions.toList.attach.Pairwise
      (fun a b => DisjointIntervals a.val.gateBase a.val.gateEnd b.val.gateBase b.val.gateEnd) :=
    (@List.pairwise_map _ _ Subtype.val
      (fun r₁ r₂ => DisjointIntervals r₁.gateBase r₁.gateEnd r₂.gateBase r₂.gateEnd)
      C.regions.toList.attach).mp (by simpa using C.gatesDisjoint)
  let f : { r // r ∈ C.regions.toList } → Option (Operand C.publicWords C.numWords) :=
    fun ⟨r, hmem⟩ => r.operandAt? (C.regionsFit r hmem) s rNat
  have hFound := findSome?_eq_of_pairwise (f := f) hPwAttach
    (fun a b hDisj _ _ ha hb => by
      rcases a with ⟨ra, hra⟩; rcases b with ⟨rb, hrb⟩
      dsimp only at hDisj
      obtain ⟨ha1, ha2⟩ := operandAt?_bounds ha
      obtain ⟨hb1, hb2⟩ := operandAt?_bounds hb
      rcases hDisj with h1 | h2 <;> omega)
    (List.mem_attach C.regions.toList ⟨reg, hreg⟩)
    (operandAt?_at_invocation reg (C.regionsFit reg hreg) s i g)
  dsimp only at hFound ⊢
  rw [hFound]
  rfl

/-- When a `ChipSystem` satisfies global R1CS, every invocation of every region
satisfies its chip's local gates on its witness slice. -/
theorem ChipSystem.chipGatesHold_of_satisfies (C : ChipSystem)
    {pub : PublicInput C.publicWords} {W : Witness C.wordLog}
    (hSat : C.Satisfies pub W)
    (r : Fin C.regions.size) (i : Fin C.regions[r].invocations) :
    C.regions[r].chip.GatesHold (C.sliceWitness W r i) := by
  intro g
  let reg := C.regions[r]
  have hreg : reg ∈ C.regions.toList := Array.getElem_mem_toList r.isLt
  let rNat := reg.gateBase + i.val * reg.chip.numGates + g.val
  have hLt : rNat < C.numGates := by
    have hFit := C.gatesFit reg hreg
    have : (i.val + 1) * reg.chip.numGates ≤ reg.invocations * reg.chip.numGates :=
      Nat.mul_le_mul_right _ i.isLt
    have : i.val * reg.chip.numGates + g.val < (i.val + 1) * reg.chip.numGates := by
      rw [Nat.add_mul, Nat.one_mul]; have : g.val < reg.chip.numGates := g.isLt; omega
    unfold Region.gateEnd at hFit; dsimp [rNat]; omega
  have hEq := hSat.1 ⟨rNat, hLt⟩
  change evalOperand pub W (C.gateOperand .a ⟨rNat, hLt⟩) &&&
         evalOperand pub W (C.gateOperand .b ⟨rNat, hLt⟩) =
         evalOperand pub W (C.gateOperand .c ⟨rNat, hLt⟩) at hEq
  rw [gateOperand_at_invocation C .a hreg i g,
      gateOperand_at_invocation C .b hreg i g,
      gateOperand_at_invocation C .c hreg i g,
      Region.eval_placeOperand, Region.eval_placeOperand, Region.eval_placeOperand] at hEq
  exact hEq

/-- Full two-way characterization of `ChipSystem.Satisfies`: a `ChipSystem` is satisfied
if and only if every invocation of every region satisfies its chip's local gates and
every `IOCheck` in `ioChecks` evaluates to `0#64` on the chips' declared `io` ports and `pub`. -/
theorem ChipSystem.satisfies_iff (C : ChipSystem)
    (pub : PublicInput C.publicWords) (W : Witness C.wordLog) :
    C.Satisfies pub W ↔
      (∀ (r : Fin C.regions.size) (i : Fin C.regions[r].invocations),
        C.regions[r].chip.GatesHold (C.sliceWitness W r i)) ∧
      (∀ check ∈ C.ioChecks.toList, C.evalIOCheck pub W check = 0#64) := by
  constructor
  · intro hSat
    refine ⟨fun r i => C.chipGatesHold_of_satisfies hSat r i, ?_⟩
    intro check hCheck
    obtain ⟨idx, hIdxLt, rfl⟩ := List.getElem_of_mem hCheck
    have hIdxLtArr : idx < C.ioChecks.size := by simpa using hIdxLt
    have hCopyLt : idx < C.numCopies := Nat.lt_of_lt_of_le hIdxLtArr C.ioChecksFit
    have hCopy := hSat.2 ⟨idx, hCopyLt⟩
    change evalOperand pub W ((C.ioChecks[idx]?.map C.ioCheckOperand).getD Operand.zero) = 0#64 at hCopy
    rw [getElem?_pos C.ioChecks idx hIdxLtArr] at hCopy
    simpa [ChipSystem.eval_ioCheckOperand] using hCopy
  · rintro ⟨hChips, hCopies⟩
    constructor
    · intro r
      by_cases hOwn : ∃ x ∈ C.regions.toList.attach,
          (x.val.operandAt? (pubWords := C.publicWords) (C.regionsFit x.val x.property) .a r.val).isSome
      · obtain ⟨⟨reg, hreg⟩, _, hSome⟩ := hOwn
        obtain ⟨opA, hopA⟩ := Option.isSome_iff_exists.mp hSome
        obtain ⟨hLow, hHigh⟩ := operandAt?_bounds hopA
        dsimp only at hLow hHigh
        obtain ⟨rIdx, hIdxLt, hRegEq⟩ := List.getElem_of_mem hreg
        have hIdxLtArr : rIdx < C.regions.size := by simpa using hIdxLt
        let rFin : Fin C.regions.size := ⟨rIdx, hIdxLtArr⟩
        have hRegFin : C.regions[rFin] = reg := by
          rw [← hRegEq, Array.getElem_toList]
          rfl
        subst hRegFin
        let reg0 := C.regions[rFin]
        change reg0.gateBase ≤ r.val at hLow
        change r.val < reg0.gateEnd at hHigh
        have hPos : 0 < reg0.chip.numGates := Nat.two_pow_pos reg0.chip.gateLog
        let rel := r.val - reg0.gateBase
        have hRelLt : rel < reg0.invocations * reg0.chip.numGates := by
          change reg0.gateBase + reg0.invocations * reg0.chip.numGates > r.val at hHigh
          dsimp [rel]; omega
        let i : Fin reg0.invocations :=
          ⟨rel / reg0.chip.numGates, (Nat.div_lt_iff_lt_mul hPos).mpr hRelLt⟩
        let g : Fin reg0.chip.numGates :=
          ⟨rel % reg0.chip.numGates, Nat.mod_lt _ hPos⟩
        have hrEq : reg0.gateBase + i.val * reg0.chip.numGates + g.val = r.val := by
          have hDivMod := Nat.div_add_mod rel reg0.chip.numGates
          change reg0.chip.numGates * (rel / reg0.chip.numGates) + rel % reg0.chip.numGates = rel at hDivMod
          change reg0.gateBase + (rel / reg0.chip.numGates) * reg0.chip.numGates + rel % reg0.chip.numGates = r.val
          rw [Nat.mul_comm] at hDivMod
          dsimp [rel] at hDivMod ⊢
          omega
        have hrFin :
            (⟨reg0.gateBase + i.val * reg0.chip.numGates + g.val,
              by rw [hrEq]; exact r.isLt⟩ : Fin C.numGates) = r := by ext; exact hrEq
        rw [← hrFin]
        change evalOperand pub W (C.gateOperand .a _) &&&
               evalOperand pub W (C.gateOperand .b _) =
               evalOperand pub W (C.gateOperand .c _)
        rw [gateOperand_at_invocation C .a hreg i g,
            gateOperand_at_invocation C .b hreg i g,
            gateOperand_at_invocation C .c hreg i g,
            Region.eval_placeOperand, Region.eval_placeOperand, Region.eval_placeOperand]
        exact hChips rFin i g
      · have hNone (s : Side) :
            (C.regions.toList.attach.findSome? fun ⟨reg, hmem⟩ =>
              reg.operandAt? (pubWords := C.publicWords) (C.regionsFit reg hmem) s r.val) = none := by
          apply Classical.byContradiction
          intro hNe
          obtain ⟨op, hop⟩ := Option.ne_none_iff_exists'.mp hNe
          obtain ⟨x, hxMem, hfx⟩ := exists_of_findSome?_eq_some hop
          obtain ⟨hLow, hHigh⟩ := operandAt?_bounds hfx
          apply hOwn
          refine ⟨x, hxMem, ?_⟩
          unfold Region.operandAt?
          rw [ite_eq_left hLow]
          dsimp only
          have hPos : 0 < x.val.chip.numGates := Nat.two_pow_pos x.val.chip.gateLog
          have hi : (r.val - x.val.gateBase) / x.val.chip.numGates < x.val.invocations :=
            (Nat.div_lt_iff_lt_mul hPos).mpr (by unfold Region.gateEnd at hHigh; omega)
          rw [dite_eq_left hi]
          rfl
        change evalOperand pub W (C.gateOperand .a r) &&&
               evalOperand pub W (C.gateOperand .b r) =
               evalOperand pub W (C.gateOperand .c r)
        unfold ChipSystem.gateOperand
        rw [hNone .a, hNone .b, hNone .c]
        simp
    · intro p
      change evalOperand pub W ((C.ioChecks[p.val]?.map C.ioCheckOperand).getD Operand.zero) = 0#64
      by_cases hp : p.val < C.ioChecks.size
      · rw [getElem?_pos C.ioChecks p.val hp]
        dsimp only [Option.map, Option.getD]
        rw [ChipSystem.eval_ioCheckOperand]
        exact hCopies C.ioChecks[p.val] (Array.getElem_mem_toList hp)
      · rw [getElem?_neg C.ioChecks p.val hp]
        simp

/-- Two-port wire equality corollary (`caller == callee`). -/
theorem ChipSystem.evalPort_eq_of_pair (C : ChipSystem)
    {pub : PublicInput C.publicWords} {W : Witness C.wordLog}
    {a b : ChipIORef C.regions}
    (h : C.evalIOCheck pub W { chipPorts := #[a, b] } = 0#64) :
    C.evalPort W a = C.evalPort W b := by
  simp only [ChipSystem.evalIOCheck, evalLocalOperand_zero] at h
  have hFold : (#[a, b].foldl (fun acc ref => acc ^^^ C.evalPort W ref) 0#64) =
      (C.evalPort W a ^^^ C.evalPort W b) := by
    rw [← Array.foldl_toList]
    simp [BitVec.zero_xor]
  rw [hFold] at h
  exact BitVec.xor_eq_zero_iff.mp h

/-- Single-port public/constant binding corollary (`callee == evalLocalOperand pub pubOp`). -/
theorem ChipSystem.evalPort_eq_public (C : ChipSystem)
    {pub : PublicInput C.publicWords} {W : Witness C.wordLog}
    {a : ChipIORef C.regions} {pubOp : LocalOperand C.publicWords}
    (h : C.evalIOCheck pub W { chipPorts := #[a], pub := pubOp } = 0#64) :
    C.evalPort W a = evalLocalOperand pub pubOp := by
  simp only [ChipSystem.evalIOCheck] at h
  have hFold : (#[a].foldl (fun acc ref => acc ^^^ C.evalPort W ref) (evalLocalOperand pub pubOp)) =
      (evalLocalOperand pub pubOp ^^^ C.evalPort W a) := by
    rw [← Array.foldl_toList]
    rfl
  rw [hFold, BitVec.xor_comm] at h
  exact BitVec.xor_eq_zero_iff.mp h

/-! ## 4. Proof-System Extraction ↔ Circuit Soundness Composition -/

/-- Prove `Reduction.Sound` for a `ChipSystem` directly from encapsulated per-chip gate
satisfaction and `IOCheck` port equations, without unfolding `ChipSystem.toSystem`. -/
theorem ChipSystem.reductionSound_of_chips (C : ChipSystem) {Stmt SemWit : Type}
    (R : Reduction C.toSystem Stmt SemWit) (Spec : Stmt → SemWit → Prop)
    (hSound : ∀ (stmt : Stmt) (W : Witness C.wordLog),
      (∀ (r : Fin C.regions.size) (i : Fin C.regions[r].invocations),
        C.regions[r].chip.GatesHold (C.sliceWitness W r i)) →
      (∀ check ∈ C.ioChecks.toList, C.evalIOCheck (R.encodePublic stmt) W check = 0#64) →
      ∃ w : SemWit, R.decodeWitness stmt W = some w ∧ Spec stmt w) :
    R.Sound Spec := by
  intro stmt W hSat
  obtain ⟨hChips, hIO⟩ := (C.satisfies_iff (R.encodePublic stmt) W).mp hSat
  exact hSound stmt W hChips hIO

/-- Prove `Reduction.Complete` for a `ChipSystem` directly by establishing per-chip gate
satisfaction and `IOCheck` port equations on `R.encodeWitness stmt w`. -/
theorem ChipSystem.reductionComplete_of_chips (C : ChipSystem) {Stmt SemWit : Type}
    (R : Reduction C.toSystem Stmt SemWit) (Spec : Stmt → SemWit → Prop)
    (hComplete : ∀ (stmt : Stmt) (w : SemWit),
      Spec stmt w →
      (∀ (r : Fin C.regions.size) (i : Fin C.regions[r].invocations),
        C.regions[r].chip.GatesHold (C.sliceWitness (R.encodeWitness stmt w) r i)) ∧
      (∀ check ∈ C.ioChecks.toList,
        C.evalIOCheck (R.encodePublic stmt) (R.encodeWitness stmt w) check = 0#64)) :
    R.Complete Spec := by
  intro stmt w hSpec
  exact (C.satisfies_iff (R.encodePublic stmt) (R.encodeWitness stmt w)).mpr (hComplete stmt w hSpec)

/-- Whenever an extracted `Option (Witness S.wordLog)` contains a witness satisfying `S`,
`extracted.bind (R.decodeWitness stmt)` produces a semantic witness meeting `Spec`. -/
theorem Reduction.Sound.decode_extracted
    {S : System} {Stmt SemWit : Type}
    {R : Reduction S Stmt SemWit} {Spec : Stmt → SemWit → Prop}
    (hSound : R.Sound Spec)
    {stmt : Stmt} {extracted : Option (Witness S.wordLog)}
    (hExt : ∃ W, extracted = some W ∧ S.Satisfies (R.encodePublic stmt) W) :
    ∃ w, extracted.bind (R.decodeWitness stmt) = some w ∧ Spec stmt w := by
  obtain ⟨W, rfl, hSat⟩ := hExt
  obtain ⟨w, hDec, hSpec⟩ := hSound stmt W hSat
  exact ⟨w, hDec, hSpec⟩

/-- Contrapositive form for knowledge-soundness bounds (e.g. Drift's `evalProb_mono`):
verifier acceptance without valid `Spec` extraction implies verifier acceptance without
valid R1CS witness extraction. -/
theorem Reduction.Sound.badEvent_imp
    {S : System} {Stmt SemWit : Type}
    {R : Reduction S Stmt SemWit} {Spec : Stmt → SemWit → Prop}
    (hSound : R.Sound Spec)
    (accepted : Prop) (stmt : Stmt) (extracted : Option (Witness S.wordLog)) :
    (accepted ∧ ¬ ∃ w, extracted.bind (R.decodeWitness stmt) = some w ∧ Spec stmt w) →
    (accepted ∧ ¬ ∃ W, extracted = some W ∧ S.Satisfies (R.encodePublic stmt) W) := by
  rintro ⟨hAcc, hNoSpec⟩
  exact ⟨hAcc, fun hWit => hNoSpec (hSound.decode_extracted hWit)⟩

end R1CS
