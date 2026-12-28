import Epoch.Arithmetization.Term
import Epoch.Proofs.Arithmetization.Addition

/-!
# Values

What each operation on values holds, bit by bit and as a word: constants, slices, XOR,
rotations, broadcasts; that a value a caller sees through a call holds what the chip's value
holds (`eval_shift`); and that a value reading only its own frame holds the same in `Env.own`
(`eval_own`), with the operations that keep a value in its own frame.
-/

namespace Arithmetization

/-! ## XOR of a list of bits -/

/-- The XOR of no bits is false. -/
@[simp] theorem xorList_nil : xorList [] = false := rfl
/-- The XOR of a bit and a list is the bit XOR the list's. -/
@[simp] theorem xorList_cons (b : Bool) (bs : List Bool) : xorList (b :: bs) = (b ^^ xorList bs) :=
  rfl

/-- The XOR of two lists joined is the XOR of theirs. -/
@[simp] theorem xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = (xorList l₁ ^^ xorList l₂) := by
  induction l₁ with
  | nil => simp
  | cons b bs ih => simp [ih]

/-- The XOR of a list does not depend on its order. -/
theorem xorList_perm {l₁ l₂ : List Bool} (h : l₁.Perm l₂) : xorList l₁ = xorList l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [xorList_cons]; rw [← Bool.xor_assoc, Bool.xor_comm y x, Bool.xor_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Of the bits `d + t` for `t < n`, the one at `row`, if any. -/
theorem xorList_range (n d row : Nat) (g : Nat → Bool) :
    xorList ((List.range n).map fun t => decide (d + t = row) && g t) =
      (decide (d ≤ row ∧ row < d + n) && g (row - d)) := by
  induction n with
  | zero => simp; intro _ _; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, xorList_append, ih]
    by_cases h₁ : d ≤ row ∧ row < d + n
    · have h₂ : ¬ d + n = row := by omega
      have h₃ : d ≤ row ∧ row < d + (n + 1) := by omega
      simp [h₁, h₂, h₃]
    · by_cases h₂ : d + n = row
      · subst h₂; simp
      · have h₃ : ¬ (d ≤ row ∧ row < d + (n + 1)) := by omega
        simp [h₁, h₂, h₃]

/-! ## Placements -/

/-- No placements hold no bit. -/
@[simp] theorem termsAt_nil {S : Type} (val : S → Bits) (row : Nat) :
    termsAt val ([] : List (Placement S)) row = false := rfl

/-- Placements hold the first's bit XOR the rest's. -/
@[simp] theorem termsAt_cons {S : Type} (val : S → Bits) (p : Placement S) (ps) (row : Nat) :
    termsAt val (p :: ps) row = (p.bitAt val row ^^ termsAt val ps row) := rfl

/-- Two lists of placements joined hold the XOR of their bits. -/
@[simp] theorem termsAt_append {S : Type} (val : S → Bits) (ps qs : List (Placement S))
    (row : Nat) : termsAt val (ps ++ qs) row = (termsAt val ps row ^^ termsAt val qs row) := by
  simp [termsAt]

/-- A whole placement's bit: the source's, below the width. -/
theorem bitAt_whole {S : Type} (val : S → Bits) (source : S) (width row : Nat) :
    (Placement.whole source width).bitAt val row = (decide (row < width) && val source row) := by
  simp [Placement.whole, Placement.bitAt]

/-- Reading each source through `f` is reading the sources `f` gives. -/
theorem termsAt_map {S T : Type} (val : T → Bits) (f : S → T) (terms : List (Placement S))
    (row : Nat) :
    termsAt val (terms.map fun p => { p with source := f p.source }) row =
      termsAt (fun s => val (f s)) terms row := by
  simp [termsAt, Placement.bitAt, Function.comp_def]

/-- Reading a linear combination's sources through `f` is reading the sources `f` gives. -/
theorem Linear.eval_map {S T : Type} (val : T → Bits) (f : S → T) (e : Linear S) :
    (e.map f).eval val = e.eval fun s => val (f s) := by
  funext row; simp [Linear.eval, Linear.map, termsAt_map]

/-- Terms hold the same under source bits that agree on the terms' sources. -/
theorem termsAt_congr {S : Type} {val val' : S → Bits} {terms : List (Placement S)}
    (h : ∀ p ∈ terms, val p.source = val' p.source) (row : Nat) :
    termsAt val terms row = termsAt val' terms row := by
  simp only [termsAt]
  congr 1
  exact List.map_congr_left fun p hp => by simp [Placement.bitAt, h p hp]

/-! ## Words -/

/-- The word of bits read `n` places on, cyclically, is the word rotated right by `n`. -/
theorem toWord_rotateRight {w n : Nat} (hn : n < w) (f : Bits) :
    toWord w (fun i => f ((i + n) % w)) = (toWord w f).rotateRight n :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hn]
    by_cases h : i < w - n
    · simp only [h, ↓reduceIte, getLsbD_toWord, hi, show n + i < w from by omega, decide_true,
        Bool.true_and]
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · have hmod : (i + n) % w = i - (w - n) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [h, ↓reduceIte, getLsbD_toWord, hi, hmod, show i - (w - n) < w from by omega,
        decide_true, Bool.true_and]

/-- The word of the AND of bits is the AND of their words. -/
theorem toWord_and (w : Nat) (f g : Bits) :
    toWord w (fun i => f i && g i) = toWord w f &&& toWord w g :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]

/-! ## Constants and variables -/

/-- A constant holds its bits, below its width. -/
theorem eval_constant (env : Env) (w n row : Nat) :
    (Value.constant w n).term.eval env row = (decide (row < w) && n.testBit row) := by
  simp [Linear.eval, Value.constant, Nat.testBit_mod_two_pow]

/-- A constant's word is the number, cut to the width. -/
theorem wordOf_constant (env : Env) (w n : Nat) :
    wordOf env (Value.constant w n) = BitVec.ofNat w n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  simp [wordOf, eval_constant, hi]

/-- A whole variable holds the variable's bits, below its width. -/
theorem Value.eval_whole (env : Env) (w : Nat) (v : Var) {row : Nat} (h : row < w) :
    (Value.whole w v).term.eval env row = env v row := by
  simp [Linear.eval, Value.whole, Linear.whole, bitAt_whole, h]

/-- A whole variable's word is the word of the variable's bits. -/
theorem wordOf_whole (env : Env) (w : Nat) (v : Var) :
    wordOf env (Value.whole w v) = toWord w (env v) :=
  toWord_congr fun _ hi => Value.eval_whole env w v hi

/-! ## Slices and XOR -/

/-- A placement's slice holds its bits at the sliced rows. -/
theorem Placement.bitAt_slice {S : Type} (val : S → Bits) {p q : Placement S} {low width : Nat}
    (h : p.slice low width = some q) (row : Nat) :
    q.bitAt val row = (decide (row < width) && p.bitAt val (low + row)) := by
  obtain ⟨source, sl, dl, len⟩ := p
  simp only [Placement.slice] at h
  generalize hstart : max dl low = start at h
  generalize hstop : min (dl + len) (low + width) = stop at h
  have hs₁ := Nat.le_max_left dl low
  have hs₂ := Nat.le_max_right dl low
  have hs₃ : max dl low = dl ∨ max dl low = low := by
    rw [Nat.max_def]; split <;> simp
  have ht₁ := Nat.min_le_left (dl + len) (low + width)
  have ht₂ := Nat.min_le_right (dl + len) (low + width)
  have ht₃ : min (dl + len) (low + width) = dl + len ∨ min (dl + len) (low + width) = low + width :=
    by rw [Nat.min_def]; split <;> simp
  rw [hstart] at hs₁ hs₂ hs₃
  rw [hstop] at ht₁ ht₂ ht₃
  split at h
  · cases h
    simp only [Placement.bitAt]
    by_cases hr : start - low ≤ row ∧ row < start - low + (stop - start)
    · have h₁ : row < width := by omega
      have h₂ : dl ≤ low + row ∧ low + row < dl + len := by omega
      simp only [hr, h₁, h₂, decide_true, Bool.true_and]
      rw [show sl + (start - dl) + (row - (start - low)) = sl + (low + row - dl) by omega]
    · simp only [hr, decide_false, Bool.false_and]
      by_cases h₁ : row < width
      · have h₂ : ¬ (dl ≤ low + row ∧ low + row < dl + len) := by omega
        simp [h₂]
      · simp [h₁]
  · cases h

/-- A placement with no slice has no bits at the sliced rows. -/
theorem Placement.bitAt_of_slice_none {S : Type} (val : S → Bits) {p : Placement S}
    {low width : Nat} (h : p.slice low width = none) {row : Nat} (hr : row < width) :
    p.bitAt val (low + row) = false := by
  obtain ⟨source, sl, dl, len⟩ := p
  simp only [Placement.slice] at h
  split at h
  · cases h
  · have : ¬ (dl ≤ low + row ∧ low + row < dl + len) := by omega
    simp [Placement.bitAt, this]

/-- The terms of a slice hold the terms' bits at the sliced rows. -/
theorem termsAt_slice {S : Type} (val : S → Bits) (terms : List (Placement S))
    (low width row : Nat) :
    termsAt val (terms.filterMap (·.slice low width)) row =
      (decide (row < width) && termsAt val terms (low + row)) := by
  induction terms with
  | nil => simp
  | cons p ps ih =>
    rw [List.filterMap_cons, termsAt_cons]
    cases h : p.slice low width with
    | none =>
      simp only [ih]
      by_cases hr : row < width
      · simp [hr, Placement.bitAt_of_slice_none val h hr]
      · simp [hr]
    | some q =>
      rw [termsAt_cons, ih, Placement.bitAt_slice val h]
      cases decide (row < width) <;> simp

/-- A slice holds its value's bits from `low`. -/
theorem eval_slice (env : Env) {w : Nat} (v : Value w) (low width row : Nat) :
    (v.slice low width).term.eval env row =
      (decide (row < width) && v.term.eval env (low + row)) := by
  simp only [Linear.eval, Value.slice, termsAt_slice, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.add_comm row low]
  cases decide (row < width) <;> simp

/-- A slice's word is its value's word's bits from `low`. -/
theorem wordOf_slice (env : Env) {w : Nat} (v : Value w) {low width : Nat}
    (h : low + width ≤ w) :
    wordOf env (v.slice low width) = (wordOf env v).extractLsb' low width := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOf, getLsbD_toWord, eval_slice, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and, show low + i < w by omega]

/-- A XOR of values holds the XOR of their bits. -/
theorem eval_xor (env : Env) {w : Nat} (a b : Value w) (row : Nat) :
    (a.xor b).term.eval env row = (a.term.eval env row ^^ b.term.eval env row) := by
  simp only [Value.xor, Linear.eval, termsAt_append, Nat.testBit_xor]
  cases termsAt env a.term.terms row <;> cases termsAt env b.term.terms row <;>
    cases a.term.constant.testBit row <;> cases b.term.constant.testBit row <;> rfl

/-- The word of a XOR of values is the XOR of their words. -/
theorem wordOf_xor (env : Env) {w : Nat} (a b : Value w) :
    wordOf env (a.xor b) = wordOf env a ^^^ wordOf env b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [wordOf, eval_xor, hi]

/-- A broadcast holds bit 0 of its bit on each of its rows. -/
theorem eval_broadcast (env : Env) (bit : Value 1) (w row : Nat) :
    (bit.broadcast w).term.eval env row = (decide (row < w) && bit.term.eval env 0) := by
  have hterms : ∀ terms : List (Placement Var),
      termsAt env (terms.flatMap fun p =>
        if p.destinationLow = 0 ∧ 0 < p.length then
          (List.range w).map fun r => (⟨p.source, p.sourceLow, r, 1⟩ : Placement Var)
        else []) row = (decide (row < w) && termsAt env terms 0) := by
    intro terms
    induction terms with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, termsAt_append, ih, termsAt_cons]
      obtain ⟨source, sl, dl, len⟩ := p
      by_cases h : dl = 0 ∧ 0 < len
      · simp only [h, and_self, ↓reduceIte]
        have hr : termsAt env ((List.range w).map fun r =>
            (⟨source, sl, r, 1⟩ : Placement Var)) row =
            (decide (row < w) && env source sl) := by
          simp only [termsAt, List.map_map]
          have := xorList_range w 0 row (fun _ => env source sl)
          simp only [Nat.zero_add, Nat.zero_le, true_and] at this
          rw [← this]
          congr 1
          apply List.map_congr_left; intro r _
          simp only [Function.comp, Placement.bitAt]
          by_cases hrr : r = row
          · subst hrr; simp
          · have : ¬ (r ≤ row ∧ row < r + 1) := by omega
            simp [hrr, this]
        rw [hr]
        simp only [Placement.bitAt, Nat.le_refl, Nat.zero_add, h.2, and_self, decide_true,
          Bool.true_and, Nat.sub_zero, Nat.add_zero]
        cases decide (row < w) <;> simp
      · have h' : ¬ (dl ≤ 0 ∧ 0 < dl + len) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        simp only [termsAt_nil, Placement.bitAt, h', decide_false, Bool.false_and,
          Bool.false_xor]
  simp only [Value.broadcast, Linear.eval, hterms]
  by_cases hc : bit.term.constant.testBit 0
  · simp only [hc, ↓reduceIte, Nat.testBit_two_pow_sub_one]
    cases decide (row < w) <;> simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
    cases decide (row < w) <;> simp

/-! ## Placing, rotating and clearing -/

/-- A raised value holds its value's bits from `offset` up. -/
theorem eval_raise (env : Env) {w : Nat} (v : Value w) (offset w' row : Nat) :
    (v.raise offset w').term.eval env row =
      (decide (offset ≤ row) && v.term.eval env (row - offset)) := by
  have hterms : ∀ terms : List (Placement Var),
      termsAt env (terms.map fun p => { p with destinationLow := p.destinationLow + offset })
        row = (decide (offset ≤ row) && termsAt env terms (row - offset)) := by
    intro terms
    induction terms with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, termsAt_cons, termsAt_cons, ih]
      obtain ⟨source, sl, dl, len⟩ := p
      simp only [Placement.bitAt]
      by_cases h : offset ≤ row
      · have e : row - (dl + offset) = row - offset - dl := by omega
        have d : (dl + offset ≤ row ∧ row < dl + offset + len) ↔
            (dl ≤ row - offset ∧ row - offset < dl + len) := by omega
        simp [h, e, d]
      · have d : ¬ (dl + offset ≤ row ∧ row < dl + offset + len) := by omega
        simp [h, d]
  simp only [Value.raise, Linear.eval, hterms, Nat.testBit_mul_two_pow]
  cases decide (offset ≤ row) <;> simp

/-- A placed slice holds its value's bits from `low`, at `offset` up. -/
theorem eval_place (env : Env) {w : Nat} (v : Value w) (low width offset w' row : Nat) :
    (v.place low width offset w').term.eval env row =
      (decide (offset ≤ row ∧ row < offset + width) && v.term.eval env (low + (row - offset))) := by
  rw [Value.place, eval_raise, eval_slice]
  by_cases h : offset ≤ row
  · by_cases h' : row - offset < width
    · simp [h, h', show row < offset + width by omega]
    · simp [h, h', show ¬ row < offset + width by omega]
  · simp [h]

/-- A value placed at the bottom of a wider one is the value, zero above. -/
theorem wordOf_place_low (env : Env) {w w' : Nat} (v : Value w) :
    wordOf env (v.place 0 w 0 w') = (wordOf env v).setWidth w' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOf, getLsbD_toWord, eval_place, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]

/-- A rotation holds bit `(i + n) % w` of its value at bit `i`. -/
theorem eval_rotateRight (env : Env) {w : Nat} (v : Value w) {n i : Nat} (hn : n ≤ w)
    (hi : i < w) : (v.rotateRight n).term.eval env i = v.term.eval env ((i + n) % w) := by
  rw [Value.rotateRight, eval_xor, eval_place, eval_place]
  by_cases h : i < w - n
  · have h₁ : 0 ≤ i ∧ i < 0 + (w - n) := by omega
    have h₂ : ¬ (w - n ≤ i ∧ i < w - n + n) := by omega
    rw [decide_eq_true h₁, decide_eq_false h₂, Nat.mod_eq_of_lt (show i + n < w by omega),
      Nat.sub_zero, Nat.add_comm n i]
    simp
  · have h₁ : ¬ (0 ≤ i ∧ i < 0 + (w - n)) := by omega
    have h₂ : w - n ≤ i ∧ i < w - n + n := by omega
    have e : (i + n) % w = i - (w - n) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [decide_eq_false h₁, decide_eq_true h₂, e, Nat.zero_add]
    simp

/-- The word of a value rotated right is its word rotated right. -/
theorem wordOf_rotateRight (env : Env) {w : Nat} (v : Value w) {n : Nat} (hn : n < w) :
    wordOf env (v.rotateRight n) = (wordOf env v).rotateRight n := by
  rw [wordOf, wordOf, ← toWord_rotateRight hn]
  exact toWord_congr fun i hi => eval_rotateRight env v (Nat.le_of_lt hn) hi

/-! ## Frames -/

/-- **A value seen through a call.** What a caller sees of a chip's value, for a chip called at
frame `k`, holds what the value holds in the chip's environment. -/
theorem eval_shift (env : Env) (k : Nat) (t : Term) : (t.shift k).eval env = t.eval (env.shift k) :=
  Linear.eval_map env (Var.shift k) t

/-- A value seen through a call has the word it has in the chip's environment. -/
theorem wordOf_shift (env : Env) (k : Nat) {w : Nat} (v : Value w) :
    wordOf env (v.shift k) = wordOf (env.shift k) v := by
  simp only [wordOf, Value.shift, eval_shift]

/-- A value reading only its own frame holds the same in `Env.own`. -/
theorem eval_own (env : Env) {t : Term} (h : t.IsOwn = true) : t.eval env.own = t.eval env := by
  funext row
  simp only [Linear.eval]
  congr 1
  refine termsAt_congr (fun p hp => ?_) row
  have := List.all_eq_true.mp h p hp
  cases hs : p.source with
  | vec frame id =>
    cases frame with
    | zero => rfl
    | succ frame => rw [hs] at this; cases this

/-- A constant reads only its own frame. -/
@[simp] theorem isOwn_constant (w n : Nat) : (Value.constant w n).term.IsOwn = true := rfl

/-- A XOR reads only its own frame exactly when both its values do. -/
@[simp] theorem isOwn_xor {w : Nat} (a b : Value w) :
    (a.xor b).term.IsOwn = (a.term.IsOwn && b.term.IsOwn) := by
  simp [Value.xor, Term.IsOwn, List.all_append]

/-- A slice of a value that reads only its own frame reads only its own frame. -/
theorem isOwn_slice {w : Nat} {v : Value w} (h : v.term.IsOwn = true) (low width : Nat) :
    (v.slice low width).term.IsOwn = true := by
  simp only [Value.slice, Term.IsOwn, List.all_eq_true, List.mem_filterMap] at h ⊢
  rintro q ⟨p, hp, hq⟩
  have := h p hp
  simp only [Placement.slice] at hq
  split at hq
  · cases hq; exact this
  · cases hq

/-- A value raised, of one that reads only its own frame, reads only its own frame. -/
theorem isOwn_raise {w : Nat} {v : Value w} (h : v.term.IsOwn = true) (offset w' : Nat) :
    (v.raise offset w').term.IsOwn = true := by
  simp only [Value.raise, Term.IsOwn, List.all_eq_true, List.mem_map] at h ⊢
  rintro q ⟨p, hp, rfl⟩
  exact h p hp

/-- A value placed, of one that reads only its own frame, reads only its own frame. -/
theorem isOwn_place {w : Nat} {v : Value w} (h : v.term.IsOwn = true) (low width offset w' : Nat) :
    (v.place low width offset w').term.IsOwn = true :=
  isOwn_raise (isOwn_slice h low width) offset w'

/-- A broadcast of a bit that reads only its own frame reads only its own frame. -/
theorem isOwn_broadcast {bit : Value 1} (h : bit.term.IsOwn = true) (w : Nat) :
    (bit.broadcast w).term.IsOwn = true := by
  simp only [Value.broadcast, Term.IsOwn, List.all_eq_true, List.mem_flatMap] at h ⊢
  rintro q ⟨p, hp, hq⟩
  have := h p hp
  split at hq
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq; exact this
  · cases hq

end Arithmetization
