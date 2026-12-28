import Epoch.Arithmetization.Compile
import Epoch.Arithmetization.Encoding
import Epoch.Proofs.Arithmetization.Log

/-!
# A log is its frames' rows and its copy constraints

`holdsAll_iff`: a log holds in an environment exactly when the rows of each frame hold in that
frame's own environment and each copy constraint holds. Nothing here depends on a layout.

`framesAll_fst`: in a framed log, the frames in the order the log reaches them are consecutive,
so a frame's chip is found by its number.

`ChipBody.eq_of_same`: chips the compiler takes for the same are equal.
-/

namespace Arithmetization

/-! ## Frames of frames -/

theorem Env.shift_shift (env : Env) (a b : Nat) : (env.shift a).shift b = env.shift (a + b) := by
  funext v
  simp [Env.shift, Var.shift, Nat.add_assoc]

@[simp] theorem Env.shift_zero (env : Env) : env.shift 0 = env := by
  funext v
  simp [Env.shift, Var.shift]

/-! ## Public words -/

/-- A circuit's public word `j` is its own committed vector `j`, whole. -/
theorem publicValues_getElem {n j : Nat} (hj : j < n) :
    (publicValues n)[j] = Value.whole 64 (.vec 0 j) := by
  simp [publicValues, Wires.ofVectors, Wires.widths]

/-- The bits of a public word are the word. -/
theorem toWord_publicBit {n : Nat} (pub : R1CS.PublicInput n) (j : Fin n) :
    toWord 64 (publicBit pub j) = pub j :=
  (toWord_eq_iff _ _).mpr fun i hi => by simp [publicBit, hi]

/-! ## Rows -/

/-- If `e` is rows, they hold in `env`. -/
def Entry.RowHolds (env : Env) : Entry → Prop
  | .row a b c width => ∀ i < width, (a.eval env i && b.eval env i) = c.eval env i
  | _ => True

/-- The rows of a log hold in `env`: those the log itself writes, not those of the chips it
calls. -/
def Entry.RowsHold (env : Env) (es : List Entry) : Prop := ∀ e ∈ es, e.RowHolds env

@[simp] theorem rowsHold_nil (env : Env) : Entry.RowsHold env [] := fun _ h => absurd h (by simp)

theorem rowsHold_cons (env : Env) (e : Entry) (es : List Entry) :
    Entry.RowsHold env (e :: es) ↔ e.RowHolds env ∧ Entry.RowsHold env es := by
  simp [Entry.RowsHold]

/-! ## Copy constraints -/

/-- An equated term is zero exactly where the vector equals the value. -/
theorem eval_equated (env : Env) (value : Term) (frame id width : Nat) {i : Nat} (hi : i < width) :
    (equated value frame id width).eval env i = (env (.vec frame id) i ^^ value.eval env i) := by
  simp [equated, Linear.eval, Placement.bitAt, hi]

theorem xor_eq_false_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> simp

theorem le_nextMultiple (cursor w : Nat) : cursor ≤ nextMultiple cursor w := by
  unfold nextMultiple
  split
  · exact Nat.le_refl _
  · rename_i hw
    have h₁ := Nat.div_add_mod (cursor + w - 1) w
    have h₂ := Nat.mod_lt (cursor + w - 1) (Nat.pos_of_ne_zero hw)
    rw [Nat.mul_comm] at h₁
    omega

theorem le_inputsEnd : ∀ (cursor : Nat) (widths : List Nat) (args : List Term),
    cursor ≤ inputsEnd cursor widths args
  | _, [], _ => Nat.le_refl _
  | _, _ :: _, [] => Nat.le_refl _
  | cursor, width :: widths, _ :: args =>
    Nat.le_trans (Nat.le_trans (le_nextMultiple cursor (blockAlignment width))
      (Nat.le_add_right _ width)) (le_inputsEnd _ widths args)

/-- The packed inputs are zero below the first input's column, and zero from there to their end
exactly when the inputs are bound. -/
theorem packedInputs_zero (env : Env) (frame total : Nat) :
    ∀ (first cursor : Nat) (widths : List Nat) (args : List Term),
      (∀ i < cursor, (packedInputs frame total first cursor widths args).term.eval env i = false) ∧
      ((∀ i < inputsEnd cursor widths args,
          (packedInputs frame total first cursor widths args).term.eval env i = false) ↔
        InputsBound env frame first widths args)
  | _, _, [], _ => by simp [packedInputs, InputsBound, eval_constant]
  | _, _, _ :: _, [] => by simp [packedInputs, InputsBound, eval_constant]
  | first, cursor, width :: widths, arg :: args => by
    obtain ⟨below, bound⟩ := packedInputs_zero env frame total (first + 1)
      (nextMultiple cursor (blockAlignment width) + width) widths args
    have hcol := le_nextMultiple cursor (blockAlignment width)
    have hend := le_inputsEnd (nextMultiple cursor (blockAlignment width) + width) widths args
    simp only [packedInputs, inputsEnd, InputsBound]
    split
    · rename_i hown
      simp only [isOwnInput, Bool.and_eq_true, beq_iff_eq] at hown
      have htrivial : ∀ i < width, env (.vec frame first) i = arg.eval env i := fun i hi => by
        simp [Linear.eval, termsAt, xorList, Placement.bitAt, hown.1, hown.2, hi]
      refine ⟨fun i hi => below i (by omega), ?_⟩
      rw [← bound]
      exact ⟨fun h => ⟨htrivial, h⟩, fun h => h.2⟩
    simp only [eval_xor, eval_place]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [below i (by omega)]
      simp [show ¬ nextMultiple cursor (blockAlignment width) ≤ i from by omega]
    · rw [← bound]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := h (nextMultiple cursor (blockAlignment width) + i) (by omega)
          rw [below _ (by omega)] at this
          simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, hi, and_self, decide_true,
            Nat.add_sub_cancel_left, Nat.zero_add, Bool.true_and, Bool.xor_false] at this
          rw [eval_equated _ _ _ _ _ hi, xor_eq_false_iff] at this
          exact this
        · by_cases hlow : i < nextMultiple cursor (blockAlignment width) + width
          · exact below i hlow
          · have := h i hi
            simpa [show ¬ i < nextMultiple cursor (blockAlignment width) + width from hlow]
              using this
      · rintro ⟨hfirst, hrest⟩ i hi
        rw [hrest i hi, Bool.xor_false]
        by_cases hin : nextMultiple cursor (blockAlignment width) ≤ i ∧
            i < nextMultiple cursor (blockAlignment width) + width
        · have hlt : i - nextMultiple cursor (blockAlignment width) < width := by omega
          simp only [hin, and_self, decide_true, Bool.true_and, Nat.zero_add]
          rw [eval_equated _ _ _ _ _ hlt, xor_eq_false_iff]
          exact hfirst _ hlt
        · simp [hin]

/-- The copy constraints of a call's inputs hold exactly when the inputs are bound. -/
theorem inputCopies_hold (env : Env) (base frame : Nat) (widths : List Nat) (args : List Term) :
    (∀ c ∈ inputCopies base frame widths args, c.Holds env) ↔
      InputsBound (env.shift base) frame 0 widths args := by
  rw [← (packedInputs_zero (env.shift base) frame _ 0 0 widths args).2]
  simp only [inputCopies, List.mem_filterMap, chunks, List.mem_map, List.mem_range]
  constructor
  · intro h i hi
    have hlow : 64 * (i / 64) ≤ i := Nat.mul_div_le i 64
    have hhigh : i < 64 * (i / 64) + 64 := by have := Nat.div_add_mod i 64; omega
    have hslice := eval_slice (env.shift base)
      (packedInputs frame (inputsEnd 0 widths args) 0 0 widths args) (64 * (i / 64))
      (min (inputsEnd 0 widths args) (64 * (i / 64) + 64) - 64 * (i / 64)) (i - 64 * (i / 64))
    rw [show 64 * (i / 64) + (i - 64 * (i / 64)) = i by omega,
      show decide (i - 64 * (i / 64) <
        min (inputsEnd 0 widths args) (64 * (i / 64) + 64) - 64 * (i / 64)) = true from
          decide_eq_true (by omega), Bool.true_and] at hslice
    rw [← hslice]
    by_cases hempty : ((packedInputs frame (inputsEnd 0 widths args) 0 0 widths args).slice
        (64 * (i / 64)) (min (inputsEnd 0 widths args) (64 * (i / 64) + 64) -
          64 * (i / 64))).term.terms = [] ∧
        ((packedInputs frame (inputsEnd 0 widths args) 0 0 widths args).slice
          (64 * (i / 64)) (min (inputsEnd 0 widths args) (64 * (i / 64) + 64) -
            64 * (i / 64))).term.constant = 0
    · simp [Linear.eval, termsAt, hempty.1, hempty.2]
    · refine h ⟨base, _, min (inputsEnd 0 widths args) (64 * (i / 64) + 64) - 64 * (i / 64)⟩
        ⟨(64 * (i / 64), min (inputsEnd 0 widths args) (64 * (i / 64) + 64)),
          ⟨i / 64, by omega, rfl⟩, ?_⟩ _ ?_
      · dsimp only
        simp only [hempty, ↓reduceIte]
      · show i - 64 * (i / 64) < min (inputsEnd 0 widths args) (64 * (i / 64) + 64) - 64 * (i / 64)
        omega
  · rintro h c ⟨⟨low, high⟩, ⟨j, hj, hchunk⟩, hc⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hchunk
    simp only at hc
    split at hc
    · exact absurd hc (by simp)
    · obtain rfl := Option.some.inj hc
      intro i hi
      show Linear.eval _ _ i = false
      rw [eval_slice]
      have hi : i < min (inputsEnd 0 widths args) (64 * j + 64) - 64 * j := hi
      rw [h _ (by omega), Bool.and_false]

/-! ## Flattening -/

mutual
/-- An entry holds exactly when its rows hold in its program's own frame, its copy constraints
hold, and the rows of each frame it calls hold in that frame. -/
theorem holds_iff (env : Env) (base : Nat) : ∀ e : Entry,
    e.Holds (env.shift base) ↔
      e.RowHolds (env.shift base).own ∧ (∀ c ∈ e.copies base, c.Holds env) ∧
        ∀ fc ∈ e.frames base, Entry.RowsHold (env.shift fc.1).own fc.2.body
  | .commit .. => by simp [Entry.Holds, Entry.RowHolds, Entry.copies, Entry.frames]
  | .align .. => by simp [Entry.Holds, Entry.RowHolds, Entry.copies, Entry.frames]
  | .row .. => by simp [Entry.Holds, Entry.RowHolds, Entry.copies, Entry.frames]
  | .store id width value => by
    simp only [Entry.Holds, Entry.RowHolds, Entry.copies, Entry.frames, List.mem_singleton,
      forall_eq, true_and, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    show _ ↔ (equated value 0 id width).eval (env.shift base) i = false
    rw [eval_equated _ _ _ _ _ hi, xor_eq_false_iff]
  | .assertZero value => by
    simp only [Entry.Holds, Entry.RowHolds, Entry.copies, Entry.frames, List.mem_singleton,
      forall_eq, true_and, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rfl
  | .call name inputs frames body frame args => by
    simp only [Entry.Holds, Entry.RowHolds, Entry.copies, Entry.frames, true_and, List.mem_append,
      List.mem_cons, Env.shift_shift, holdsAll_iff env (base + frame) body]
    constructor
    · rintro ⟨hinputs, hrows, hcopies, hframes⟩
      refine ⟨fun c hc => ?_, fun fc hfc => ?_⟩
      · rcases hc with hc | hc
        · exact (inputCopies_hold env base frame inputs args).mpr hinputs c hc
        · exact hcopies c hc
      · rcases hfc with rfl | hfc
        · exact hrows
        · exact hframes fc hfc
    · rintro ⟨hcopies, hframes⟩
      exact ⟨(inputCopies_hold env base frame inputs args).mp fun c hc => hcopies c (.inl hc),
        hframes _ (.inl rfl), fun c hc => hcopies c (.inr hc), fun fc hfc => hframes fc (.inr hfc)⟩

/-- **Flattening.** A log holds exactly when its rows hold in its program's own frame, its copy
constraints hold, and the rows of each frame it calls hold in that frame. -/
theorem holdsAll_iff (env : Env) (base : Nat) : ∀ es : List Entry,
    Entry.HoldsAll (env.shift base) es ↔
      Entry.RowsHold (env.shift base).own es ∧ (∀ c ∈ Entry.copiesAll base es, c.Holds env) ∧
        ∀ fc ∈ Entry.framesAll base es, Entry.RowsHold (env.shift fc.1).own fc.2.body
  | [] => by simp [Entry.HoldsAll, Entry.copiesAll, Entry.framesAll]
  | e :: es => by
    simp only [Entry.HoldsAll, Entry.copiesAll, Entry.framesAll, List.mem_append, rowsHold_cons,
      holds_iff env base e, holdsAll_iff env base es]
    constructor
    · rintro ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩
      exact ⟨⟨h₁, h₄⟩, fun c hc => hc.elim (h₂ c) (h₅ c), fun fc hfc => hfc.elim (h₃ fc) (h₆ fc)⟩
    · rintro ⟨⟨h₁, h₄⟩, h₂, h₃⟩
      exact ⟨⟨h₁, fun c hc => h₂ c (.inl hc), fun fc hfc => h₃ fc (.inl hfc)⟩, h₄,
        fun c hc => h₂ c (.inr hc), fun fc hfc => h₃ fc (.inr hfc)⟩
end

/-! ## Joined copy constraints -/

/-- A joined copy constraint holds exactly when both of its halves do. -/
theorem Copy.holds_join (env : Env) {c d : Copy} (h : c.base = d.base) :
    (c.join d).Holds env ↔ c.Holds env ∧ d.Holds env := by
  simp only [Copy.Holds, Copy.join, eval_xor, eval_place, ← h]
  constructor
  · intro hj
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := hj i (by omega)
      simpa [hi, show ¬ (c.width ≤ i) by omega] using this
    · have := hj (c.width + i) (by omega)
      simpa [show ¬ (c.width + i < c.width) by omega, hi] using this
  · rintro ⟨hc, hd⟩ i hi
    by_cases hlt : i < c.width
    · simp [hlt, hc i hlt, show ¬ (c.width ≤ i) by omega]
    · have := hd (i - c.width) (by omega)
      simp [hlt, show c.width ≤ i by omega, show i < c.width + d.width by omega, this]

/-- Joining copy constraints changes nothing of what they say. -/
theorem joinCopies_holds (env : Env) : ∀ cs : List Copy,
    (∀ c ∈ joinCopies cs, c.Holds env) ↔ ∀ c ∈ cs, c.Holds env
  | [] => by simp [joinCopies]
  | c :: rest => by
    have ih := joinCopies_holds env rest
    simp only [joinCopies, List.forall_mem_cons] at ih ⊢
    rw [← ih]
    split
    · next d ds e =>
      rw [e, List.forall_mem_cons]
      split
      · next hcd => rw [List.forall_mem_cons, Copy.holds_join env hcd.1, and_assoc]
      · simp only [List.forall_mem_cons]
    · next e => simp [e]

/-! ## Frames are numbered in order -/

mutual
theorem frames_fst (base : Nat) : ∀ (e : Entry) (lo : Nat), e.Framed lo →
    (e.frames base).map (·.1) = List.range' (base + lo) e.span
  | .commit .., _, _ => rfl
  | .row .., _, _ => rfl
  | .store .., _, _ => rfl
  | .assertZero .., _, _ => rfl
  | .align .., _, _ => rfl
  | .call name inputs frames body frame args, lo, h => by
    simp only [Entry.Framed] at h
    obtain ⟨rfl, hbody⟩ := h
    have ih := framesAll_fst (base + frame) body 1 frames hbody
    simp only [Entry.frames, Entry.span, List.map_cons, ih.1]
    obtain ⟨k, rfl⟩ : ∃ k, frames = k + 1 := ⟨frames - 1, by have := ih.2; omega⟩
    simp [List.range'_succ]

/-- **In a framed log, the frames are consecutive**, in the order the log reaches them. -/
theorem framesAll_fst (base : Nat) : ∀ (es : List Entry) (lo hi : Nat), Entry.FramedAll es lo hi →
    (Entry.framesAll base es).map (·.1) = List.range' (base + lo) (hi - lo) ∧ lo ≤ hi
  | [], lo, hi, h => by
    simp only [Entry.FramedAll] at h
    subst h
    simp [Entry.framesAll]
  | e :: es, lo, hi, h => by
    simp only [Entry.FramedAll] at h
    have ih := framesAll_fst base es (lo + e.span) hi h.2
    refine ⟨?_, by omega⟩
    simp only [Entry.framesAll, List.map_append, frames_fst base e lo h.1, ih.1]
    rw [show hi - lo = e.span + (hi - (lo + e.span)) by omega, ← List.range'_append_1]
    simp [Nat.add_assoc]
end

/-! ## Committed vectors -/

mutual
/-- The committed vectors entry `e` declares, in a program at frame `base`: the frame, number and
width of each. A call declares its chip's inputs and what its chip's log declares. -/
def Entry.decls (base : Nat) : Entry → List (Nat × Nat × Nat)
  | .commit id width _ => [(base, id, width)]
  | .store id width _ => [(base, id, width)]
  | .call _ inputs _ body frame _ =>
    inputs.zipIdx.map (fun x => (base + frame, x.2, x.1)) ++ Entry.declsAll (base + frame) body
  | _ => []

/-- `Entry.decls`, over a list. -/
def Entry.declsAll (base : Nat) : List Entry → List (Nat × Nat × Nat)
  | [] => []
  | e :: es => e.decls base ++ Entry.declsAll base es
end

/-- Bit `i` of committed vector `id` of frame `frame` is one the log declares. -/
def Entry.Declared (base : Nat) (log : List Entry) (frame id i : Nat) : Prop :=
  ∃ w, (frame, id, w) ∈ Entry.declsAll base log ∧ i < w

theorem declsAll_append (base : Nat) : ∀ l₁ l₂ : List Entry,
    Entry.declsAll base (l₁ ++ l₂) = Entry.declsAll base l₁ ++ Entry.declsAll base l₂
  | [], _ => rfl
  | e :: es, l₂ => by
    simp only [List.cons_append, Entry.declsAll, declsAll_append base es l₂, List.append_assoc]

theorem Entry.Declared.append_left {base : Nat} {l₁ : List Entry} {frame id i : Nat}
    (h : Entry.Declared base l₁ frame id i) (l₂ : List Entry) :
    Entry.Declared base (l₁ ++ l₂) frame id i := by
  obtain ⟨w, hw, hi⟩ := h
  exact ⟨w, by rw [declsAll_append]; exact List.mem_append_left _ hw, hi⟩

theorem Entry.Declared.append_right {base : Nat} {l₂ : List Entry} {frame id i : Nat}
    (h : Entry.Declared base l₂ frame id i) (l₁ : List Entry) :
    Entry.Declared base (l₁ ++ l₂) frame id i := by
  obtain ⟨w, hw, hi⟩ := h
  exact ⟨w, by rw [declsAll_append]; exact List.mem_append_right _ hw, hi⟩

mutual
/-- What an entry declares at frame `base` is what it declares at frame 0, moved by `base`. -/
theorem decls_base (base : Nat) : ∀ e : Entry,
    e.decls base = (e.decls 0).map fun d => (base + d.1, d.2)
  | .commit .. => by simp [Entry.decls]
  | .store .. => by simp [Entry.decls]
  | .row .. => rfl
  | .assertZero .. => rfl
  | .align .. => rfl
  | .call _ inputs _ body frame _ => by
    simp only [Entry.decls, List.map_append, List.map_map, Nat.zero_add]
    rw [declsAll_base (base + frame) body, declsAll_base frame body]
    simp [Function.comp_def, Nat.add_assoc]

/-- `decls_base`, over a list. -/
theorem declsAll_base (base : Nat) : ∀ es : List Entry,
    Entry.declsAll base es = (Entry.declsAll 0 es).map fun d => (base + d.1, d.2)
  | [] => rfl
  | e :: es => by
    simp only [Entry.declsAll, List.map_append]
    rw [decls_base base e, declsAll_base base es]
end

/-! ## Chips the compiler takes for the same -/

mutual
theorem Entry.eq_of_same : ∀ x y : Entry, x.same y = true → x = y
  | .call _ _ _ body _ _, y, h => by
    cases y <;> simp only [Entry.same, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hbody⟩, rfl⟩, rfl⟩ := h
    rw [Entry.eq_of_sameAll body _ hbody]
  | .commit .., y, h | .row .., y, h | .store .., y, h | .assertZero .., y, h
  | .align .., y, h => by
    cases y <;> simp_all [Entry.same]

theorem Entry.eq_of_sameAll : ∀ xs ys : List Entry, Entry.sameAll xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [Entry.sameAll, Bool.and_eq_true] at h
    rw [Entry.eq_of_same x y h.1, Entry.eq_of_sameAll xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Entry.sameAll] at h
end

mutual
theorem Entry.same_self : ∀ x : Entry, x.same x = true
  | .commit .. => by simp [Entry.same]
  | .row .. => by simp [Entry.same]
  | .store .. => by simp [Entry.same]
  | .assertZero .. => by simp [Entry.same]
  | .align .. => by simp [Entry.same]
  | .call _ _ _ body _ _ => by simp [Entry.same, Entry.sameAll_self body]

theorem Entry.sameAll_self : ∀ xs : List Entry, Entry.sameAll xs xs = true
  | [] => rfl
  | x :: xs => by simp [Entry.sameAll, Entry.same_self x, Entry.sameAll_self xs]
end

/-- **Chips the compiler takes for the same are equal.** -/
theorem ChipBody.eq_of_same : ∀ x y : ChipBody, x.same y = true → x = y
  | ⟨_, _, body⟩, ⟨_, _, body'⟩, h => by
    simp only [ChipBody.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hbody⟩ := h
    rw [Entry.eq_of_sameAll body body' hbody]

theorem ChipBody.same_self (x : ChipBody) : x.same x = true := by
  simp [ChipBody.same, Entry.sameAll_self]

end Arithmetization
