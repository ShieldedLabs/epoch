import Epoch.Proofs.Arithmetization.Chip

/-!
# Frames, regions and invocations

What the compiler's tables say: each frame's region holds the frame's chip (`Tables.chip_region`),
its invocation is one of the region's (`Tables.invocation_lt`), and every port a copy constraint
reads is one of its region's ports (`Tables.port_mem`).

`Tables.env` is the environment a witness gives: each frame's vectors are that frame's columns.
`Tables.env_frame`: in it, a frame's own environment is its chip's layout's.
-/

namespace Arithmetization

/-! ## Distinct chips -/

theorem any_foldl_addChip (chip : ChipBody) : ∀ (frames chips : List ChipBody),
    (chips.any (·.same chip) = true ∨ chip ∈ frames) →
      (frames.foldl addChip chips).any (·.same chip) = true
  | [], _, h => by simpa using h
  | x :: frames, chips, h => by
    rw [List.foldl_cons]
    refine any_foldl_addChip chip frames _ ?_
    unfold addChip
    rcases h with h | h
    · left; split
      · exact h
      · simp [h]
    · rcases List.mem_cons.mp h with rfl | h
      · left; split
        · assumption
        · simp [ChipBody.same_self]
      · exact .inr h

theorem mem_foldl_addNew {α : Type} [DecidableEq α] (x : α) : ∀ (xs acc : List α),
    (x ∈ acc ∨ x ∈ xs) → x ∈ xs.foldl addNew acc
  | [], _, h => by simpa using h
  | y :: xs, acc, h => by
    rw [List.foldl_cons]
    refine mem_foldl_addNew x xs _ ?_
    unfold addNew
    rcases h with h | h
    · left; split
      · exact h
      · simp [h]
    · rcases List.mem_cons.mp h with rfl | h
      · left; split
        · assumption
        · simp
      · exact .inr h

theorem count_take_lt : ∀ (l : List Nat) (k : Nat) (h : k < l.length),
    (l.take k).count l[k] < l.count l[k] := by
  intro l k h
  generalize hx : l[k] = x
  have e : l.count x = (l.take k).count x + (l.drop k).count x := by
    rw [← List.count_append, List.take_append_drop]
  rw [e, List.drop_eq_getElem_cons h, hx]
  simp

/-! ## The tables of a list of frames -/

section
variable (frames : List ChipBody)

theorem Tables.region_getD {f : Nat} (hf : f < frames.length) :
    (Tables.of frames).region.getD f 0 =
      (frames.foldl addChip []).findIdx (·.same frames[f]) := by
  simp [Tables.of, Array.getD, hf]

/-- A frame's region is one of the regions. -/
theorem Tables.region_lt {f : Nat} (hf : f < frames.length) :
    (Tables.of frames).region.getD f 0 < (Tables.of frames).chips.size := by
  rw [Tables.region_getD frames hf]
  have := any_foldl_addChip frames[f] frames [] (.inr (List.getElem_mem hf))
  simpa [Tables.of] using List.findIdx_lt_length_of_exists (List.any_eq_true.mp this)

/-- **A frame's region holds the frame's chip.** -/
theorem Tables.chip_region {f : Nat} (hf : f < frames.length) :
    (Tables.of frames).chips[(Tables.of frames).region.getD f 0]'(Tables.region_lt frames hf) =
      frames[f] := by
  have hlt := Tables.region_lt frames hf
  have e := Tables.region_getD frames hf
  have hidx : (frames.foldl addChip []).findIdx (fun x : ChipBody => x.same frames[f]) <
      (frames.foldl addChip []).length := by
    rw [← e]; simpa [Tables.of] using hlt
  have : ((frames.foldl addChip [])[(frames.foldl addChip []).findIdx
      (fun x : ChipBody => x.same frames[f])]'hidx).same frames[f] = true :=
    List.findIdx_getElem (p := fun x : ChipBody => x.same frames[f]) (w := hidx)
  have key : ∀ (r : Nat) (hr : r < (Tables.of frames).chips.size),
      r = (frames.foldl addChip []).findIdx (fun x : ChipBody => x.same frames[f]) →
        (Tables.of frames).chips[r] = frames[f] := by
    intro r hr he
    subst he
    exact ChipBody.eq_of_same _ _ (by simpa [Tables.of] using this)
  exact key _ hlt e

theorem Tables.layouts_size : (Tables.of frames).layouts.size = (Tables.of frames).chips.size := by
  simp [Tables.of]

/-- A region's layout is its chip's. -/
theorem Tables.layout_region {r : Nat} (hr : r < (Tables.of frames).chips.size) :
    (Tables.of frames).layouts[r]'(by rw [Tables.layouts_size]; exact hr) =
      ((Tables.of frames).chips[r]).layout := by
  simp [Tables.of]

/-- **A frame's invocation is one of its region's.** -/
theorem Tables.invocation_lt {f : Nat} (hf : f < frames.length) :
    (Tables.of frames).invocation.getD f 0 <
      (Tables.of frames).count ((Tables.of frames).region.getD f 0) := by
  have hlen : f < (frames.map fun chip =>
      (frames.foldl addChip []).findIdx (·.same chip)).length := by simpa using hf
  have := count_take_lt _ f hlen
  simpa [Tables.of, Tables.count, Array.getD, hf, List.getD_eq_getElem?_getD] using this

/-- The columns of a frame's vector are its chip's. -/
theorem Tables.vector?_eq {f : Nat} (hf : f < frames.length) (id : Nat) :
    (Tables.of frames).vector? f id = frames[f].columns.columns[id]? := by
  have hr := Tables.region_lt frames hf
  have hl := Tables.layout_region frames hr
  rw [Tables.chip_region frames hf] at hl
  have hreg : (Tables.of frames).region[f]? = some ((Tables.of frames).region.getD f 0) := by
    simp [Tables.of, Array.getD, hf]
  have hlay : (Tables.of frames).layouts[(Tables.of frames).region.getD f 0]? =
      some frames[f].layout := by
    rw [Array.getElem?_eq_getElem (by rw [Tables.layouts_size]; exact hr), hl]
  simp only [Tables.vector?, hreg, hlay]
  rfl

/-- A frame that has a vector is one of the frames. -/
theorem Tables.lt_of_vector? {f id : Nat} {x : Nat × Nat}
    (h : (Tables.of frames).vector? f id = some x) : f < frames.length := by
  simp only [Tables.vector?] at h
  split at h
  · rename_i r hr
    have := (Array.getElem?_eq_some_iff.mp hr).1
    simpa [Tables.of] using this
  · cases h

end

/-! ## The environment of a witness -/

/-- **A frame's own environment is its chip's layout's**, on the frame's columns. -/
theorem Tables.env_frame (frames : List ChipBody) (cols : Nat → Nat → Bool)
    {f : Nat} (hf : f < frames.length) :
    (((Tables.of frames).env cols).shift f).own = frames[f].columns.env (cols f) := by
  funext v
  cases v with
  | vec frame id =>
    cases frame with
    | succ frame => rfl
    | zero =>
      funext i
      simp only [Env.own, Env.shift, Var.shift, Nat.add_zero, Tables.env,
        Tables.vector?_eq frames hf, ChipLayout.env, ChipLayout.column?]
      cases frames[f].columns.columns[id]? with
      | none => rfl
      | some cw =>
        obtain ⟨column, width⟩ := cw
        by_cases h : i < width <;> simp [h]

/-- The rows of a frame's chip hold in the frame exactly when its layout's rows hold on the
frame's columns. -/
theorem Tables.rowsHold_frame (frames : List ChipBody) (cols : Nat → Nat → Bool)
    {f : Nat} (hf : f < frames.length) :
    Entry.RowsHold (((Tables.of frames).env cols).shift f).own frames[f].body ↔
      ∀ r ∈ frames[f].layout.rows, RowOK (cols f) r := by
  rw [Tables.env_frame frames cols hf, layout_rows]

end Arithmetization
