import Epoch.Proofs.Arithmetization.Chip
import Epoch.Proofs.Arithmetization.Flatten

/-!
# A chip's columns

Where a chip's layout puts its committed vectors: no two vectors share a column
(`ChipLayout.Apart`), and every vector the chip's log declares has columns, as many as its width
(`columns_declared`), since a program's vectors are numbered in order.
-/

namespace Arithmetization

/-! ## Adding a vector -/

theorem addVector_size (l : ChipLayout) (id width : Nat) :
    (l.addVector id width).columns.size = max l.columns.size (id + 1) := by
  simp only [ChipLayout.addVector, Array.size_setIfInBounds]
  split
  · omega
  · simp only [Array.size_append, Array.size_replicate]; omega

theorem addVector_getElem? (l : ChipLayout) (id width j : Nat) :
    (l.addVector id width).columns[j]? =
      if j = id then some (nextMultiple l.usedColumns (blockAlignment width), width)
      else if j < l.columns.size then l.columns[j]?
      else if j < id then some (0, 0) else none := by
  simp only [ChipLayout.addVector, Array.getElem?_setIfInBounds]
  by_cases hj : j = id
  · subst hj
    simp only [↓reduceIte]
    split
    · simp [*]
    · simp only [Array.size_append, Array.size_replicate]
      rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (fun h => hj h.symm), ite_eq_right hj]
    split
    · rename_i hlt
      split
      · rfl
      · rw [Array.getElem?_eq_none (by omega)]
        split
        · omega
        · rfl
    · rw [Array.getElem?_append]
      split
      · rfl
      · rw [Array.getElem?_replicate]
        split <;> split <;> first | rfl | omega

/-- No two of a layout's vectors share a column, and all are within the columns in use. -/
structure ChipLayout.Apart (l : ChipLayout) : Prop where
  /-- Each vector's columns are among those in use. -/
  bound : ∀ (j col w : Nat), l.columns[j]? = some (col, w) → col + w ≤ l.usedColumns
  /-- Two vectors' columns do not overlap. -/
  apart : ∀ (j j' col w col' w' : Nat), j ≠ j' → l.columns[j]? = some (col, w) →
    l.columns[j']? = some (col', w') → col + w ≤ col' ∨ col' + w' ≤ col

theorem addVector_usedColumns (l : ChipLayout) (id width : Nat) :
    (l.addVector id width).usedColumns =
      nextMultiple l.usedColumns (blockAlignment width) + width := rfl

/-- What a vector of the layout after `addVector` is: the new one, an old one, or a placeholder
of no columns. -/
theorem addVector_cases {l : ChipLayout} {id width j col w : Nat}
    (h : (l.addVector id width).columns[j]? = some (col, w)) :
    (j = id ∧ col = nextMultiple l.usedColumns (blockAlignment width) ∧ w = width) ∨
      (j ≠ id ∧ l.columns[j]? = some (col, w)) ∨ (j ≠ id ∧ col = 0 ∧ w = 0) := by
  rw [addVector_getElem?] at h
  split at h
  · rename_i hj
    injection h with h
    injection h with h₁ h₂
    exact .inl ⟨hj, h₁.symm, h₂.symm⟩
  · rename_i hj
    split at h
    · exact .inr (.inl ⟨hj, h⟩)
    · split at h
      · injection h with h
        injection h with h₁ h₂
        exact .inr (.inr ⟨hj, h₁.symm, h₂.symm⟩)
      · cases h

theorem addVector_apart {l : ChipLayout} (h : l.Apart) (id width : Nat) :
    (l.addVector id width).Apart := by
  have hle := le_nextMultiple l.usedColumns (blockAlignment width)
  constructor
  · intro j col w hj
    rw [addVector_usedColumns]
    rcases addVector_cases hj with ⟨-, rfl, rfl⟩ | ⟨-, hold⟩ | ⟨-, rfl, rfl⟩
    · exact Nat.le_refl _
    · have := h.bound j col w hold; omega
    · omega
  · intro j j' col w col' w' hne hj hj'
    rcases addVector_cases hj with ⟨rfl, rfl, rfl⟩ | ⟨-, hold⟩ | ⟨-, rfl, rfl⟩
    · rcases addVector_cases hj' with ⟨rfl, -, -⟩ | ⟨-, hold'⟩ | ⟨-, rfl, rfl⟩
      · exact absurd rfl hne
      · have := h.bound j' col' w' hold'; omega
      · omega
    · rcases addVector_cases hj' with ⟨rfl, rfl, rfl⟩ | ⟨-, hold'⟩ | ⟨-, rfl, rfl⟩
      · have := h.bound j col w hold; omega
      · exact h.apart j j' col w col' w' hne hold hold'
      · omega
    · omega

theorem columnStep_apart {l : ChipLayout} (h : l.Apart) : ∀ e : Entry, (l.columnStep e).Apart
  | .commit .. => addVector_apart h _ _
  | .store .. => addVector_apart h _ _
  | .row .. => h
  | .assertZero .. => h
  | .align false _ => h
  | .align true _ =>
    ⟨fun j col w hj => Nat.le_trans (h.bound j col w hj) (le_nextMultiple l.usedColumns 64),
      h.apart⟩
  | .call .. => h

theorem foldl_apart {α : Type} (f : ChipLayout → α → ChipLayout)
    (hf : ∀ l x, l.Apart → (f l x).Apart) : ∀ (xs : List α) (l : ChipLayout), l.Apart →
    (xs.foldl f l).Apart
  | [], _, h => h
  | x :: xs, l, h => foldl_apart f hf xs _ (hf l x h)

/-- **No two of a chip's vectors share a column.** -/
theorem columns_apart (chip : ChipBody) : chip.columns.Apart := by
  unfold ChipBody.columns
  refine foldl_apart _ (fun l e h => columnStep_apart h e) _ _
    (foldl_apart _ (fun l x h => addVector_apart h _ _) _ _ ⟨?_, ?_⟩)
  · intro j col w h; simp at h
  · intro j j' col w col' w' _ h; simp at h

/-! ## The vectors a log declares have columns -/

/-- The vectors a log commits to its own frame: the number and width of each. -/
def Entry.own : List Entry → List (Nat × Nat)
  | [] => []
  | .commit id width _ :: es => (id, width) :: Entry.own es
  | .store id width _ :: es => (id, width) :: Entry.own es
  | _ :: es => Entry.own es

/-- The layout after a numbered log's vectors has each of them, at its width, after the vectors
it had. -/
theorem foldl_columnStep : ∀ (es : List Entry) (l : ChipLayout) (lo hi : Nat),
    Entry.NumberedAll es lo hi → l.columns.size = lo →
    (es.foldl ChipLayout.columnStep l).columns.size = hi ∧
      (∀ j < lo, (es.foldl ChipLayout.columnStep l).columns[j]? = l.columns[j]?) ∧
      ∀ p ∈ Entry.own es, ∃ col, (es.foldl ChipLayout.columnStep l).columns[p.1]? = some (col, p.2)
  | [], l, lo, hi, h, hl => by
    simp only [Entry.NumberedAll] at h
    subst h
    exact ⟨hl, fun _ _ => rfl, fun p hp => by simp [Entry.own] at hp⟩
  | e :: es, l, lo, hi, h, hl => by
    simp only [Entry.NumberedAll] at h
    obtain ⟨he, hes⟩ := h
    rw [List.foldl_cons]
    have vector : ∀ (id width : Nat), id = lo → e.commits = 1 →
        l.columnStep e = l.addVector id width →
        Entry.own (e :: es) = (id, width) :: Entry.own es →
        (es.foldl ChipLayout.columnStep (l.columnStep e)).columns.size = hi ∧
          (∀ j < lo, (es.foldl ChipLayout.columnStep (l.columnStep e)).columns[j]? =
            l.columns[j]?) ∧
          ∀ p ∈ Entry.own (e :: es), ∃ col,
            (es.foldl ChipLayout.columnStep (l.columnStep e)).columns[p.1]? = some (col, p.2) := by
      intro id width hid hc hstep hown
      subst hid
      rw [hc] at hes
      rw [hstep, hown]
      obtain ⟨hsize, hkeep, hdecl⟩ := foldl_columnStep es (l.addVector id width) (id + 1) hi hes
        (by rw [addVector_size]; omega)
      refine ⟨hsize, fun j hj => ?_, fun p hp => ?_⟩
      · rw [hkeep j (by omega), addVector_getElem?, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rcases List.mem_cons.mp hp with rfl | hp
        · rw [hkeep id (by omega), addVector_getElem?, ite_eq_left rfl]
          exact ⟨_, rfl⟩
        · exact hdecl p hp
    have other : e.commits = 0 → (l.columnStep e).columns = l.columns →
        Entry.own (e :: es) = Entry.own es →
        (es.foldl ChipLayout.columnStep (l.columnStep e)).columns.size = hi ∧
          (∀ j < lo, (es.foldl ChipLayout.columnStep (l.columnStep e)).columns[j]? =
            l.columns[j]?) ∧
          ∀ p ∈ Entry.own (e :: es), ∃ col,
            (es.foldl ChipLayout.columnStep (l.columnStep e)).columns[p.1]? = some (col, p.2) := by
      intro hc hstep hown
      rw [hc] at hes
      rw [hown]
      obtain ⟨hsize, hkeep, hdecl⟩ := foldl_columnStep es (l.columnStep e) lo hi hes
        (hstep ▸ hl)
      exact ⟨hsize, fun j hj => (hkeep j hj).trans (by rw [hstep]), hdecl⟩
    cases e with
    | commit id width source => exact vector id width he rfl rfl rfl
    | store id width value => exact vector id width he rfl rfl rfl
    | row a b c width => exact other rfl rfl rfl
    | assertZero value => exact other rfl rfl rfl
    | align columns rows => cases columns <;> exact other rfl rfl rfl
    | call name inputs frames body frame args => exact other rfl rfl rfl

/-- The layout after a chip's inputs has each of them, at its width, after the vectors it
had. -/
theorem foldl_inputs : ∀ (ws : List Nat) (k : Nat) (l : ChipLayout), l.columns.size = k →
    ((ws.zipIdx k).foldl (fun l (x : Nat × Nat) => l.addVector x.2 x.1) l).columns.size =
        k + ws.length ∧
      ∀ (j : Nat) (h : j < ws.length), ∃ col,
        ((ws.zipIdx k).foldl (fun l (x : Nat × Nat) => l.addVector x.2 x.1) l).columns[k + j]? =
          some (col, ws[j]) := by
  intro ws
  induction ws with
  | nil => intro k l hl; exact ⟨by simpa using hl, fun j h => absurd h (by simp)⟩
  | cons w ws ih =>
    intro k l hl
    rw [List.zipIdx_cons, List.foldl_cons]
    obtain ⟨hsize, hdecl⟩ := ih (k + 1) (l.addVector k w) (by rw [addVector_size]; omega)
    refine ⟨by rw [hsize, List.length_cons]; omega, fun j hj => ?_⟩
    cases j with
    | zero =>
      -- The vectors after `k` leave it alone.
      have keep : ∀ (ws : List Nat) (k' : Nat) (l : ChipLayout), k < k' →
          ((ws.zipIdx k').foldl (fun l (x : Nat × Nat) => l.addVector x.2 x.1) l).columns[k]? =
            l.columns[k]? ∨ l.columns.size ≤ k := by
        intro ws
        induction ws with
        | nil => intro k' l _; exact .inl rfl
        | cons w' ws ih' =>
          intro k' l hk
          rw [List.zipIdx_cons, List.foldl_cons]
          by_cases hs : l.columns.size ≤ k
          · exact .inr hs
          · rcases ih' (k' + 1) (l.addVector k' w') (by omega) with h | h
            · rw [h, addVector_getElem?, ite_eq_right (by omega), ite_eq_left (by omega)]
              exact .inl rfl
            · rw [addVector_size] at h; omega
      show ∃ col, ((ws.zipIdx (k + 1)).foldl (fun l (x : Nat × Nat) => l.addVector x.2 x.1)
        (l.addVector k w)).columns[k]? = some (col, w)
      rcases keep ws (k + 1) (l.addVector k w) (by omega) with h | h
      · rw [h, addVector_getElem?, ite_eq_left rfl]
        exact ⟨_, rfl⟩
      · rw [addVector_size] at h; omega
    | succ j =>
      obtain ⟨col, h⟩ := hdecl j (by simpa using hj)
      exact ⟨col, by rw [show k + (j + 1) = k + 1 + j by omega, h]; simp⟩

/-- **Every vector a numbered chip declares has columns, as many as its width**: its inputs, and
the vectors its log commits. -/
theorem columns_declared (chip : ChipBody)
    (hnum : ∃ hi, Entry.NumberedAll chip.body chip.inputs.length hi) :
    (∀ (j : Nat) (h : j < chip.inputs.length), ∃ col,
      chip.columns.columns[j]? = some (col, chip.inputs[j])) ∧
    ∀ p ∈ Entry.own chip.body, ∃ col, chip.columns.columns[p.1]? = some (col, p.2) := by
  obtain ⟨hi, hnum⟩ := hnum
  obtain ⟨hsize, hin⟩ := foldl_inputs chip.inputs 0 {} rfl
  rw [Nat.zero_add] at hsize
  obtain ⟨-, hkeep, hdecl⟩ := foldl_columnStep chip.body _ _ hi hnum hsize
  refine ⟨fun j hj => ?_, hdecl⟩
  obtain ⟨col, h⟩ := hin j hj
  rw [Nat.zero_add] at h
  exact ⟨col, (hkeep j hj).trans h⟩

/-! ## Declarations, by frame -/

theorem own_cons (e : Entry) (es : List Entry) :
    Entry.own (e :: es) = Entry.own [e] ++ Entry.own es := by
  cases e <;> simp [Entry.own]

mutual
/-- A vector an entry declares is one its own program commits, or an input or a committed vector
of a chip at one of the frames it reaches. -/
theorem mem_decls (base : Nat) : ∀ (e : Entry) (d : Nat × Nat × Nat), d ∈ e.decls base →
    (d.1 = base ∧ d.2 ∈ Entry.own [e]) ∨ ∃ fc ∈ e.frames base, d.1 = fc.1 ∧
      ((∃ (j : Nat) (h : j < fc.2.inputs.length), d.2 = (j, fc.2.inputs[j])) ∨
        d.2 ∈ Entry.own fc.2.body)
  | .commit .., d, h => by
    simp only [Entry.decls, List.mem_singleton] at h
    subst h
    exact .inl ⟨rfl, by simp [Entry.own]⟩
  | .store .., d, h => by
    simp only [Entry.decls, List.mem_singleton] at h
    subst h
    exact .inl ⟨rfl, by simp [Entry.own]⟩
  | .row .., _, h => by simp [Entry.decls] at h
  | .assertZero .., _, h => by simp [Entry.decls] at h
  | .align .., _, h => by simp [Entry.decls] at h
  | .call name inputs frames body frame args, d, h => by
    simp only [Entry.decls, List.mem_append, List.mem_map] at h
    refine .inr ?_
    simp only [Entry.frames, List.mem_cons]
    rcases h with ⟨x, hx, rfl⟩ | h
    · obtain ⟨-, hlt, hx'⟩ := List.mem_zipIdx hx
      simp only [Nat.zero_add, Nat.sub_zero] at hlt hx'
      exact ⟨_, .inl rfl, rfl, .inl ⟨x.2, hlt, by rw [← hx']⟩⟩
    · rcases mem_declsAll (base + frame) body d h with ⟨h₁, h₂⟩ | ⟨fc, hfc, h₁, h₂⟩
      · exact ⟨_, .inl rfl, h₁, .inr h₂⟩
      · exact ⟨fc, .inr hfc, h₁, h₂⟩

/-- `mem_decls`, over a list. -/
theorem mem_declsAll (base : Nat) : ∀ (es : List Entry) (d : Nat × Nat × Nat),
    d ∈ Entry.declsAll base es →
    (d.1 = base ∧ d.2 ∈ Entry.own es) ∨ ∃ fc ∈ Entry.framesAll base es, d.1 = fc.1 ∧
      ((∃ (j : Nat) (h : j < fc.2.inputs.length), d.2 = (j, fc.2.inputs[j])) ∨
        d.2 ∈ Entry.own fc.2.body)
  | [], _, h => by simp [Entry.declsAll] at h
  | e :: es, d, h => by
    simp only [Entry.declsAll, List.mem_append] at h
    rw [own_cons]
    simp only [Entry.framesAll, List.mem_append]
    rcases h with h | h
    · rcases mem_decls base e d h with ⟨h₁, h₂⟩ | ⟨fc, hfc, h'⟩
      · exact .inl ⟨h₁, .inl h₂⟩
      · exact .inr ⟨fc, .inl hfc, h'⟩
    · rcases mem_declsAll base es d h with ⟨h₁, h₂⟩ | ⟨fc, hfc, h'⟩
      · exact .inl ⟨h₁, .inr h₂⟩
      · exact .inr ⟨fc, .inr hfc, h'⟩
end

mutual
/-- The chip at each frame a numbered entry reaches is numbered. -/
theorem numbered_frames (base : Nat) : ∀ (e : Entry) (lo : Nat), e.Numbered lo →
    ∀ fc ∈ e.frames base, ∃ hi, Entry.NumberedAll fc.2.body fc.2.inputs.length hi
  | .commit .., _, _, _, h => by simp [Entry.frames] at h
  | .store .., _, _, _, h => by simp [Entry.frames] at h
  | .row .., _, _, _, h => by simp [Entry.frames] at h
  | .assertZero .., _, _, _, h => by simp [Entry.frames] at h
  | .align .., _, _, _, h => by simp [Entry.frames] at h
  | .call name inputs frames body frame args, lo, hn, fc, h => by
    simp only [Entry.Numbered] at hn
    simp only [Entry.frames, List.mem_cons] at h
    rcases h with rfl | h
    · exact hn
    · obtain ⟨hi, hn⟩ := hn
      exact numbered_framesAll (base + frame) body _ hi hn fc h

/-- `numbered_frames`, over a list. -/
theorem numbered_framesAll (base : Nat) : ∀ (es : List Entry) (lo hi : Nat),
    Entry.NumberedAll es lo hi →
    ∀ fc ∈ Entry.framesAll base es, ∃ hi, Entry.NumberedAll fc.2.body fc.2.inputs.length hi
  | [], _, _, _, _, h => by simp [Entry.framesAll] at h
  | e :: es, lo, hi, hn, fc, h => by
    simp only [Entry.NumberedAll] at hn
    simp only [Entry.framesAll, List.mem_append] at h
    rcases h with h | h
    · exact numbered_frames base e lo hn.1 fc h
    · exact numbered_framesAll base es _ hi hn.2 fc h
end

end Arithmetization
