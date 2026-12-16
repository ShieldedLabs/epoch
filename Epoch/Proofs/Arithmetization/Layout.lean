import Epoch.Arithmetization.Lowering

/-!
# Layout: blocks do not overlap

Placing blocks in order, each at the next multiple of its width, puts each after the one before,
and all before where the last ends; a power of two at least as large holds them. So a chip's
committed vectors have disjoint columns inside its invocation's words.
-/

namespace Arithmetization

theorem le_nextMultiple (cursor w : Nat) : cursor ≤ nextMultiple cursor w := by
  unfold nextMultiple
  split
  · exact Nat.le_refl _
  · next hw =>
    have hpos : 0 < w := Nat.pos_of_ne_zero hw
    have := Nat.div_add_mod (cursor + w - 1) w
    have := Nat.mod_lt (cursor + w - 1) hpos
    have : (cursor + w - 1) / w * w = w * ((cursor + w - 1) / w) := Nat.mul_comm _ _
    omega

theorem length_placeBlocks : ∀ (cursor : Nat) (ws : List Nat), (placeBlocks cursor ws).length =
    ws.length
  | _, [] => rfl
  | _, _ :: ws => by simp [placeBlocks, length_placeBlocks _ ws]

theorem le_blocksEnd : ∀ (cursor : Nat) (ws : List Nat), cursor ≤ blocksEnd cursor ws
  | _, [] => Nat.le_refl _
  | cursor, w :: ws => by
    have := le_nextMultiple cursor w
    have := le_blocksEnd (nextMultiple cursor w + w) ws
    simp only [blocksEnd]; omega

/-- Each block starts at or after the cursor, ends by the end of all, and ends before each later
block starts. -/
theorem placeBlocks_spec : ∀ (cursor : Nat) (ws : List Nat) (i : Nat) (hi : i < ws.length),
    cursor ≤ (placeBlocks cursor ws)[i]'(by rw [length_placeBlocks]; exact hi) ∧
    (placeBlocks cursor ws)[i]'(by rw [length_placeBlocks]; exact hi) + ws[i] ≤
      blocksEnd cursor ws ∧
    ∀ (j : Nat) (hj : j < ws.length), i < j →
      (placeBlocks cursor ws)[i]'(by rw [length_placeBlocks]; exact hi) + ws[i] ≤
        (placeBlocks cursor ws)[j]'(by rw [length_placeBlocks]; exact hj)
  | _, [], _, hi => absurd hi (by simp)
  | cursor, w :: ws, i, hi => by
    have hn := le_nextMultiple cursor w
    have hend := le_blocksEnd (nextMultiple cursor w + w) ws
    cases i with
    | zero =>
      simp only [placeBlocks, List.getElem_cons_zero, blocksEnd]
      refine ⟨hn, hend, fun j hj hij => ?_⟩
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact (placeBlocks_spec _ ws j (by simpa using hj)).1
    | succ i =>
      have rest := placeBlocks_spec (nextMultiple cursor w + w) ws i (by simpa using hi)
      simp only [placeBlocks, List.getElem_cons_succ, blocksEnd]
      refine ⟨by omega, rest.2.1, fun j hj hij => ?_⟩
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact rest.2.2 j (by simpa using hj) (by omega)

theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · next h => have : 1 ≤ 2 ^ 0 := Nat.le_refl _; omega
  · have := lt_two_pow_log2_succ (n - 1); omega

theorem le_two_pow_layoutBits (cursor : Nat) : cursor ≤ 2 ^ layoutBits cursor :=
  Nat.le_trans (le_two_pow_ceilLog2 cursor)
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

/-- **A chip's committed vectors fit its invocation, apart**: vector `id`'s columns end by
`2 ^ columnBits`, and before any later vector's start. -/
theorem Chip.columns_spec (chip : Chip) {id : Nat} (hid : id < chip.committedWidths.length) :
    chip.column id + chip.committedWidths.getD id 0 ≤ 2 ^ chip.columnBits ∧
      ∀ id', id < id' → id' < chip.committedWidths.length →
        chip.column id + chip.committedWidths.getD id 0 ≤ chip.column id' := by
  have hcol : ∀ k (hk : k < chip.committedWidths.length), chip.column k =
      (placeBlocks 0 chip.committedWidths)[k]'(by rw [length_placeBlocks]; exact hk) := by
    intro k hk
    have hk' : k < (placeBlocks 0 chip.committedWidths).length := by
      rw [length_placeBlocks]; exact hk
    simp only [Chip.column, Chip.columns, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk', Option.getD_some]
  have hw : ∀ k (hk : k < chip.committedWidths.length), chip.committedWidths.getD k 0 =
      chip.committedWidths[k] := by
    intro k hk; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have spec := placeBlocks_spec 0 chip.committedWidths id hid
  refine ⟨?_, fun id' hlt hid' => ?_⟩
  · rw [hcol id hid, hw id hid]
    exact Nat.le_trans spec.2.1 (le_two_pow_layoutBits _)
  · rw [hcol id hid, hw id hid, hcol id' hid']
    exact spec.2.2 id' hid' hlt

end Arithmetization
