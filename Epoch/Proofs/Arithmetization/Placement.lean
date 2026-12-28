import Epoch.Proofs.Arithmetization.Sound
import Epoch.Proofs.Arithmetization.Columns

/-!
# Every circuit compiles

`placeSpans` puts each span at a multiple of its alignment, after the spans before it, so the
spans are aligned, apart, and within the total (`placeSpans_spec`). The regions of a circuit are
placed by it, so they meet a chip system's conditions (`Circuit.valid`), and `Circuit.compile`
returns a system for every circuit (`Circuit.compile_eq_some`).
-/

namespace Arithmetization

open R1CS

/-! ## Placing spans -/

/-- One step of `placeSpans`: span `i` goes at the next multiple of its alignment. -/
def placeStep (spans : List (Nat × Nat)) (st : List Nat × Nat) (i : Nat) : List Nat × Nat :=
  (st.1.set i (nextMultiple st.2 (2 ^ (spans.getD i (0, 0)).1)),
    nextMultiple st.2 (2 ^ (spans.getD i (0, 0)).1) + (spans.getD i (0, 0)).2)

/-- The spans `done` are placed, in offsets and cursor `st`: each at a multiple of its
alignment, before the cursor, and apart from the others. -/
def Placed (spans : List (Nat × Nat)) (done : Nat → Prop) (st : List Nat × Nat) : Prop :=
  st.1.length = spans.length ∧ ∀ i, done i →
    2 ^ (spans.getD i (0, 0)).1 ∣ st.1.getD i 0 ∧
    st.1.getD i 0 + (spans.getD i (0, 0)).2 ≤ st.2 ∧
    ∀ j, done j → j ≠ i →
      st.1.getD i 0 + (spans.getD i (0, 0)).2 ≤ st.1.getD j 0 ∨
        st.1.getD j 0 + (spans.getD j (0, 0)).2 ≤ st.1.getD i 0

theorem getD_set_self {l : List Nat} {i : Nat} (a : Nat) (h : i < l.length) :
    (l.set i a).getD i 0 = a := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_ne {l : List Nat} {i k : Nat} (a : Nat) (h : i ≠ k) :
    (l.set i a).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem dvd_nextMultiple (cursor a : Nat) : 2 ^ a ∣ nextMultiple cursor (2 ^ a) := by
  unfold nextMultiple
  rw [ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos a))]
  exact Nat.dvd_mul_left _ _

theorem Placed.step {spans : List (Nat × Nat)} {done : Nat → Prop} {st : List Nat × Nat}
    (h : Placed spans done st) {i : Nat} (hi : i < spans.length) (hnew : ¬ done i) :
    Placed spans (fun k => done k ∨ k = i) (placeStep spans st i) := by
  obtain ⟨hlen, hdone⟩ := h
  have hle := le_nextMultiple st.2 (2 ^ (spans.getD i (0, 0)).1)
  have hself : ((placeStep spans st i).1).getD i 0 =
      nextMultiple st.2 (2 ^ (spans.getD i (0, 0)).1) := getD_set_self _ (hlen ▸ hi)
  have hother : ∀ k, done k → ((placeStep spans st i).1).getD k 0 = st.1.getD k 0 :=
    fun k hk => getD_set_ne _ fun e => hnew (e ▸ hk)
  refine ⟨by simp [placeStep, hlen], fun k hk => ?_⟩
  have hcur : (placeStep spans st i).2 =
      nextMultiple st.2 (2 ^ (spans.getD i (0, 0)).1) + (spans.getD i (0, 0)).2 := rfl
  rcases hk with hk | rfl
  · obtain ⟨hdvd, hbound, hapart⟩ := hdone k hk
    rw [hother k hk, hcur]
    refine ⟨hdvd, by omega, fun j hj hne => ?_⟩
    rcases hj with hj | rfl
    · rw [hother j hj]; exact hapart j hj hne
    · rw [hself]; exact .inl (by omega)
  · rw [hself, hcur]
    refine ⟨dvd_nextMultiple _ _, Nat.le_refl _, fun j hj hne => ?_⟩
    rcases hj with hj | rfl
    · rw [hother j hj]
      have := (hdone j hj).2.1
      exact .inr (by omega)
    · exact absurd rfl hne

theorem Placed.mono {spans : List (Nat × Nat)} {done done' : Nat → Prop} {st : List Nat × Nat}
    (h : Placed spans done st) (hd : ∀ k, done' k → done k) : Placed spans done' st :=
  ⟨h.1, fun i hi => ⟨(h.2 i (hd i hi)).1, (h.2 i (hd i hi)).2.1,
    fun j hj hne => (h.2 i (hd i hi)).2.2 j (hd j hj) hne⟩⟩

theorem Placed.foldl (spans : List (Nat × Nat)) : ∀ (order : List Nat) (done : Nat → Prop)
    (st : List Nat × Nat), order.Nodup → (∀ i ∈ order, i < spans.length ∧ ¬ done i) →
    Placed spans done st →
    Placed spans (fun k => done k ∨ k ∈ order) (order.foldl (placeStep spans) st)
  | [], _, _, _, _, h => h.mono fun k hk => hk.elim id (by simp)
  | i :: order, done, st, hnd, hmem, h => by
    rw [List.foldl_cons]
    obtain ⟨hni, hnd⟩ := List.nodup_cons.mp hnd
    have hi := hmem i List.mem_cons_self
    refine (Placed.foldl spans order _ _ hnd (fun j hj => ?_) (h.step hi.1 hi.2)).mono
      fun k hk => ?_
    · have := hmem j (List.mem_cons_of_mem _ hj)
      exact ⟨this.1, fun hd => hd.elim this.2 fun e => hni (e ▸ hj)⟩
    · rcases hk with hk | hk
      · exact .inl (.inl hk)
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inl (.inr rfl)
        · exact .inr hk

/-- `placeSpans`, as a fold of `placeStep`. -/
theorem placeSpans_eq (spans : List (Nat × Nat)) :
    placeSpans spans =
      ((((List.range spans.length).mergeSort fun i j =>
          (spans.getD j (0, 0)).1 ≤ (spans.getD i (0, 0)).1).foldl (placeStep spans)
          (List.replicate spans.length 0, 0)).1,
        max (ceilLog2 (((List.range spans.length).mergeSort fun i j =>
          (spans.getD j (0, 0)).1 ≤ (spans.getD i (0, 0)).1).foldl (placeStep spans)
          (List.replicate spans.length 0, 0)).2) ((spans.map (·.1)).foldl max 0)) := rfl

/-- **Spans are placed aligned, apart and within the total.** -/
theorem placeSpans_spec (spans : List (Nat × Nat)) (i : Nat) (hi : i < spans.length) :
    2 ^ (spans.getD i (0, 0)).1 ∣ (placeSpans spans).1.getD i 0 ∧
    (placeSpans spans).1.getD i 0 + (spans.getD i (0, 0)).2 ≤ 2 ^ (placeSpans spans).2 ∧
    ∀ j, j < spans.length → j ≠ i →
      (placeSpans spans).1.getD i 0 + (spans.getD i (0, 0)).2 ≤ (placeSpans spans).1.getD j 0 ∨
        (placeSpans spans).1.getD j 0 + (spans.getD j (0, 0)).2 ≤
          (placeSpans spans).1.getD i 0 := by
  rw [placeSpans_eq]
  generalize horder : ((List.range spans.length).mergeSort fun i j =>
    decide ((spans.getD j (0, 0)).1 ≤ (spans.getD i (0, 0)).1)) = order
  have hperm : order.Perm (List.range spans.length) := horder ▸ List.mergeSort_perm _ _
  have hmem : ∀ k, k < spans.length → k ∈ order := fun k hk =>
    hperm.mem_iff.mpr (List.mem_range.mpr hk)
  have h := Placed.foldl spans order (fun _ => False) (List.replicate spans.length 0, 0)
    (hperm.nodup_iff.mpr List.nodup_range)
    (fun k hk => ⟨List.mem_range.mp (hperm.mem_iff.mp hk), id⟩)
    ⟨by simp, fun _ hf => hf.elim⟩
  obtain ⟨hdvd, hbound, hapart⟩ := h.2 i (.inr (hmem i hi))
  refine ⟨hdvd, Nat.le_trans hbound (Nat.le_trans (le_two_pow_ceilLog2 _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))), fun j hj hne => ?_⟩
  exact hapart j (.inr (hmem j hj)) hne

/-! ## The regions are placed -/

theorem Tables.spans_length (T : Tables) (key : ChipLayout → Nat) :
    (T.spans key).length = T.layouts.size := by
  simp [Tables.spans]

theorem Tables.spans_getD (T : Tables) (key : ChipLayout → Nat) {r : Nat}
    (hr : r < T.layouts.size) :
    (T.spans key).getD r (0, 0) = (key T.layouts[r], T.count r * 2 ^ key T.layouts[r]) := by
  simp [Tables.spans, List.getD_eq_getElem?_getD, hr]

/-- The regions of tables are aligned, apart and within the total, in the words (`key` the
chips' `wordLog`) and in the gates (`gateLog`). -/
theorem Tables.spans_placed (T : Tables) (key : ChipLayout → Nat) {r : Nat}
    (hr : r < T.layouts.size) :
    2 ^ key T.layouts[r] ∣ (placeSpans (T.spans key)).1.getD r 0 ∧
    (placeSpans (T.spans key)).1.getD r 0 + T.count r * 2 ^ key T.layouts[r] ≤
      2 ^ (placeSpans (T.spans key)).2 ∧
    ∀ (j : Nat) (hj : j < T.layouts.size), j ≠ r →
      (placeSpans (T.spans key)).1.getD r 0 + T.count r * 2 ^ key T.layouts[r] ≤
          (placeSpans (T.spans key)).1.getD j 0 ∨
        (placeSpans (T.spans key)).1.getD j 0 + T.count j * 2 ^ key T.layouts[j] ≤
          (placeSpans (T.spans key)).1.getD r 0 := by
  have h := placeSpans_spec (T.spans key) r (by rw [Tables.spans_length]; exact hr)
  rw [Tables.spans_getD T key hr] at h
  refine ⟨h.1, h.2.1, fun j hj hne => ?_⟩
  have := h.2.2 j (by rw [Tables.spans_length]; exact hj) hne
  rw [Tables.spans_getD T key hj] at this
  exact this

theorem Tables.regions_wordBase (T : Tables) (ports : Array (List PortSpec)) {r : Nat}
    (hr : r < (T.regions ports).size) :
    ((T.regions ports)[r]).wordBase = (placeSpans (T.spans (·.wordLog))).1.getD r 0 := by
  simp [Tables.regions, Tables.spans]

theorem Tables.regions_gateBase (T : Tables) (ports : Array (List PortSpec)) {r : Nat}
    (hr : r < (T.regions ports).size) :
    ((T.regions ports)[r]).gateBase = (placeSpans (T.spans (·.gateLog))).1.getD r 0 := by
  simp [Tables.regions, Tables.spans]

/-- A region's words and gates, as its layout's. -/
theorem Tables.regions_sizes (T : Tables) (ports : Array (List PortSpec)) {r : Nat}
    (hr : r < (T.regions ports).size) :
    ((T.regions ports)[r]).chip.numWords =
        2 ^ (T.layouts[r]'(by rw [← Tables.regions_size T ports]; exact hr)).wordLog ∧
      ((T.regions ports)[r]).chip.numGates =
        2 ^ (T.layouts[r]'(by rw [← Tables.regions_size T ports]; exact hr)).gateLog := by
  have h := Tables.regions_chip T ports hr
  exact ⟨congrArg (fun c : R1CS.Chip => c.numWords) h,
    congrArg (fun c : R1CS.Chip => c.numGates) h⟩

/-- **Every circuit's regions and checks meet a chip system's conditions.** -/
theorem Circuit.valid (circuit : Circuit) :
    ChipSystem.Valid circuit.shape circuit.regions
      (ioChecksOf circuit.shape.publicWords circuit.regions circuit.checks) := by
  -- What each region is, by its number.
  have region : ∀ (r : Nat) (hr : r < circuit.regions.size),
      ∃ hl : r < circuit.tables.layouts.size,
        (circuit.regions[r]).chip.numWords = 2 ^ circuit.tables.layouts[r].wordLog ∧
        (circuit.regions[r]).chip.numGates = 2 ^ circuit.tables.layouts[r].gateLog ∧
        (circuit.regions[r]).invocations = circuit.tables.count r ∧
        (circuit.regions[r]).wordBase =
          (placeSpans (circuit.tables.spans (·.wordLog))).1.getD r 0 ∧
        (circuit.regions[r]).gateBase =
          (placeSpans (circuit.tables.spans (·.gateLog))).1.getD r 0 := fun r hr =>
    ⟨by rw [← Tables.regions_size circuit.tables circuit.ports]; exact hr,
      (Tables.regions_sizes circuit.tables circuit.ports hr).1,
      (Tables.regions_sizes circuit.tables circuit.ports hr).2,
      Tables.regions_invocations circuit.tables circuit.ports hr,
      Tables.regions_wordBase circuit.tables circuit.ports hr,
      Tables.regions_gateBase circuit.tables circuit.ports hr⟩
  have hwordLog : circuit.shape.wordLog = (placeSpans (circuit.tables.spans (·.wordLog))).2 := rfl
  have hgateLog : circuit.shape.gateLog = (placeSpans (circuit.tables.spans (·.gateLog))).2 := rfl
  refine ⟨fun reg hreg => ?_, fun reg hreg => ?_, fun reg hreg => ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hreg
    have hr : r < circuit.regions.size := by simpa using hr
    obtain ⟨hl, hw, hg, -, hwb, hgb⟩ := region r hr
    rw [Array.getElem_toList]
    unfold Region.Aligned
    rw [hw, hg, hwb, hgb]
    exact ⟨(Tables.spans_placed circuit.tables (·.wordLog) hl).1,
      (Tables.spans_placed circuit.tables (·.gateLog) hl).1⟩
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hreg
    have hr : r < circuit.regions.size := by simpa using hr
    obtain ⟨hl, hw, -, hinv, hwb, -⟩ := region r hr
    rw [Array.getElem_toList]
    unfold Region.FitsWitness Region.wordEnd
    rw [hw, hinv, hwb, hwordLog]
    exact (Tables.spans_placed circuit.tables (·.wordLog) hl).2.1
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hreg
    have hr : r < circuit.regions.size := by simpa using hr
    obtain ⟨hl, -, hg, hinv, -, hgb⟩ := region r hr
    rw [Array.getElem_toList]
    unfold Region.gateEnd Shape.numGates
    rw [hg, hinv, hgb, hgateLog]
    exact (Tables.spans_placed circuit.tables (·.gateLog) hl).2.1
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hlt => ?_
    have hi : i < circuit.regions.size := by simpa using hi
    have hj : j < circuit.regions.size := by simpa using hj
    obtain ⟨hli, hwi, -, hinvi, hwbi, -⟩ := region i hi
    obtain ⟨hlj, hwj, -, hinvj, hwbj, -⟩ := region j hj
    rw [Array.getElem_toList, Array.getElem_toList]
    unfold DisjointIntervals Region.wordEnd
    rw [hwi, hinvi, hwbi, hwj, hinvj, hwbj]
    exact (Tables.spans_placed circuit.tables (·.wordLog) hli).2.2 j hlj (Nat.ne_of_gt hlt)
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hlt => ?_
    have hi : i < circuit.regions.size := by simpa using hi
    have hj : j < circuit.regions.size := by simpa using hj
    obtain ⟨hli, -, hgi, hinvi, -, hgbi⟩ := region i hi
    obtain ⟨hlj, -, hgj, hinvj, -, hgbj⟩ := region j hj
    rw [Array.getElem_toList, Array.getElem_toList]
    unfold DisjointIntervals Region.gateEnd
    rw [hgi, hinvi, hgbi, hgj, hinvj, hgbj]
    exact (Tables.spans_placed circuit.tables (·.gateLog) hli).2.2 j hlj (Nat.ne_of_gt hlt)
  · show (ioChecksOf _ _ circuit.checks).size ≤ 2 ^ ceilLog2 circuit.checks.length
    simp only [ioChecksOf, List.size_toArray, List.length_map]
    exact le_two_pow_ceilLog2 _

/-- **Every circuit compiles**, to its chip system. -/
theorem Circuit.compile_eq_some (circuit : Circuit) :
    circuit.compile = some (circuit.system circuit.valid) := by
  rw [Circuit.compile_eq, checkedSystem]
  split
  · rfl
  · exact absurd circuit.valid ‹_›

end Arithmetization
