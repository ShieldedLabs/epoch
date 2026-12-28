import Epoch.Proofs.Arithmetization.Sound
import Epoch.Proofs.Arithmetization.Columns
import Epoch.Proofs.Arithmetization.Honest

/-!
# The compiler is complete

`Circuit.complete`: if a circuit's log holds in an environment whose committed vectors are those
the log declares, the witness of its columns satisfies the circuit's chip system: each frame's
columns hold its vectors' bits (`Tables.colsOf`), and each invocation's words hold its frame's
columns (`Circuit.witness`). The environment that witness gives (`Circuit.env`) is the one given,
so the soundness lemmas, which are equivalences, give the gates and the checks.

`Circuit.complete_of_honest`: so the witness generated for a program an honest prover can run
(`Honest`) satisfies the system it compiles to.
-/

namespace Arithmetization

open R1CS

/-! ## Frames and invocations -/

/-- The `k`th occurrence of `r` in a list is at some position. -/
theorem exists_take_count : ∀ (l : List Nat) (r k : Nat), k < l.count r →
    ∃ (f : Nat) (h : f < l.length), l[f] = r ∧ (l.take f).count r = k
  | [], r, k, h => by simp at h
  | x :: xs, r, k, h => by
    by_cases hx : x = r
    · subst hx
      cases k with
      | zero => exact ⟨0, by simp, rfl, by simp⟩
      | succ k =>
        obtain ⟨f, hf, e, hc⟩ := exists_take_count xs x k (by simpa using h)
        exact ⟨f + 1, by simpa using hf, by simpa using e, by simp [hc]⟩
    · obtain ⟨f, hf, e, hc⟩ := exists_take_count xs r k (by simpa [List.count_cons, hx] using h)
      exact ⟨f + 1, by simpa using hf, by simpa using e, by simp [hx, hc]⟩

/-- A later occurrence of a value has more occurrences before it. -/
theorem take_count_lt (l : List Nat) {f f' : Nat} (hlt : f < f') (hf' : f' < l.length)
    (e : l[f] = l[f']) : (l.take f).count l[f] < (l.take f').count l[f'] := by
  have := count_take_lt (l.take f') f (by simp; omega)
  have hmin : min f f' = f := Nat.min_eq_left (by omega)
  simp only [List.getElem_take, List.take_take, hmin] at this
  rw [← e]; exact this

section
variable (frames : List ChipBody)

theorem Tables.region_toList_length : (Tables.of frames).region.toList.length = frames.length := by
  simp [Tables.of]

theorem Tables.region_getD_toList {f : Nat} (hf : f < frames.length) :
    (Tables.of frames).region.getD f 0 =
      (Tables.of frames).region.toList[f]'(by rw [Tables.region_toList_length]; exact hf) := by
  simp [Tables.of, Array.getD, hf]

theorem Tables.invocation_getD {f : Nat} (hf : f < frames.length) :
    (Tables.of frames).invocation.getD f 0 =
      ((Tables.of frames).region.toList.take f).count ((Tables.of frames).region.getD f 0) := by
  simp [Tables.of, Array.getD, hf, List.getD_eq_getElem?_getD]

/-- **Every invocation of a region is a frame's.** -/
theorem Tables.frame_of {r k : Nat} (h : k < (Tables.of frames).count r) :
    ∃ f, f < frames.length ∧ (Tables.of frames).region.getD f 0 = r ∧
      (Tables.of frames).invocation.getD f 0 = k := by
  obtain ⟨f, hf, e, hc⟩ := exists_take_count _ r k h
  have hf' : f < frames.length := by rw [← Tables.region_toList_length frames]; exact hf
  have hreg := (Tables.region_getD_toList frames hf').trans e
  exact ⟨f, hf', hreg, by rw [Tables.invocation_getD frames hf', hreg, hc]⟩

/-- **Two frames of a region are different invocations of it.** -/
theorem Tables.frame_inj {f f' : Nat} (hf : f < frames.length) (hf' : f' < frames.length)
    (hne : f ≠ f')
    (hr : (Tables.of frames).region.getD f 0 = (Tables.of frames).region.getD f' 0) :
    (Tables.of frames).invocation.getD f 0 ≠ (Tables.of frames).invocation.getD f' 0 := by
  rw [Tables.invocation_getD frames hf, Tables.invocation_getD frames hf',
    Tables.region_getD_toList frames hf, Tables.region_getD_toList frames hf']
  rw [Tables.region_getD_toList frames hf, Tables.region_getD_toList frames hf'] at hr
  have hl := Tables.region_toList_length frames
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Nat.ne_of_lt (take_count_lt _ h (by omega) hr)
  · exact Nat.ne_of_gt (take_count_lt _ h (by omega) hr.symm)

end

/-! ## The columns of an environment -/

theorem Tables.lt_vectors {T : Tables} {f id : Nat} {x : Nat × Nat}
    (h : T.vector? f id = some x) : id < T.vectors f := by
  unfold Tables.vector? at h
  unfold Tables.vectors
  cases hr : T.region[f]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases hl : T.layouts[r]? with
    | none => simp only [hl] at h; cases h
    | some l => simp only [hl] at h ⊢; exact (Array.getElem?_eq_some_iff.mp h).1

/-- A column of a vector holds the vector's bit. -/
theorem Tables.colsOf_vector (frames : List ChipBody) (env : Env) {f id col w i : Nat}
    (hv : (Tables.of frames).vector? f id = some (col, w)) (hi : i < w) :
    (Tables.of frames).colsOf env f (col + i) = env (.vec f id) i := by
  have hf := Tables.lt_of_vector? frames hv
  rw [Bool.eq_iff_iff, Tables.colsOf, List.any_eq_true]
  constructor
  · rintro ⟨id', -, h⟩
    cases hv' : (Tables.of frames).vector? f id' with
    | none => rw [hv'] at h; cases h
    | some x =>
      obtain ⟨col', w'⟩ := x
      rw [hv'] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hid : id' = id
      · subst hid
        rw [hv] at hv'
        injection hv' with hv'
        injection hv' with h₁ h₂
        subst h₁
        simpa using h.2
      · rw [Tables.vector?_eq frames hf] at hv hv'
        have := (columns_apart frames[f]).apart id' id col' w' col w hid hv' hv
        omega
  · intro h
    refine ⟨id, List.mem_range.mpr (Tables.lt_vectors hv), ?_⟩
    rw [hv]
    simp [hi, h]

/-- **An environment is that of its columns**, if each bit it sets is a bit of a vector that has
columns. -/
theorem Tables.env_colsOf (frames : List ChipBody) (env : Env)
    (hcanon : ∀ f id i, env (.vec f id) i = true →
      ∃ col w, (Tables.of frames).vector? f id = some (col, w) ∧ i < w) :
    (Tables.of frames).env ((Tables.of frames).colsOf env) = env := by
  funext v
  cases v with
  | vec f id =>
    funext i
    show (match (Tables.of frames).vector? f id with
      | some (column, width) =>
        decide (i < width) && (Tables.of frames).colsOf env f (column + i)
      | none => false) = env (.vec f id) i
    cases hv : (Tables.of frames).vector? f id with
    | none =>
      cases h : env (.vec f id) i with
      | false => rfl
      | true =>
        obtain ⟨col, w, hv', -⟩ := hcanon f id i h
        rw [hv] at hv'; cases hv'
    | some x =>
      obtain ⟨col, w⟩ := x
      by_cases hi : i < w
      · simp only [hi, decide_true, Bool.true_and]
        exact Tables.colsOf_vector frames env hv hi
      · simp only [hi, decide_false, Bool.false_and]
        cases h : env (.vec f id) i with
        | false => rfl
        | true =>
          obtain ⟨col', w', hv', hi'⟩ := hcanon f id i h
          rw [hv] at hv'
          injection hv' with hv'
          injection hv' with h₁ h₂
          omega

/-! ## The witness of columns -/

/-- An invocation's words are within its region's. -/
theorem slot_le {inv invs n : Nat} (h : inv < invs) : inv * n + n ≤ invs * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

section
variable (circuit : Circuit)
  (h : ChipSystem.Valid circuit.shape circuit.regions
    (ioChecksOf circuit.shape.publicWords circuit.regions circuit.checks))

/-- **The witness of columns holds them**: a frame's columns in it are the columns given, within
the words of the frame's chip. -/
theorem Circuit.cols_witness (cols : Nat → Nat → Bool) {f : Nat}
    (hf : f < circuit.frameChips.length) {c : Nat}
    (hc : c / 64 < 2 ^ circuit.frameChips[f].layout.wordLog) :
    circuit.cols (circuit.system h) (circuit.witness (circuit.system h) cols) f c = cols f c := by
  obtain ⟨hr, hi, hchip, hcols⟩ := circuit.frame_region h hf
  rw [hcols]
  have hwl : ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip.wordLog =
      circuit.frameChips[f].layout.wordLog := by rw [hchip]; rfl
  have hc' : c / 64 <
      2 ^ ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip.wordLog := by
    rw [hwl]; exact hc
  have hnum : c / 64 <
      ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip.numWords := hc'
  unfold columnBit
  split
  case isFalse hn => exact absurd hc' hn
  show (circuit.witness (circuit.system h) cols ⟨_, _⟩).getLsbD (c % 64) = _
  have hlane := getLsbD_pack64 (fun lane : Lane => (List.range circuit.frameChips.length).any
    fun f' =>
      match (circuit.system h).regions[circuit.tables.region.getD f' 0]? with
      | some reg =>
        decide (reg.wordBase + circuit.tables.invocation.getD f' 0 * reg.chip.numWords ≤
            ((circuit.system h).regions[circuit.tables.region.getD f 0]).wordBase +
              circuit.tables.invocation.getD f 0 *
                ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip.numWords +
              c / 64 ∧
            ((circuit.system h).regions[circuit.tables.region.getD f 0]).wordBase +
              circuit.tables.invocation.getD f 0 *
                ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip.numWords +
              c / 64 <
              reg.wordBase + circuit.tables.invocation.getD f' 0 * reg.chip.numWords +
                reg.chip.numWords) &&
          cols f' (64 * (((circuit.system h).regions[circuit.tables.region.getD f 0]).wordBase +
              circuit.tables.invocation.getD f 0 *
                ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip.numWords +
              c / 64 -
            (reg.wordBase + circuit.tables.invocation.getD f' 0 * reg.chip.numWords)) + lane.val)
      | none => false) ⟨c % 64, Nat.mod_lt _ (by decide)⟩
  refine hlane.trans ?_
  rw [Bool.eq_iff_iff, List.any_eq_true]
  have hsome : (circuit.system h).regions[circuit.tables.region.getD f 0]? =
      some ((circuit.system h).regions[circuit.tables.region.getD f 0]) :=
    Array.getElem?_eq_getElem hr
  constructor
  · rintro ⟨f', hf', hbit⟩
    have hf' := List.mem_range.mp hf'
    obtain ⟨hr', hi', -, -⟩ := circuit.frame_region h hf'
    rw [Array.getElem?_eq_getElem hr'] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    obtain ⟨⟨hlo, hhi⟩, hbit⟩ := hbit
    have hslot := slot_le (n := ((circuit.system h).regions[circuit.tables.region.getD f 0]
      ).chip.numWords) hi
    have hslot' := slot_le (n := ((circuit.system h).regions[circuit.tables.region.getD f' 0]
      ).chip.numWords) hi'
    by_cases hff : f' = f
    · subst hff
      rw [show ∀ a : Nat, a + c / 64 - a = c / 64 from fun a => by omega,
        Nat.div_add_mod] at hbit
      exact hbit
    · exfalso
      by_cases hrr : circuit.tables.region.getD f' 0 = circuit.tables.region.getD f 0
      · have hinv := Tables.frame_inj circuit.frameChips hf' hf hff hrr
        have hinv : circuit.tables.invocation.getD f' 0 ≠ circuit.tables.invocation.getD f 0 :=
          hinv
        simp only [hrr] at hlo hhi
        rcases Nat.lt_or_gt_of_ne hinv with hlt | hlt
        · have := slot_le (n := ((circuit.system h).regions[circuit.tables.region.getD f 0]
            ).chip.numWords) hlt
          omega
        · have := slot_le (n := ((circuit.system h).regions[circuit.tables.region.getD f 0]
            ).chip.numWords) hlt
          omega
      · have hpair := List.pairwise_iff_getElem.mp (circuit.system h).wordsDisjoint
        rcases Nat.lt_or_gt_of_ne hrr with hlt | hlt
        · have := hpair _ _ (by simpa using hr') (by simpa using hr) hlt
          simp only [Array.getElem_toList, DisjointIntervals, Region.wordEnd] at this
          omega
        · have := hpair _ _ (by simpa using hr) (by simpa using hr') hlt
          simp only [Array.getElem_toList, DisjointIntervals, Region.wordEnd] at this
          omega
  · intro hbit
    refine ⟨f, List.mem_range.mpr hf, ?_⟩
    rw [hsome]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
    rw [show ∀ a : Nat, a + c / 64 - a = c / 64 from fun a => by omega,
      Nat.div_add_mod]
    exact hbit

/-- **The environment of the witness of an environment's columns is the environment**, if each
bit it sets is one the log declares. -/
theorem Circuit.env_witness (env : Env)
    (hcanon : ∀ f id i, env (.vec f id) i = true →
      ∃ col w, circuit.tables.vector? f id = some (col, w) ∧ i < w) :
    circuit.env (circuit.system h)
      (circuit.witness (circuit.system h) (circuit.tables.colsOf env)) = env := by
  refine Eq.trans ?_ (Tables.env_colsOf circuit.frameChips env hcanon)
  funext v
  cases v with
  | vec f id =>
    funext i
    show (match circuit.tables.vector? f id with
      | some (column, width) => decide (i < width) && circuit.cols _ _ f (column + i)
      | none => false) =
      (match circuit.tables.vector? f id with
      | some (column, width) => decide (i < width) && circuit.tables.colsOf env f (column + i)
      | none => false)
    cases hv : circuit.tables.vector? f id with
    | none => rfl
    | some x =>
      obtain ⟨col, w⟩ := x
      by_cases hi : i < w
      · simp only [hi, decide_true, Bool.true_and]
        have hf := Tables.lt_of_vector? circuit.frameChips hv
        refine circuit.cols_witness h _ hf ?_
        have hv' : circuit.frameChips[f].columns.columns[id]? = some (col, w) := by
          rw [← Tables.vector?_eq circuit.frameChips hf]; exact hv
        have hb := (columns_apart circuit.frameChips[f]).bound id col w hv'
        have hb : col + w ≤ circuit.frameChips[f].layout.usedColumns := hb
        have := le_two_pow_ceilLog2 ((circuit.frameChips[f].layout.usedColumns + 63) / 64)
        have := Nat.pow_le_pow_right (n := 2) (by decide)
          (Nat.le_max_right 1 (ceilLog2 ((circuit.frameChips[f].layout.usedColumns + 63) / 64)))
        unfold ChipLayout.wordLog
        omega
      · simp only [hi, decide_false, Bool.false_and]

/-- A bit of a public word is a bit of a vector that has columns. -/
theorem Circuit.vector_of_public {id i : Nat} (hid : id < circuit.publicWords) (hi : i < 64) :
    ∃ col w, circuit.tables.vector? 0 id = some (col, w) ∧ i < w := by
  have hid' : id < circuit.root.inputs.length := by simpa [Circuit.root] using hid
  obtain ⟨col, hcol⟩ := (columns_declared circuit.root (by
    simpa [Circuit.root] using circuit.numbered)).1 id hid'
  refine ⟨col, 64, (Tables.vector?_eq circuit.frameChips (by simp [Circuit.frameChips]) id).trans
    (hcol.trans ?_), hi⟩
  simp [Circuit.root]

/-- A bit the log declares is a bit of a vector that has columns. -/
theorem Circuit.vector_of_declared {f id i : Nat}
    (hd : Entry.Declared 0 circuit.log f id i) :
    ∃ col w, circuit.tables.vector? f id = some (col, w) ∧ i < w := by
  obtain ⟨w, hmem, hi⟩ := hd
  have hroot : 0 < circuit.frameChips.length := by simp [Circuit.frameChips]
  rcases mem_declsAll 0 circuit.log (f, id, w) hmem with ⟨h₁, h₂⟩ | ⟨fc, hfc, h₁, h₂⟩
  · have h₁ : f = 0 := h₁
    subst h₁
    obtain ⟨col, hcol⟩ := (columns_declared circuit.root (by
      simpa [Circuit.root] using circuit.numbered)).2 (id, w) h₂
    exact ⟨col, w, (Tables.vector?_eq circuit.frameChips hroot id).trans hcol, hi⟩
  · have h₁ : f = fc.1 := h₁
    subst h₁
    obtain ⟨hf, e⟩ := circuit.frameChips_of_mem hfc
    obtain ⟨hi', hnum⟩ := circuit.numbered
    have hdecl := columns_declared fc.2 (numbered_framesAll 0 circuit.log _ hi' hnum fc hfc)
    have hv := Tables.vector?_eq circuit.frameChips hf id
    rw [e] at hv
    rcases h₂ with ⟨j, hj, e₂⟩ | h₂
    · obtain ⟨col, hcol⟩ := hdecl.1 j hj
      injection e₂ with e₁ e₂
      subst e₁ e₂
      exact ⟨col, _, hv.trans hcol, hi⟩
    · obtain ⟨col, hcol⟩ := hdecl.2 (id, w) h₂
      exact ⟨col, w, hv.trans hcol, hi⟩

/-- **The compiler is complete.** If the circuit's log holds in an environment in which the
circuit's own first vectors are the public input's words, and whose other committed vectors'
bits are those the log declares, the witness of the environment's columns satisfies the
circuit's chip system on the public input. -/
theorem Circuit.complete (pub : PublicInput (circuit.system h).publicWords) (env : Env)
    (hlog : Entry.HoldsAll env circuit.log)
    (hpub : ∀ j < circuit.publicWords, ∀ i < 64, env (.vec 0 j) i = publicBit pub j i)
    (hcanon : ∀ f id i, env (.vec f id) i = true →
      (f = 0 ∧ id < circuit.publicWords ∧ i < 64) ∨ Entry.Declared 0 circuit.log f id i) :
    (circuit.system h).Satisfies pub
      (circuit.witness (circuit.system h) (circuit.tables.colsOf env)) := by
  have henv := circuit.env_witness h env fun f id i ht => by
    rcases hcanon f id i ht with ⟨rfl, hid, hi⟩ | hd
    · exact circuit.vector_of_public hid hi
    · exact circuit.vector_of_declared hd
  generalize circuit.witness (circuit.system h) (circuit.tables.colsOf env) = W at henv ⊢
  obtain ⟨hrows, hcopies, hframes⟩ :=
    (holdsAll_iff env 0 circuit.log).mp (by simpa using hlog)
  replace hcopies : ∀ c ∈ circuit.copies, c.Holds env := (joinCopies_holds env _).mpr hcopies
  -- Each frame's rows hold.
  have hframe : ∀ (f : Nat) (hf : f < circuit.frameChips.length),
      Entry.RowsHold (env.shift f).own circuit.frameChips[f].body := by
    intro f hf
    cases f with
    | zero => simpa [Circuit.frameChips, Circuit.root] using hrows
    | succ j =>
      have hj : j < (Entry.framesAll 0 circuit.log).length := by
        simpa [Circuit.frameChips] using hf
      have := hframes _ (List.getElem_mem hj)
      rw [circuit.framesAll_fst hj] at this
      simpa [Circuit.frameChips] using this
  refine ((circuit.system h).satisfies_iff pub W).mpr ⟨fun r i => ?_, fun check hcheck => ?_⟩
  · -- The gates of each invocation hold: it is a frame's.
    obtain ⟨r, hr⟩ := r
    obtain ⟨i, hi⟩ := i
    have hcount : i < circuit.tables.count r := by
      have := Tables.regions_invocations circuit.tables circuit.ports hr
      exact this ▸ hi
    obtain ⟨f, hf, hreg, hinv⟩ := Tables.frame_of circuit.frameChips hcount
    subst hreg hinv
    obtain ⟨hr', hi', hchip, hcols⟩ := circuit.frame_region h hf
    refine (gatesHold_of_eq hchip _).mpr fun row hrow => ?_
    have := (Tables.rowsHold_frame circuit.frameChips (circuit.cols (circuit.system h) W)
      hf).mp (by
        have e : (Tables.of circuit.frameChips).env (circuit.cols (circuit.system h) W) =
            env := henv
        rw [e]; exact hframe f hf) row hrow
    have e : circuit.cols (circuit.system h) W f = columnBit _ := funext (hcols W)
    rw [e] at this
    exact this
  · -- Each check is zero.
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp
      (show check ∈ circuit.checks.map (·.toIOCheck _ _) from hcheck)
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [evalIOCheck_lane _ _ _ _ hk, BitVec.getLsbD_zero]
    rcases List.mem_append.mp hraw with hraw | hraw
    · -- A public word's check: the circuit's own word is the public word.
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hraw
      have hj := List.mem_range.mp hj
      rw [circuit.publicCheck_lane h pub W hj hk, henv, hpub j hj k hk, Bool.xor_self]
    · obtain ⟨c, hc, hraw⟩ := List.mem_flatMap.mp hraw
      obtain ⟨⟨low, high⟩, hchunk, rfl⟩ := List.mem_map.mp hraw
      rw [check_lane circuit.tables circuit.ports (circuit.cols (circuit.system h) W)
        (publicBit pub) _ c _ _ _
        fun p hp f spec hport =>
          circuit.portBit_eq h W (List.mem_append_right _ hc) hchunk hp hport hk]
      have e : circuit.tables.env (circuit.cols (circuit.system h) W) = env := henv
      rw [e]
      by_cases hlt : low + k < high
      · have hhigh : high ≤ c.width := by
          obtain ⟨j, -, hj⟩ := List.mem_map.mp hchunk
          injection hj with h₁ h₂
          omega
        simp only [hlt, decide_true, Bool.true_and]
        exact hcopies c hc (low + k) (by omega)
      · simp [hlt]

end

/-- The environment an honest prover's run fills: the generated witness is that of its
columns, the log and the judgment's `post` hold in it, its first vectors are the public
input's, and every bit it sets is the public input's or one the log declares. -/
theorem Circuit.env_of_honest {α : Type} (publicWords : Nat)
    (program : Vector (Value 64) publicWords → CircuitM α)
    (h : ChipSystem.Valid (Circuit.of publicWords program).shape
      (Circuit.of publicWords program).regions
      (ioChecksOf (Circuit.of publicWords program).shape.publicWords
        (Circuit.of publicWords program).regions (Circuit.of publicWords program).checks))
    (pub : PublicInput ((Circuit.of publicWords program).system h).publicWords)
    {S : α → Counters → Prop} {Q : α → Env → Prop} {ps : List Bits}
    (hh : Honest (program (publicValues publicWords)) (Circuit.start publicWords)
      (fun e => ∀ j : Fin publicWords, wordOf e (publicValues publicWords)[j] = pub j) S Q ps) :
    ∃ env : Env,
      (Circuit.of publicWords program).generate ((Circuit.of publicWords program).system h)
          pub ps =
        (Circuit.of publicWords program).witness ((Circuit.of publicWords program).system h)
          ((Circuit.of publicWords program).tables.colsOf env) ∧
      Entry.HoldsAll env (Circuit.of publicWords program).log ∧
      Q ((program (publicValues publicWords)).run (Circuit.start publicWords)).1 env ∧
      (∀ j < publicWords, ∀ i < 64, env (.vec 0 j) i = publicBit pub j i) ∧
      ∀ f id i, env (.vec f id) i = true → (f = 0 ∧ id < publicWords ∧ i < 64) ∨
        Entry.Declared 0 (Circuit.of publicWords program).log f id i := by
  have hstart : ∀ id i, startEnv pub (.vec 0 id) i = true → id < publicWords ∧ i < 64 := by
    intro id i ht
    have ht : publicBit pub id i = true := ht
    unfold publicBit at ht
    split at ht
    · assumption
    · cases ht
  obtain ⟨-, -, hfill⟩ := hh Nat.zero_lt_one
  obtain ⟨env, hrun, hag, -, hb, hst⟩ := hfill (startEnv pub) []
    (fun v hv i => by
      cases v with
      | vec frame id =>
        cases frame with
        | succ frame => rfl
        | zero =>
          cases ht : startEnv pub (.vec 0 id) i with
          | false => rfl
          | true => exact absurd (Var.below_own (hstart id i ht).1) hv)
    (fun e he j => by
      rw [Fin.getElem_fin, publicValues_getElem j.isLt, wordOf_whole,
        ← he (.vec 0 j.val) (Var.below_own j.isLt)]
      exact toWord_publicBit pub j)
  rw [List.append_nil] at hrun
  refine ⟨env, ?_, (hst env (Env.Agree.refl _ env)).1, (hst env (Env.Agree.refl _ env)).2,
    fun j hj i _ => congrFun (hag (.vec 0 j) (Var.below_own hj)).symm i, fun f id i ht => ?_⟩
  · show Circuit.witness _ _ (Tables.colsOf _ (Entry.fillAll (startEnv pub) ps
      ((program (publicValues publicWords)).run (Circuit.start publicWords)).2.2).1) = _
    rw [hrun]
  · rcases hb f id i ht with hset | hd
    · cases f with
      | zero => exact .inl ⟨rfl, hstart id i hset⟩
      | succ f => cases hset
    · exact .inr hd

/-- **The witness of a program an honest prover can run satisfies its system.** If an honest
prover can run the program on the private inputs `ps`, where its public words are the public
input's, then the witness generated from the public input and `ps` satisfies the chip system
of the program's circuit. -/
theorem Circuit.complete_of_honest {α : Type} (publicWords : Nat)
    (program : Vector (Value 64) publicWords → CircuitM α)
    (h : ChipSystem.Valid (Circuit.of publicWords program).shape
      (Circuit.of publicWords program).regions
      (ioChecksOf (Circuit.of publicWords program).shape.publicWords
        (Circuit.of publicWords program).regions (Circuit.of publicWords program).checks))
    (pub : PublicInput ((Circuit.of publicWords program).system h).publicWords)
    {S : α → Counters → Prop} {Q : α → Env → Prop} {ps : List Bits}
    (hh : Honest (program (publicValues publicWords)) (Circuit.start publicWords)
      (fun e => ∀ j : Fin publicWords, wordOf e (publicValues publicWords)[j] = pub j) S Q ps) :
    ((Circuit.of publicWords program).system h).Satisfies pub
      ((Circuit.of publicWords program).generate ((Circuit.of publicWords program).system h)
        pub ps) := by
  obtain ⟨env, hgen, hlog, -, hpub, hcanon⟩ :=
    Circuit.env_of_honest publicWords program h pub hh
  rw [hgen]
  exact Circuit.complete (Circuit.of publicWords program) h pub env hlog hpub hcanon

/-- **What an honest run's judgment says of its result holds in the environment of the witness
generated:** the witness holds what the prover put in it. -/
theorem Circuit.post_of_honest {α : Type} (publicWords : Nat)
    (program : Vector (Value 64) publicWords → CircuitM α)
    (h : ChipSystem.Valid (Circuit.of publicWords program).shape
      (Circuit.of publicWords program).regions
      (ioChecksOf (Circuit.of publicWords program).shape.publicWords
        (Circuit.of publicWords program).regions (Circuit.of publicWords program).checks))
    (pub : PublicInput ((Circuit.of publicWords program).system h).publicWords)
    {S : α → Counters → Prop} {Q : α → Env → Prop} {ps : List Bits}
    (hh : Honest (program (publicValues publicWords)) (Circuit.start publicWords)
      (fun e => ∀ j : Fin publicWords, wordOf e (publicValues publicWords)[j] = pub j) S Q ps) :
    Q ((program (publicValues publicWords)).run (Circuit.start publicWords)).1
      ((Circuit.of publicWords program).env ((Circuit.of publicWords program).system h)
        ((Circuit.of publicWords program).generate ((Circuit.of publicWords program).system h)
          pub ps)) := by
  obtain ⟨env, hgen, -, hpost, -, hcanon⟩ :=
    Circuit.env_of_honest publicWords program h pub hh
  rw [hgen, (Circuit.of publicWords program).env_witness h env fun f id i ht => by
    rcases hcanon f id i ht with ⟨rfl, hid, hi⟩ | hd
    · exact (Circuit.of publicWords program).vector_of_public hid hi
    · exact (Circuit.of publicWords program).vector_of_declared hd]
  exact hpost

end Arithmetization
