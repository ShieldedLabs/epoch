import Epoch.Proofs.Arithmetization.Checks
import Epoch.Proofs.Arithmetization.Columns

/-!
# The compiler is sound

`Circuit.sound`: if a witness satisfies a circuit's chip system, the circuit's log holds in the
environment the witness gives (`Circuit.env`): each frame's committed vectors are the columns of
its invocation; and the circuit's own first vectors hold the public input's words
(`Circuit.sound_public`).

With a program's specification (`Spec`), which says what its result means wherever its log
holds, this is a circuit's soundness; nothing else about the compiler is used.
-/

namespace Arithmetization

open R1CS

/-! ## Regions -/

theorem Tables.regions_size (T : Tables) (ports : Array (List PortSpec)) :
    (T.regions ports).size = T.layouts.size := by
  simp [Tables.regions]

theorem Tables.regions_chip (T : Tables) (ports : Array (List PortSpec)) {r : Nat}
    (hr : r < (T.regions ports).size) :
    ((T.regions ports)[r]).chip =
      (T.layouts[r]'(by rw [← Tables.regions_size T ports]; exact hr)).lower
        (T.chips.getD r default).name (ports.getD r []) := by
  simp [Tables.regions]

theorem Tables.regions_invocations (T : Tables) (ports : Array (List PortSpec)) {r : Nat}
    (hr : r < (T.regions ports).size) : ((T.regions ports)[r]).invocations = T.count r := by
  simp [Tables.regions]

theorem gatesHold_of_eq {R : R1CS.Chip} {l : ChipLayout} {name : String} {ports : List PortSpec}
    (e : R = l.lower name ports) (w : Witness R.wordLog) :
    R.GatesHold w ↔ ∀ r ∈ l.rows, RowOK (columnBit w) r := by
  subst e; exact lower_gatesHold l name ports w

theorem numIO_of_eq {R : R1CS.Chip} {l : ChipLayout} {name : String} {ports : List PortSpec}
    (e : R = l.lower name ports) : R.numIO = ports.length := by
  subst e; exact lower_numIO l name ports

theorem io_of_eq {R : R1CS.Chip} {l : ChipLayout} {name : String} {ports : List PortSpec}
    (e : R = l.lower name ports) (w : Witness R.wordLog) (p : Fin R.numIO)
    (hp : p.val < ports.length) {k : Nat} (hk : k < 64) :
    (evalLocalOperand w (R.io p)).getLsbD k =
      (decide (ports[p.val].lane ≤ k ∧ k < ports[p.val].lane + ports[p.val].length) &&
        columnBit w (ports[p.val].column + (k - ports[p.val].lane))) := by
  subst e; exact lower_io l name ports w p hp hk

section
variable (circuit : Circuit)
  (h : ChipSystem.Valid circuit.shape circuit.regions
    (ioChecksOf circuit.shape.publicWords circuit.regions circuit.checks))

/-- **A frame's region and invocation**: they are among the system's, the region's chip is the
frame's chip lowered, and the frame's columns are the invocation's. -/
theorem Circuit.frame_region {f : Nat} (hf : f < circuit.frameChips.length) :
    ∃ (hr : circuit.tables.region.getD f 0 < (circuit.system h).regions.size)
      (hi : circuit.tables.invocation.getD f 0 <
        ((circuit.system h).regions[circuit.tables.region.getD f 0]).invocations),
      ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip =
          (circuit.frameChips[f].layout).lower
            (circuit.tables.chips.getD (circuit.tables.region.getD f 0) default).name
            (circuit.ports.getD (circuit.tables.region.getD f 0) []) ∧
        ∀ (W : Witness (circuit.system h).wordLog) (c : Nat),
          circuit.cols (circuit.system h) W f c =
            columnBit ((circuit.system h).sliceWitness W ⟨_, hr⟩ ⟨_, hi⟩) c := by
  have hreg := Tables.region_lt circuit.frameChips hf
  have hchip := Tables.chip_region circuit.frameChips hf
  have hlay := Tables.layout_region circuit.frameChips hreg
  have hinv := Tables.invocation_lt circuit.frameChips hf
  have hr : circuit.tables.region.getD f 0 < (circuit.tables.regions circuit.ports).size := by
    rw [Tables.regions_size]
    exact (Tables.layouts_size circuit.frameChips).symm ▸ hreg
  have hi : circuit.tables.invocation.getD f 0 <
      ((circuit.tables.regions circuit.ports)[circuit.tables.region.getD f 0]'hr).invocations := by
    rw [Tables.regions_invocations]; exact hinv
  refine ⟨hr, hi, ?_, ?_⟩
  · show ((circuit.tables.regions circuit.ports)[circuit.tables.region.getD f 0]'hr).chip = _
    rw [Tables.regions_chip, ← hchip]
    congr 1
  · intro W c
    show frameBit _ _ _ _ _ = _
    unfold frameBit
    split
    · split
      · rfl
      · exact absurd hi ‹_›
    · exact absurd hr ‹_›

/-- A satisfied system makes each frame's rows hold in the frame. -/
theorem Circuit.frame_rows (W : Witness (circuit.system h).wordLog)
    (hgates : ∀ (r : Fin (circuit.system h).regions.size)
      (i : Fin (circuit.system h).regions[r].invocations),
      (circuit.system h).regions[r].chip.GatesHold ((circuit.system h).sliceWitness W r i))
    {f : Nat} (hf : f < circuit.frameChips.length) :
    Entry.RowsHold ((circuit.env (circuit.system h) W).shift f).own
      circuit.frameChips[f].body := by
  obtain ⟨hr, hi, hchip, hcols⟩ := circuit.frame_region h hf
  have hrows := (gatesHold_of_eq hchip _).mp (hgates ⟨_, hr⟩ ⟨_, hi⟩)
  refine (Tables.rowsHold_frame circuit.frameChips _ hf).mpr fun r hr' => ?_
  have e : circuit.cols (circuit.system h) W f = columnBit _ := funext (hcols W)
  rw [e]
  exact hrows r hr'

/-- The `j`th frame the log reaches is frame `j + 1`. -/
theorem Circuit.framesAll_fst {j : Nat} (hj : j < (Entry.framesAll 0 circuit.log).length) :
    ((Entry.framesAll 0 circuit.log)[j]).1 = j + 1 := by
  have hfst := (Arithmetization.framesAll_fst 0 circuit.log 1 circuit.frames circuit.framed).1
  have hj' : j < ((Entry.framesAll 0 circuit.log).map (·.1)).length := by simpa using hj
  rw [← List.getElem_map (·.1) (l := Entry.framesAll 0 circuit.log) (h := hj')]
  simp [hfst]
  omega

/-- The chip of a frame the log reaches is at the frame's number. -/
theorem Circuit.frameChips_of_mem {fc : Nat × ChipBody}
    (hfc : fc ∈ Entry.framesAll 0 circuit.log) :
    ∃ hf : fc.1 < circuit.frameChips.length, circuit.frameChips[fc.1] = fc.2 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfc
  have e := circuit.framesAll_fst hj
  refine ⟨by rw [e]; simp [Circuit.frameChips]; omega, ?_⟩
  simp [Circuit.frameChips, e]

end

/-! ## Copy constraints -/

/-- A frame a port is read from is one of the frames. -/
theorem Tables.frame_lt_of_port? (frames : List ChipBody) {base low high : Nat}
    {p : Placement Var} {f : Nat} {spec : PortSpec}
    (hp : (Tables.of frames).port? base low high p = some (f, spec)) : f < frames.length := by
  obtain ⟨⟨frame, id⟩, sl, dl, len⟩ := p
  simp only [Tables.port?] at hp
  split at hp
  · cases hv : (Tables.of frames).vector? (base + frame) id with
    | none => rw [hv] at hp; cases hp
    | some cw =>
      rw [hv] at hp
      simp only at hp
      split at hp
      · cases hp; exact Tables.lt_of_vector? frames hv
      · cases hp
  · cases hp

/-- **A port a copy constraint reads is one of its region's ports.** -/
theorem Tables.port_mem (T : Tables) (publicWords : Nat) (copies : List Copy) {c : Copy}
    (hc : c ∈ (List.range publicWords).map publicCopy ++ copies)
    {low high : Nat} (hchunk : (low, high) ∈ chunks c.width) {p : Placement Var}
    (hp : p ∈ c.term.terms) {f : Nat} {spec : PortSpec}
    (hport : T.port? c.base low high p = some (f, spec)) (hr : T.region.getD f 0 < T.chips.size) :
    spec ∈ (T.ports publicWords copies).getD (T.region.getD f 0) [] := by
  have hreq : (f, spec) ∈ T.requests publicWords copies :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨(low, high), hchunk,
      List.mem_filterMap.mpr ⟨p, hp, hport⟩⟩⟩
  have hsize : T.region.getD f 0 < (T.ports publicWords copies).size := by
    simpa [Tables.ports] using hr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsize]
  simp only [Option.getD_some, Tables.ports, Array.getElem_ofFn]
  exact mem_foldl_addNew _ _ _ (.inr (List.mem_filterMap.mpr ⟨(f, spec), hreq, by simp⟩))

theorem portRef?_eq {regions : Array R1CS.Region} {r inv p : Nat} (hr : r < regions.size)
    (hi : inv < regions[r].invocations) (hp : p < regions[r].chip.numIO) :
    portRef? regions (r, inv, p) = some ⟨⟨r, hr⟩, ⟨inv, hi⟩, ⟨p, hp⟩⟩ := by
  simp [portRef?, hr, hi, hp]

section
variable (circuit : Circuit)
  (h : ChipSystem.Valid circuit.shape circuit.regions
    (ioChecksOf circuit.shape.publicWords circuit.regions circuit.checks))

/-- **What a port of a frame's region reads in the frame**: the frame's columns it names. -/
theorem Circuit.portBit_of_mem (W : Witness (circuit.system h).wordLog) {f : Nat}
    (hf : f < circuit.frameChips.length) {spec : PortSpec}
    (hmem : spec ∈ circuit.ports.getD (circuit.tables.region.getD f 0) []) {k : Nat}
    (hk : k < 64) :
    ChipSystem.portBit (circuit.system h) W
        (circuit.tables.region.getD f 0, circuit.tables.invocation.getD f 0,
          (circuit.ports.getD (circuit.tables.region.getD f 0) []).idxOf spec) k =
      (decide (spec.lane ≤ k ∧ k < spec.lane + spec.length) &&
        circuit.cols (circuit.system h) W f (spec.column + (k - spec.lane))) := by
  obtain ⟨hr, hi, hchip, hcols⟩ := circuit.frame_region h hf
  have hidx := List.idxOf_lt_length_of_mem hmem
  have hnum := numIO_of_eq hchip
  have hp' : (circuit.ports.getD (circuit.tables.region.getD f 0) []).idxOf spec <
      ((circuit.system h).regions[circuit.tables.region.getD f 0]).chip.numIO := by
    rw [hnum]; exact hidx
  rw [ChipSystem.portBit, portRef?_eq hr hi hp']
  simp only [Option.map_some, Option.getD_some, ChipSystem.evalPort, Fin.getElem_fin]
  rw [io_of_eq hchip _ ⟨_, hp'⟩ hidx hk, hcols W]
  simp only [List.getElem_idxOf hidx]

/-- **What a port of a copy constraint or of a public word's check reads**: the frame's columns
it names. -/
theorem Circuit.portBit_eq (W : Witness (circuit.system h).wordLog) {c : Copy}
    (hc : c ∈ (List.range circuit.publicWords).map publicCopy ++ circuit.copies)
    {low high : Nat} (hchunk : (low, high) ∈ chunks c.width)
    {p : Placement Var} (hp : p ∈ c.term.terms) {f : Nat} {spec : PortSpec}
    (hport : circuit.tables.port? c.base low high p = some (f, spec)) {k : Nat} (hk : k < 64) :
    ChipSystem.portBit (circuit.system h) W
        (circuit.tables.region.getD f 0, circuit.tables.invocation.getD f 0,
          (circuit.ports.getD (circuit.tables.region.getD f 0) []).idxOf spec) k =
      (decide (spec.lane ≤ k ∧ k < spec.lane + spec.length) &&
        circuit.cols (circuit.system h) W f (spec.column + (k - spec.lane))) :=
  have hf := Tables.frame_lt_of_port? circuit.frameChips hport
  circuit.portBit_of_mem h W hf (Tables.port_mem circuit.tables circuit.publicWords
    circuit.copies hc hchunk hp hport (Tables.region_lt circuit.frameChips hf)) hk

/-- A satisfied system makes each copy constraint hold. -/
theorem Circuit.copy_holds (pub : PublicInput (circuit.system h).publicWords)
    (W : Witness (circuit.system h).wordLog)
    (hchecks : ∀ check ∈ (circuit.system h).ioChecks.toList,
      (circuit.system h).evalIOCheck pub W check = 0#64)
    {c : Copy} (hc : c ∈ circuit.copies) :
    c.Holds (circuit.env (circuit.system h) W) := by
  intro i hi
  have hchunk : (64 * (i / 64), min c.width (64 * (i / 64) + 64)) ∈ chunks c.width :=
    List.mem_map.mpr ⟨i / 64, List.mem_range.mpr (by omega), rfl⟩
  have hk : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hmem : (circuit.tables.check circuit.ports c (64 * (i / 64))
      (min c.width (64 * (i / 64) + 64))).toIOCheck (circuit.system h).publicWords
        (circuit.system h).regions ∈ (circuit.system h).ioChecks.toList := by
    show _ ∈ (ioChecksOf _ _ circuit.checks).toList
    exact List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc,
      List.mem_map.mpr ⟨_, hchunk, rfl⟩⟩), rfl⟩
  have hzero := congrArg (·.getLsbD (i % 64)) (hchecks _ hmem)
  simp only [evalIOCheck_lane _ _ _ _ hk, BitVec.getLsbD_zero] at hzero
  rw [check_lane circuit.tables circuit.ports (circuit.cols (circuit.system h) W) (publicBit pub)
    _ c _ _ _ fun p hp f spec hport =>
      circuit.portBit_eq h W (List.mem_append_right _ hc) hchunk hp hport hk] at hzero
  have e : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  rw [e] at hzero
  have hlt : i < min c.width (64 * (i / 64) + 64) := by omega
  simpa [hlt, Circuit.env] using hzero

/-- **The check of a public word, in a witness**: lane `k` of the check of public word `j` is
bit `k` of the circuit's own vector `j`, XOR bit `k` of the public word. -/
theorem Circuit.publicCheck_lane (pub : PublicInput (circuit.system h).publicWords)
    (W : Witness (circuit.system h).wordLog) {j : Nat} (hj : j < circuit.publicWords)
    {k : Nat} (hk : k < 64) :
    (circuit.tables.publicCheck circuit.ports j).lane
        (ChipSystem.portBit (circuit.system h) W) (publicBit pub) k =
      (circuit.env (circuit.system h) W (.vec 0 j) k ^^ publicBit pub j k) :=
  Arithmetization.publicCheck_lane circuit.tables circuit.ports
    (circuit.cols (circuit.system h) W) (publicBit pub) _ j hk fun _ hp _ _ hport =>
      circuit.portBit_eq h W
        (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
        (show (0, 64) ∈ chunks 64 by decide) hp hport hk

/-- A satisfied system makes the circuit's own first vectors the public input's words. -/
theorem Circuit.public_holds (pub : PublicInput (circuit.system h).publicWords)
    (W : Witness (circuit.system h).wordLog)
    (hchecks : ∀ check ∈ (circuit.system h).ioChecks.toList,
      (circuit.system h).evalIOCheck pub W check = 0#64)
    {j : Nat} (hj : j < circuit.publicWords) {k : Nat} (hk : k < 64) :
    circuit.env (circuit.system h) W (.vec 0 j) k = publicBit pub j k := by
  have hmem : (circuit.tables.publicCheck circuit.ports j).toIOCheck
      (circuit.system h).publicWords (circuit.system h).regions ∈
        (circuit.system h).ioChecks.toList := by
    show _ ∈ (ioChecksOf _ _ circuit.checks).toList
    exact List.mem_map.mpr ⟨_, List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), rfl⟩
  have hzero := congrArg (·.getLsbD k) (hchecks _ hmem)
  simp only [evalIOCheck_lane _ _ _ _ hk, BitVec.getLsbD_zero] at hzero
  rw [circuit.publicCheck_lane h pub W hj hk] at hzero
  exact (xor_eq_false_iff _ _).mp hzero

/-- **The compiler is sound.** If a witness satisfies the circuit's chip system on a public
input, the circuit's log holds in the environment the witness gives. -/
theorem Circuit.sound (pub : PublicInput (circuit.system h).publicWords)
    (W : Witness (circuit.system h).wordLog) (hsat : (circuit.system h).Satisfies pub W) :
    Entry.HoldsAll (circuit.env (circuit.system h) W) circuit.log := by
  obtain ⟨hgates, hchecks⟩ := ((circuit.system h).satisfies_iff pub W).mp hsat
  have := (holdsAll_iff (circuit.env (circuit.system h) W) 0 circuit.log).mpr
    ⟨circuit.frame_rows h W hgates (f := 0) (by simp [Circuit.frameChips]),
      (joinCopies_holds _ _).mp fun c hc => circuit.copy_holds h pub W hchecks hc,
      fun fc hfc => by
        obtain ⟨hf, e⟩ := circuit.frameChips_of_mem hfc
        rw [← e]
        exact circuit.frame_rows h W hgates hf⟩
  simpa using this

/-- **The public words are the public input's.** If a witness satisfies the circuit's chip
system on a public input, the circuit's public word `j` holds the public input's word `j` in
the environment the witness gives. -/
theorem Circuit.sound_public (pub : PublicInput (circuit.system h).publicWords)
    (W : Witness (circuit.system h).wordLog) (hsat : (circuit.system h).Satisfies pub W)
    (j : Fin circuit.publicWords) :
    wordOf (circuit.env (circuit.system h) W) (publicValues circuit.publicWords)[j] = pub j := by
  obtain ⟨-, hchecks⟩ := ((circuit.system h).satisfies_iff pub W).mp hsat
  rw [Fin.getElem_fin, publicValues_getElem j.isLt, wordOf_whole, ← toWord_publicBit pub j]
  exact toWord_congr fun i hi => circuit.public_holds h pub W hchecks j.isLt hi

end

end Arithmetization
