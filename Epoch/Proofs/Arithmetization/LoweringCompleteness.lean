import Epoch.Proofs.Arithmetization.Lowering
import Epoch.Proofs.Arithmetization.Widths
import Epoch.Proofs.Arithmetization.Layout
import Epoch.Proofs.Lists

/-!
# Lowering is complete

The converse of `Circuit.lower_sound`: an assignment under which every invocation's chip holds,
every copy constraint holds and every public value is pinned is encoded as a witness that
satisfies the lowered chip system.
-/

namespace Arithmetization

open R1CS

/-! ## A chip -/

/-- **Lowering a chip is complete.** If a chip's constraints hold on the committed vectors an
invocation's words hold, the lowered chip's gates hold on them. -/
theorem lower_complete (chip : Chip) (name : String) (ports : List PortSpec)
    (w : Witness (chip.lower name ports).wordLog) (h : chip.Holds (chip.decode w)) :
    (chip.lower name ports).GatesHold w := by
  intro ⟨g, hg⟩
  have hg' : g < 2 ^ (chip.rowBits - 6) := hg
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_and]
  simp only [Chip.lower, getElem_gateOperands _ _ _ _ _ _ _ hg']
  rw [lane_operandOfForms (numWords := 2 ^ (chip.columnBits - 6)) w _ ⟨k, hk⟩,
    lane_operandOfForms (numWords := 2 ^ (chip.columnBits - 6)) w _ ⟨k, hk⟩,
    lane_operandOfForms (numWords := 2 ^ (chip.columnBits - 6)) w _ ⟨k, hk⟩]
  dsimp only
  simp only [Chip.rowForm]
  generalize hr : 64 * g + k = r
  cases hfind : chip.placedConstraints.find?
      (fun c => decide (c.row ≤ r) && decide (r < c.row + c.width)) with
  | none =>
    simp only [Option.map_none, Option.getD_none, Form.eval, Form.zero, xorColumns]
    rfl
  | some c =>
    simp only [Option.map_some, Option.getD_some]
    have hin : c.row ≤ r ∧ r < c.row + c.width := by
      have := List.find?_some hfind
      simpa using this
    have hmem := List.mem_of_find?_eq_some hfind
    -- The placed constraint is one of the chip's.
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hci' : ci < chip.andConstraints.length := by
      have := hci; rw [Chip.placedConstraints, length_placeConstraints] at this; exact this
    have hp : chip.placedConstraints[ci].toAndConstraint = chip.andConstraints[ci] :=
      placeConstraints_getElem 0 chip.andConstraints ci hci
    have hwidth : r - chip.placedConstraints[ci].row < chip.andConstraints[ci].width := by
      rw [← hp]; exact (by omega : r - chip.placedConstraints[ci].row <
        chip.placedConstraints[ci].width)
    have hrow := h chip.andConstraints[ci] (List.getElem_mem _) _ hwidth
    simp only [Chip.formTable, lookupForm_formTableRev, eval_formRev]
    rw [hp]
    exact hrow

/-- `lower_complete`, for a chip known to be a lowered one. -/
theorem gatesHold_of_eq {R : R1CS.Chip} {chip : Chip} {name : String} {ports : List PortSpec}
    (hR : R = chip.lower name ports) (w : Fin (2 ^ R.wordLog) → Word)
    (h : chip.Holds (chip.decode w)) : R.GatesHold w := by
  subst hR; exact lower_complete chip name ports w h

/-! ## Encoding an assignment -/

/-- The region and invocation of `C` whose words hold word `u`, the first if any. -/
def ownerOf (C : ChipSystem) (u : Nat) : Option (Nat × Nat) :=
  (List.range C.regions.size).findSome? fun r =>
    match C.regions[r]? with
    | some reg =>
      if reg.wordBase ≤ u ∧ u < reg.wordEnd then some (r, (u - reg.wordBase) / reg.chip.numWords)
      else none
    | none => none

/-- The bit an invocation's column `q` holds under assignment `a`: the bit of the committed
vector whose columns hold it, if any. -/
def columnValue (S : Circuit) (a : Assignment) (r inv q : Nat) : Bool :=
  let chip := (S.regions[r]!).chip
  ((List.range chip.committedWidths.length).findSome? fun id =>
    if chip.column id ≤ q ∧ q < chip.column id + chip.committedWidths.getD id 0 then
      some (a.vec ⟨r, inv, id⟩ (q - chip.column id))
    else none).getD false

/-- The witness of `C`, lowered from `S`, holding assignment `a`: each invocation vector's bits at
its columns. -/
def Circuit.encodeWitness (S : Circuit) (C : ChipSystem) (a : Assignment) : Witness C.wordLog :=
  fun u => pack64 fun lane => match ownerOf C u.val with
    | some (r, inv) => match C.regions[r]? with
      | some reg => columnValue S a r inv ((u.val - reg.wordBase - inv * reg.chip.numWords) * 64 +
          lane.val)
      | none => false
    | none => false

/-- The public input of `C` holding assignment `a`'s public bits. -/
def encodePublicBits (C : ChipSystem) (a : Assignment) : PublicInput C.publicWords :=
  fun j => pack64 fun i => a.pubBits j i

/-! ## What the encoding holds -/

/-- The first of a range that `f` finds something at. -/
theorem findSome?_range_of {β : Type} {f : Nat → Option β} {n k : Nat} {x : β} (hk : k < n)
    (hx : f k = some x) (hnone : ∀ j < k, f j = none) : (List.range n).findSome? f = some x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append]
    by_cases hkn : k < n
    · rw [ih hkn]; rfl
    · have : k = n := by omega
      subst this
      have : (List.range k).findSome? f = none := by
        rw [List.findSome?_eq_none_iff]
        intro j hj; exact hnone j (List.mem_range.mp hj)
      rw [this]; simp [hx]

theorem publicBits_encode (S : Circuit) {C : ChipSystem} (a : Assignment)
    (hsize : C.publicWords = S.publicWidths.size)
    (hpw : ∀ j (h : j < S.publicWidths.size), S.publicWidths[j] ≤ 64)
    (hpins : ∀ j i, (S.publicWidths[j]?.getD 0) ≤ i → a.pubBits j i = false) :
    publicBits C (encodePublicBits C a) = a.pubBits := by
  funext j i
  unfold publicBits
  split
  · next hj =>
    by_cases hi : i < 64
    · simp [encodePublicBits, getLsbD_pack64 _ ⟨i, hi⟩]
    · show BitVec.getLsbD _ i = _
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      refine (hpins j i ?_).symm
      have hj' : j < S.publicWidths.size := hsize ▸ hj
      simp only [Array.getElem?_eq_getElem hj', Option.getD_some]
      have := hpw j hj'; omega
  · next hj =>
    refine (hpins j i ?_).symm
    have : S.publicWidths.size ≤ j := by omega
    simp [Array.getElem?_eq_none this]

/-- Column `q` of invocation `inv` of region `r` holds bit `q - column id` of vector `id`, when
it lies in that vector's columns. -/
theorem columnValue_at (S : Circuit) (a : Assignment) {r inv id i : Nat}
    (hid : id < (S.regions[r]!).chip.committedWidths.length)
    (hi : i < (S.regions[r]!).chip.committedWidths.getD id 0) :
    columnValue S a r inv ((S.regions[r]!).chip.column id + i) = a.vec ⟨r, inv, id⟩ i := by
  unfold columnValue
  dsimp only
  rw [findSome?_range_of hid (x := a.vec ⟨r, inv, id⟩ i) (by
    simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, hi, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]) fun id' hlt => ?_]
  · rfl
  · have := ((S.regions[r]!).chip.columns_spec (Nat.lt_trans hlt hid)).2 id hlt hid
    simp only [show ¬ ((S.regions[r]!).chip.column id' ≤ (S.regions[r]!).chip.column id + i ∧
      (S.regions[r]!).chip.column id + i < (S.regions[r]!).chip.column id' +
        (S.regions[r]!).chip.committedWidths.getD id' 0) by omega, ↓reduceIte]

/-- The encoded word of region `r`'s invocation `inv` that holds column `c`, at `c`'s lane: the
assignment's bit there. -/
theorem encodeWitness_at (S : Circuit) (a : Assignment)
    (l : List (IOCheck S.publicWidths.size S.chipRegions))
    (hv : ChipSystem.Valid S.shape S.chipRegions l.toArray) {r inv c : Nat}
    (hr : r < S.chipRegions.size) (hinv : inv < S.chipRegions[r].invocations)
    (hcw : c / 64 < S.chipRegions[r].chip.numWords)
    (u : Fin (2 ^ (ChipSystem.ofValid S.shape S.chipRegions l.toArray hv).wordLog))
    (hu : u.val = S.chipRegions[r].wordBase + inv * S.chipRegions[r].chip.numWords + c / 64) :
    ((S.encodeWitness (ChipSystem.ofValid S.shape S.chipRegions l.toArray hv) a) u).getLsbD
      (c % 64) = columnValue S a r inv c := by
  simp only [Circuit.encodeWitness]
  rw [getLsbD_pack64 _ ⟨c % 64, Nat.mod_lt _ (by decide)⟩]
  dsimp only
  have hpos : 0 < S.chipRegions[r].chip.numWords := Nat.two_pow_pos _
  have hend : u.val < S.chipRegions[r].wordEnd := by
    have : (inv + 1) * S.chipRegions[r].chip.numWords ≤
        S.chipRegions[r].invocations * S.chipRegions[r].chip.numWords :=
      Nat.mul_le_mul_right _ hinv
    simp only [Region.wordEnd, Nat.succ_mul] at this ⊢; omega
  have hdiv : (u.val - S.chipRegions[r].wordBase) / S.chipRegions[r].chip.numWords = inv := by
    rw [show u.val - S.chipRegions[r].wordBase = c / 64 + inv * S.chipRegions[r].chip.numWords
      by omega, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hcw, Nat.zero_add]
  have howner : ownerOf (ChipSystem.ofValid S.shape S.chipRegions l.toArray hv) u.val =
      some (r, inv) := by
    unfold ownerOf
    refine findSome?_range_of hr ?_ fun r' hlt => ?_
    · show (match S.chipRegions[r]? with
        | some reg => if reg.wordBase ≤ u.val ∧ u.val < reg.wordEnd then
            some (r, (u.val - reg.wordBase) / reg.chip.numWords) else none
        | none => none) = _
      rw [Array.getElem?_eq_getElem hr]
      dsimp only
      simp only [show S.chipRegions[r].wordBase ≤ u.val by omega, hend, and_self, ↓reduceIte,
        hdiv]
    · show (match S.chipRegions[r']? with
        | some reg => if reg.wordBase ≤ u.val ∧ u.val < reg.wordEnd then
            some (r', (u.val - reg.wordBase) / reg.chip.numWords) else none
        | none => none) = _
      rw [Array.getElem?_eq_getElem (Nat.lt_trans hlt hr)]
      have hdis := List.pairwise_iff_getElem.mp hv.2.2.2.1 r' r
        (by simpa using Nat.lt_trans hlt hr) (by simpa using hr) hlt
      simp only [Array.getElem_toList] at hdis
      unfold DisjointIntervals at hdis
      dsimp only
      simp only [show ¬ (S.chipRegions[r'].wordBase ≤ u.val ∧
        u.val < S.chipRegions[r'].wordEnd) by omega, ↓reduceIte]
  rw [howner]
  show (match S.chipRegions[r]? with
    | some reg => columnValue S a r inv ((u.val - reg.wordBase - inv * reg.chip.numWords) * 64 +
        c % 64)
    | none => false) = _
  rw [Array.getElem?_eq_getElem hr]
  dsimp only
  rw [show (u.val - S.chipRegions[r].wordBase - inv * S.chipRegions[r].chip.numWords) * 64 +
    c % 64 = c by have := Nat.div_add_mod c 64; omega]

/-- **The encoding holds the assignment**: each invocation vector's bits below its width. -/
theorem vectorBits_encode (S : Circuit) {C : ChipSystem} (hC : S.lower = some C) (a : Assignment)
    {r inv id i : Nat} (hr : r < S.regions.size) (hinv : inv < (S.regions[r]!).invocations)
    (hid : id < (S.regions[r]!).chip.committedWidths.length)
    (hi : i < (S.regions[r]!).chip.committedWidths.getD id 0) :
    vectorBits S C (S.encodeWitness C a) ⟨r, inv, id⟩ i = a.vec ⟨r, inv, id⟩ i := by
  revert hC
  refine fun hC => S.lower_cases hC (motive := fun C =>
    vectorBits S C (S.encodeWitness C a) ⟨r, inv, id⟩ i = a.vec ⟨r, inv, id⟩ i) ?_
  intro l hv _ _
  have hr' : r < S.chipRegions.size := by rwa [size_chipRegions]
  have hinv' : inv < S.chipRegions[r].invocations := by rwa [chipRegions_invocations]
  have hwl : S.chipRegions[r].chip.wordLog = (S.regions[r]!).chip.columnBits - 6 := by
    rw [chipRegions_chip]; rfl
  have h6 : 6 ≤ (S.regions[r]!).chip.columnBits := six_le_layoutBits _
  -- The column, inside the invocation's words.
  have hfitcol := ((S.regions[r]!).chip.columns_spec hid).1
  have hc : (S.regions[r]!).chip.column id + i <
      2 ^ ((S.regions[r]!).chip.columnBits - 6) * 64 := by
    have : 2 ^ (S.regions[r]!).chip.columnBits =
        2 ^ ((S.regions[r]!).chip.columnBits - 6) * 64 := by
      rw [show 64 = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
    omega
  have hcw : ((S.regions[r]!).chip.column id + i) / 64 < 2 ^ S.chipRegions[r].chip.wordLog := by
    rw [hwl, Nat.div_lt_iff_lt_mul (by decide)]; exact hc
  simp only [vectorBits, ChipSystem.ofValid, hr', hinv', ↓reduceDIte, Chip.decode]
  unfold columnBit
  rw [dite_eq_left_of_eq_true (eq_true hcw)]
  simp only [Region.sliceWitness]
  rw [encodeWitness_at S a l hv hr' hinv' hcw _ rfl]
  exact columnValue_at S a hid hi

theorem forall₂_and_mem {α β : Type} {R : α → β → Prop} {Q : α → Prop} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → (∀ a ∈ l, Q a) →
      Forall₂ (fun a b => R a b ∧ Q a) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons hab rest, h =>
    .cons ⟨hab, h _ List.mem_cons_self⟩
      (forall₂_and_mem rest fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem xorList_eq_false : ∀ (l : List Bool), (∀ b ∈ l, b = false) → xorList l = false
  | [], _ => rfl
  | b :: bs, h => by
    simp only [xorList, h b List.mem_cons_self,
      xorList_eq_false bs fun x hx => h x (List.mem_cons_of_mem _ hx), Bool.xor_self]

theorem exists_of_forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → ∀ {b}, b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := exists_of_forall₂_mem_right rest h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- **Lowering a circuit is complete.** An assignment under which every invocation's chip
holds, every copy constraint holds, and each public value's bits above its width are zero is
encoded as a witness and public input that satisfy the chip system the circuit lowers to, if its
chips are well formed and its copy constraints read inside their vectors. -/
theorem Circuit.lower_complete (S : Circuit) {C : ChipSystem} (hC : S.lower = some C)
    (hwf : ∀ r (h : r < S.regions.size), (S.regions[r]).chip.WellFormed = true)
    (hfit : S.PlacementsFit = true)
    (hpw : ∀ j (h : j < S.publicWidths.size), S.publicWidths[j] ≤ 64)
    (a : Assignment)
    (hchips : ∀ r inv, r < S.regions.size → inv < (S.regions[r]!).invocations →
      (S.regions[r]!).chip.Holds fun id => a.vec ⟨r, inv, id⟩)
    (hcopies : ∀ c ∈ S.copyConstraints, c.Holds a.vec a.pubBits)
    (hpins : ∀ j i, (S.publicWidths[j]?.getD 0) ≤ i → a.pubBits j i = false) :
    C.Satisfies (encodePublicBits C a) (S.encodeWitness C a) := by
  have hpb := publicBits_encode S a (S.lower_publicWords hC) hpw hpins
  -- What a vector of an invocation reads, in range, is the assignment's.
  have hvb : ∀ r inv id i, r < S.regions.size → inv < (S.regions[r]!).invocations →
      i < (S.regions[r]!).chip.committedWidths.getD id 0 →
      vectorBits S C (S.encodeWitness C a) ⟨r, inv, id⟩ i = a.vec ⟨r, inv, id⟩ i := by
    intro r inv id i hr hinv hi
    have hid : id < (S.regions[r]!).chip.committedWidths.length := by
      rcases Nat.lt_or_ge id (S.regions[r]!).chip.committedWidths.length with h | h
      · exact h
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hi
    exact vectorBits_encode S hC a hr hinv hid hi
  revert hpb hvb
  refine S.lower_cases hC (motive := fun C =>
    publicBits C (encodePublicBits C a) = a.pubBits →
    (∀ r inv id i, r < S.regions.size → inv < (S.regions[r]!).invocations →
      i < (S.regions[r]!).chip.committedWidths.getD id 0 →
      vectorBits S C (S.encodeWitness C a) ⟨r, inv, id⟩ i = a.vec ⟨r, inv, id⟩ i) →
    C.Satisfies (encodePublicBits C a) (S.encodeWitness C a)) ?_
  intro l hv _ hl hpb hvb
  have hlist := forall₂_of_mapM_eq_some hl
  refine (ChipSystem.satisfies_iff _ _ _).mpr ⟨fun ⟨r, hr⟩ ⟨inv, hinv⟩ => ?_, fun ch hch => ?_⟩
  · -- Every invocation's gates hold: its chip holds on what its words hold.
    have hr' : r < S.regions.size := by rwa [size_chipRegions] at hr
    have hinv' : inv < (S.regions[r]!).invocations := by
      rw [← chipRegions_invocations S r hr]; exact hinv
    refine gatesHold_of_eq (chipRegions_chip S r hr) _ ?_
    have hdec : ∀ id, ∀ i < (S.regions[r]!).chip.committedWidths.getD id 0,
        (S.regions[r]!).chip.decode (ChipSystem.sliceWitness _ (S.encodeWitness _ a) ⟨r, hr⟩
          ⟨inv, hinv⟩) id i = a.vec ⟨r, inv, id⟩ i := by
      intro id i hi
      rw [← hvb r inv id i hr' hinv' hi]
      have hinvC : inv < S.chipRegions[r].invocations := hinv
      simp only [vectorBits, ChipSystem.ofValid, hr, hinvC, ↓reduceDIte]; rfl
    have hwf' : (S.regions[r]!).chip.WellFormed = true := by
      rw [getElem!_pos S.regions r hr']; exact hwf r hr'
    exact (Chip.holds_congr hwf' fun id i hi => (hdec id i hi).symm).mp (hchips r inv hr' hinv')
  · -- Every I/O check is zero, lane by lane.
    simp only [ChipSystem.ofValid] at hch
    obtain ⟨raw, hraw, hto⟩ := exists_of_forall₂_mem_right hlist hch
    obtain ⟨ports, bits, hports, hbits, rfl⟩ := toIOCheck?_spec hto
    apply BitVec.eq_of_getLsbD_eq
    intro row h64
    rw [evalIOCheck_getLsbD _ _ _ _ row, BitVec.getLsbD_zero,
      publicOperand_getLsbD _ bits raw.constant h64]
    -- The public bits a raw check places, read in the encoded public input.
    have hpubOf : ∀ (pbs : List (Nat × Nat × Nat)) (bs : List (Nat × LocalBitRef _)),
        pbs.mapM (publicRef? S.publicWidths.size) = some bs →
        xorList (bs.map fun (lane, ref) => decide (lane = row) &&
          ((encodePublicBits (ChipSystem.ofValid S.shape S.chipRegions l.toArray hv) a)
            ref.word).getLsbD ref.bit) =
        xorList (pbs.map fun (lane, word, bit) => decide (lane = row) && a.pubBits word bit) := by
      intro pbs bs hm
      rw [← map_eq_of_forall₂ (f := fun (lane, word, bit) =>
          decide (lane = row) && a.pubBits word bit) ?_ (forall₂_of_mapM_eq_some hm)]
      intro x b hxb
      obtain ⟨h1, h2, h3⟩ := publicRef?_spec hxb
      obtain ⟨lane, ⟨word, hword⟩, bit⟩ := b
      obtain ⟨lane', word', bit'⟩ := x
      simp only at h1 h2 h3
      subst h1 h2 h3
      rw [← hpb]
      simp [publicBits, hword]
    simp only [Circuit.rawChecks] at hraw
    rw [List.mem_append] at hraw
    rcases hraw with hraw | hraw
    · -- A copy constraint's check: its ports and public bits are its placements.
      obtain ⟨hPsize, hF⟩ := assignPorts_spec S.regions.size S.copyConstraints
      obtain ⟨c, hc, hpubBits, hconst, hrefs⟩ := exists_of_forall₂_mem_right hF hraw
      have hpub := hpubOf _ bits hbits
      rw [hpubBits, CopyConstraint.publicBits, xorList_publicBits] at hpub
      rw [hpub]
      have hport : xorList (ports.toArray.toList.map fun ref =>
          (ChipSystem.evalPort (ChipSystem.ofValid S.shape S.chipRegions l.toArray hv)
            (S.encodeWitness _ a) ref).getLsbD row) =
          termsAt a.vec c.committed row := by
        rw [List.toList_toArray, termsAt]
        have hcfit : ∀ p ∈ c.committed, p.sourceLow + p.length ≤
            ((S.regions[p.source.region]?).map
              (·.chip.committedWidths.getD p.source.committed 0)).getD 0 := fun p hp => by
          have := List.all_eq_true.mp (List.all_eq_true.mp hfit c hc) p hp
          simpa using this
        refine congrArg xorList (map_eq_of_forall₂ ?_ ((forall₂_and_mem hrefs hcfit).compose
          (forall₂_of_mapM_eq_some hports))).symm
        intro p ref ⟨rawRef, ⟨⟨h1, h2, h3⟩, hpfit⟩, href⟩
        obtain ⟨g1, g2, g3⟩ := portRef?_spec href
        obtain ⟨⟨r, hr⟩, ⟨inv, hi⟩, ⟨port, hport⟩⟩ := ref
        obtain ⟨rr, ri, rp⟩ := rawRef
        obtain ⟨⟨sr, si, committed⟩, sl, dl, len⟩ := p
        simp only at g1 g2 g3 h1 h2 h3
        subst g1 g2 g3 h1 h2
        have hp := h3 (by rw [hPsize, ← size_chipRegions]; exact hr)
        have hio := io_getLsbD_of_eq (chipRegions_chip S r hr)
          (ChipSystem.sliceWitness (ChipSystem.ofValid S.shape S.chipRegions l.toArray hv)
            (S.encodeWitness _ a) ⟨r, hr⟩ ⟨inv, hi⟩) ⟨port, hport⟩ hp h64
        refine (hio.trans ?_).symm
        simp only [Placement.bitAt, Placement.port]
        by_cases hwin : dl ≤ row ∧ row < dl + len
        · simp only [hwin]
          -- The placement reads inside its vector, where the encoding holds the assignment.
          have hr' : r < S.regions.size := by rwa [size_chipRegions] at hr
          have hinv' : inv < (S.regions[r]!).invocations := by
            rw [← chipRegions_invocations S r hr]; exact hi
          simp only [Array.getElem?_eq_getElem hr', Option.map_some, Option.getD_some] at hpfit
          rw [← getElem!_pos S.regions r hr'] at hpfit
          have hbit : sl + (row - dl) < (S.regions[r]!).chip.committedWidths.getD committed 0 := by
            omega
          rw [← hvb r inv committed _ hr' hinv' hbit]
          have hiC : inv < S.chipRegions[r].invocations := hi
          simp only [vectorBits, ChipSystem.ofValid, hr, hiC, ↓reduceDIte]; rfl
        · simp only [hwin, decide_false, Bool.false_and]
      rw [hport, hconst]
      have hholds := hcopies c hc row h64
      rw [hholds]
      cases c.constant.testBit row <;> cases termsAt a.pubBits c.publics row <;> simp
    · -- A pin's check: the public bits above the value's width, which are zero.
      simp only [pinChecks] at hraw
      obtain ⟨⟨w, j⟩, hmem, hpin⟩ := List.mem_filterMap.mp hraw
      split at hpin
      case isFalse => cases hpin
      case isTrue hw =>
      cases hpin
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hports
      subst hports
      have hj : S.publicWidths[j]? = some w := by
        have := List.mem_zipIdx_iff_getElem?.mp hmem
        simpa using this
      rw [hpubOf _ bits hbits]
      simp only [List.map_nil, xorList, Bool.xor_false, Nat.zero_testBit]
      refine xorList_eq_false _ fun b hb => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
      simp only [hpins j (w + t) (by simp [hj]), Bool.and_false]

end Arithmetization
