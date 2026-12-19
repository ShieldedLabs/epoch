import Epoch.Gadgets.Lookup
import Epoch.Proofs.Gadgets.FieldProduct
import Epoch.Proofs.Arithmetization.Widths
import Epoch.Proofs.Gadgets.FieldLimbs

/-!
# Reading a table of points, proved

Where the table chip's constraints hold, its outputs are the bits of the entry its digit names
(`outputs_spec`), for any table: nothing here evaluates one.
-/

namespace Gadgets.Lookup

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-! ## Masks -/

theorem maskOf_lt (p : Nat → Bool) : ∀ n : Nat, maskOf p n < 2 ^ n
  | 0 => by simp [maskOf]
  | n + 1 => by
    have ih := maskOf_lt p n
    rw [maskOf, Nat.pow_succ]
    split <;> omega

/-- Bit `l` of a mask is `p l`, below its length. -/
theorem testBit_maskOf (p : Nat → Bool) : ∀ n l : Nat,
    (maskOf p n).testBit l = (decide (l < n) && p l)
  | 0, l => by simp [maskOf]
  | n + 1, l => by
    have hlt := maskOf_lt p n
    have hform : maskOf p (n + 1) = 2 ^ n * (p n).toNat + maskOf p n := by
      rw [maskOf]; cases p n <;> simp <;> omega
    rw [hform, Nat.testBit_two_pow_mul_add _ hlt]
    split
    · next h => rw [testBit_maskOf p n l]; simp [h, show l < n + 1 from by omega]
    · next h =>
      by_cases hl : l = n
      · subst hl; cases p l <;> simp
      · have hpos : l - n = (l - n - 1) + 1 := by omega
        rw [hpos, Nat.testBit_succ]
        cases p n <;> simp [show ¬l < n + 1 from by omega]

theorem maskedParity_false (mask : Nat) : ∀ n : Nat, maskedParity (fun _ => false) mask n = false
  | 0 => rfl
  | n + 1 => by simp [maskedParity, maskedParity_false mask n]

/-- Read with the indicator of `c`, a mask gives its bit `c`. -/
theorem maskedParity_indicator (mask c : Nat) : ∀ n : Nat,
    maskedParity (fun l => decide (l = c)) mask n = (decide (c < n) && mask.testBit c)
  | 0 => by simp [maskedParity]
  | n + 1 => by
    simp only [maskedParity, maskedParity_indicator mask c n]
    by_cases h : n = c
    · subst h; simp
    · have : (c < n + 1) ↔ (c < n) := by omega
      simp [h, this]

/-- Flags that are the indicator of `c` read entry `c`'s bit. -/
theorem maskedParity_picked {f p : Nat → Bool} {c : Nat} (hc : c < 32)
    (hf : ∀ l < 32, f l = decide (l = c)) : maskedParity f (maskOf p 32) 64 = p c := by
  rw [maskedParity_congr f (fun l => decide (l = c)) _ 64 fun m hm => hf m (by
    rw [testBit_maskOf] at hm; simp at hm; exact hm.1)]
  rw [maskedParity_indicator, testBit_maskOf]
  simp [hc, show c < 64 from by omega]

/-- Flags that are all clear read nothing. -/
theorem maskedParity_none {f p : Nat → Bool} (hf : ∀ l < 32, f l = false) :
    maskedParity f (maskOf p 32) 64 = false := by
  rw [maskedParity_congr f (fun _ => false) _ 64 fun m hm => hf m (by
    rw [testBit_maskOf] at hm; simp at hm; exact hm.1)]
  exact maskedParity_false _ 64

/-! ## Indicators -/

/-- The low `n` bits of a digit from `low`, as a number. -/
abbrev digitValue (F : BuildState) (v : Nat → Bits) {w : Nat} (digit : Vec w) (low n : Nat) :
    Nat :=
  number (fun i => F.val v digit.expr (i + low)) n

theorem indicator_clear {L m P : Nat} {b : Bool} (_ : L < P) (_ : m < P) :
    (decide (L = m) && !b) = decide (L + b.toNat * P = m) := by
  cases b <;> simp <;> omega

theorem indicator_set {L m P : Nat} {b : Bool} (_ : L < P) (_ : P ≤ m) (_ : m < P + P) :
    (decide (L = m - P) && b) = decide (L + b.toNat * P = m) := by
  cases b <;> simp <;> omega

/-- **Indicators**: bit `m` is set exactly when the digit's bits hold `m`. -/
theorem indicators_spec {w : Nat} (digit : Vec w) (low : Nat) : ∀ n : Nat,
    ChipSpec (indicators digit low n) (fun r F v =>
      ∀ m < 2 ^ n, F.val v r.expr m = decide (digitValue F v digit low n = m))
  | 0 => by
    unfold indicators
    exact (constant_spec 1 1).mono fun r F v hr m hm => by
      obtain rfl : m = 0 := by simpa using hm
      rw [hr]; simp [digitValue, number]
  | 1 => by
    unfold indicators
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (slice_spec digit low 1) wf fun bit s wf => ?_
    refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
    refine ChipSpec.step (xor_spec bit one) wf fun inverted s wf => ?_
    refine ChipSpec.step (place_spec inverted 0 2) wf fun clear s wf => ?_
    refine ChipSpec.step (place_spec bit 1 2) wf fun set s wf => ?_
    refine ChipSpec.last (xor_spec clear set) wf
      fun r F v hbit hone hinverted hclear hset hr m hm => ?_
    dsimp only at hbit hone hinverted hclear hset hr
    simp only [hr, hclear, hset, hinverted, hbit, hone, digitValue, number_one]
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl <;> cases F.val v digit.expr (0 + low) <;> simp <;> decide
  | n + 2 => by
    unfold indicators
    have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := Nat.pow_succ'
    have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (indicators_spec digit low (n + 1)) wf fun level s wf => ?_
    refine ChipSpec.step (slice_spec digit (low + n + 1) 1) wf fun bit s wf => ?_
    refine ChipSpec.step (broadcast_spec bit _) wf fun spread s wf => ?_
    refine ChipSpec.step (constant_spec _ _) wf fun ones s wf => ?_
    refine ChipSpec.step (xor_spec spread ones) wf fun inverted s wf => ?_
    refine ChipSpec.step (and_spec level inverted) wf fun clear s wf => ?_
    refine ChipSpec.step (and_spec level spread) wf fun set s wf => ?_
    refine ChipSpec.step (place_spec clear 0 _) wf fun low' s wf => ?_
    refine ChipSpec.step (place_spec set _ _) wf fun high' s wf => ?_
    refine ChipSpec.last (xor_spec low' high') wf
      fun r F v hlevel hbit hspread hones hinverted hclear hset hlow hhigh hr m hm => ?_
    dsimp only at hlevel hbit hspread hones hinverted hclear hset hlow hhigh hr
    have htop : F.val v bit.expr 0 = F.val v digit.expr (n + 1 + low) := by
      rw [hbit]
      show F.val v digit.expr (0 + (low + n + 1)) = _
      rw [show 0 + (low + n + 1) = n + 1 + low from by omega]
    have hvalue : digitValue F v digit low (n + 2) = digitValue F v digit low (n + 1) +
        (F.val v digit.expr (n + 1 + low)).toNat * 2 ^ (n + 1) := rfl
    have hbound : digitValue F v digit low (n + 1) < 2 ^ (n + 1) := number_lt _ _
    simp only [hr, hlow, hhigh]
    have hm' : m < 2 ^ (n + 1) + 2 ^ (n + 1) := by omega
    by_cases hlt : m < 2 ^ (n + 1)
    · have h₁ : 0 ≤ m ∧ m < 0 + 2 ^ (n + 1) := ⟨Nat.zero_le m, by omega⟩
      have h₂ : ¬(2 ^ (n + 1) ≤ m ∧ m < 2 ^ (n + 1) + 2 ^ (n + 1)) := fun h => by omega
      simp only [h₁, h₂, and_self, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.xor_false, Nat.sub_zero]
      rw [hclear m hlt, hlevel m hlt]
      simp only [hinverted, hspread, hones]
      rw [Nat.testBit_two_pow_sub_one, htop, hvalue]
      simp only [hlt, decide_true, Bool.xor_true]
      exact indicator_clear hbound hlt
    · have h₁ : ¬(0 ≤ m ∧ m < 0 + 2 ^ (n + 1)) := fun h => by omega
      have h₂ : 2 ^ (n + 1) ≤ m ∧ m < 2 ^ (n + 1) + 2 ^ (n + 1) := ⟨by omega, hm'⟩
      simp only [h₁, h₂, and_self, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.false_xor]
      rw [hset _ (by omega), hlevel _ (by omega)]
      simp only [hspread]
      rw [htop, hvalue]
      exact indicator_set hbound h₂.1 hm'

/-! ## Flags -/

theorem flagWord_spec (high low : Vec 32) (h : Nat) :
    ChipSpec (do and (← broadcast (← slice high h 1) 32) low) (fun r F v =>
      ∀ l < 32, F.val v r.expr l = (F.val v high.expr h && F.val v low.expr l)) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (slice_spec high h 1) wf fun bit s wf => ?_
  refine ChipSpec.step (broadcast_spec bit 32) wf fun spread s wf => ?_
  refine ChipSpec.last (and_spec spread low) wf fun r F v hbit hspread hr l hl => ?_
  dsimp only at hbit hspread hr
  simp only [hr l hl, hspread, hbit, Nat.zero_add]

theorem flag_iff {L H h l d : Nat} (hL : L < 32) (hl : l < 32) (hd : d = L + 32 * H) :
    (decide (H = h) && decide (L = l)) = decide (d = 32 * h + l) := by
  subst hd
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The digit a ten-bit vector holds. -/
abbrev digitOf (F : BuildState) (v : Nat → Bits) (digit : Vec 10) : Nat :=
  number (F.val v digit.expr) 10

/-- **Flags**: flag `l` of vector `h` is set exactly when the digit is `32 * h + l`. -/
theorem flags_spec (digit : Vec 10) :
    ChipSpec (flags digit) (fun fs F v => ∀ h : Fin 32, ∀ l < 32,
      F.val v fs[h].expr l = decide (digitOf F v digit = 32 * h.val + l)) := by
  unfold flags
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (indicators_spec digit 0 5) wf fun low s wf => ?_
  refine ChipSpec.step (indicators_spec digit 5 5) wf fun high s wf => ?_
  refine ChipSpec.last (ChipSpec.ofFnM fun h : Fin 32 => flagWord_spec high low h.val) wf
    fun fs F v hlow hhigh hfs h l hl => ?_
  dsimp only at hlow hhigh hfs
  rw [hfs h l hl, hhigh h.val h.isLt, hlow l hl]
  have hsplit : digitOf F v digit = digitValue F v digit 0 5 + 32 * digitValue F v digit 5 5 := by
    have := number_add (F.val v digit.expr) 5 5
    simpa [digitOf, digitValue] using this
  exact flag_iff (number_lt _ 5) hl hsplit

/-! ## The entry's bits -/

theorem masks_getD (entry : Nat → Nat) (h offset width : Nat) {i : Nat} (hi : i < width) :
    (masks entry h offset width).getD i 0 =
      maskOf (fun l => (entry (32 * h + l)).testBit (offset + i)) 32 := by
  simp [masks, List.getD_eq_getElem?_getD, hi]

/-- The flags are those of digit `d`. -/
def FlagsOf (flags : Vector (Vec 32) 32) (d : Nat) (F : BuildState) (v : Nat → Bits) : Prop :=
  ∀ h : Fin 32, ∀ l < 32, F.val v flags[h].expr l = decide (d = 32 * h.val + l)

/-- **The entry's bits**, from the first `32 * n` flags: those of the entry the digit names if
it is among them, and zero if not. -/
theorem entryFrom_spec (entry : Nat → Nat) (flags : Vector (Vec 32) 32) (offset width : Nat) :
    ∀ (n : Nat) (hn : n ≤ 32), ChipSpec (entryFrom entry flags offset width n hn) (fun r F v =>
      ∀ d, FlagsOf flags d F v → ∀ i < width,
        F.val v r.expr i = (decide (d / 32 < n) && (entry d).testBit (offset + i)))
  | 0, _ => by
    unfold entryFrom
    exact (constant_spec width 0).mono fun r F v hr d _ i _ => by rw [hr]; simp
  | n + 1, hn => by
    unfold entryFrom
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (entryFrom_spec entry flags offset width n (Nat.le_of_succ_le hn)) wf
      fun word s wf => ?_
    refine ChipSpec.step (linear_spec flags[n] (masks entry n offset width) width) wf
      fun read s wf => ?_
    refine ChipSpec.last (xor_spec word read) wf fun r F v hword hread hr d hflags i hi => ?_
    dsimp only at hword hread hr
    simp only [hr, hword d hflags i hi, hread, masks_getD entry n offset width hi]
    have hflag : ∀ l < 32, F.val v flags[n].expr l = decide (d = 32 * n + l) :=
      fun l hl => hflags ⟨n, by omega⟩ l hl
    by_cases hd : d / 32 = n
    · have hpicked := maskedParity_picked (f := F.val v flags[n].expr)
        (p := fun l => (entry (32 * n + l)).testBit (offset + i)) (c := d % 32)
        (Nat.mod_lt _ (by decide)) fun l hl => by
          rw [hflag l hl, Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          omega
      rw [hpicked, show 32 * n + d % 32 = d from by omega]
      simp [show ¬d / 32 < n from by omega, show d / 32 < n + 1 from by omega]
    · have hnone := maskedParity_none (f := F.val v flags[n].expr)
        (p := fun l => (entry (32 * n + l)).testBit (offset + i))
        fun l hl => by
          rw [hflag l hl]
          simp only [decide_eq_false_iff_not]
          omega
      rw [hnone, Bool.xor_false]
      have : (d / 32 < n + 1) ↔ (d / 32 < n) := by omega
      simp [this]

/-! ## The outputs -/

/-- A program run for each of a list: what each run says holds of each. -/
theorem forM_spec {γ : Type} {body : γ → BuilderM Unit}
    {ψ : γ → BuildState → (Nat → Bits) → Prop} : ∀ xs : List γ,
    (∀ x ∈ xs, ChipSpec (body x) (fun _ F v => ψ x F v)) →
      ChipSpec (xs.forM body) (fun _ F v => ∀ x ∈ xs, ψ x F v)
  | [], _ => by
    show ChipSpec (pure () : BuilderM Unit) _
    exact Logic.Spec.intro fun st wf _ => ChipSpec.done wf fun F v x hx => by simp at hx
  | x :: xs, h => by
    show ChipSpec (body x >>= fun _ => xs.forM body) _
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (h x (by simp)) wf fun _ st wf => ?_
    refine ChipSpec.last (forM_spec xs fun y hy => h y (by simp [hy])) wf
      fun _ F v hx hrest y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hrest y hy'

/-- An output of the entry's bits: where the flags are those of a digit, the output named holds
those bits of the digit's entry. -/
theorem outputWord_spec (entry : Nat → Nat) (flags : Vector (Vec 32) 32) (name : String)
    (offset width : Nat) :
    ChipSpec (do output name (← entryBits entry flags offset width)) (fun _ F v =>
      ∃ r : Vec width, F.Output v name r ∧ ∀ d < 1024, FlagsOf flags d F v →
        ∀ i < width, F.val v r.expr i = (entry d).testBit (offset + i)) := by
  unfold entryBits
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (entryFrom_spec entry flags offset width 32 (Nat.le_refl 32)) wf
    fun word s wf => ?_
  refine ChipSpec.last (output_spec name word) wf fun _ F v hword hout =>
    ⟨word, hout, fun d hd hflags i hi => ?_⟩
  rw [hword d hflags i hi]
  simp [show d / 32 < 32 from by omega]

/-- Output `name` holds bits `offset` to `offset + width - 1` of the entry the digit names. -/
def Reads (entry : Nat → Nat) (digit : Vec 10) (name : String) (offset width : Nat)
    (F : BuildState) (v : Nat → Bits) : Prop :=
  ∃ r : Vec width, F.Output v name r ∧
    ∀ i < width, F.val v r.expr i = (entry (digitOf F v digit)).testBit (offset + i)

/-- **The table's outputs**: each limb of each coordinate holds its bits of the entry the digit
names. -/
theorem outputs_spec (entry : Nat → Nat) (digit : Vec 10) :
    ChipSpec (outputs entry digit) (fun _ F v =>
      ∀ c ∈ [("x", 0), ("y", 255)], ∀ p ∈ limbPlaces,
        Reads entry digit (c.1 ++ p.1) (c.2 + p.2.1) p.2.2 F v) := by
  unfold outputs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (flags_spec digit) wf fun fs s wf => ?_
  refine ChipSpec.last (forM_spec (ψ := fun c F v => ∀ p ∈ limbPlaces,
      ∃ r : Vec p.2.2, F.Output v (c.1 ++ p.1) r ∧ ∀ d < 1024, FlagsOf fs d F v →
        ∀ i < p.2.2, F.val v r.expr i = (entry d).testBit (c.2 + p.2.1 + i)) _
    fun c _ => forM_spec _ fun p _ => by
      obtain ⟨coordinate, start⟩ := c
      obtain ⟨limb, offset, width⟩ := p
      exact outputWord_spec entry fs (coordinate ++ limb) (start + offset) width) wf
    fun _ F v hflags hread c hc p hp => ?_
  obtain ⟨r, hout, hbits⟩ := hread c hc p hp
  exact ⟨r, hout, hbits (digitOf F v digit) (number_lt _ 10) hflags⟩

/-- **The table chip's program**: its input is the digit, and its outputs the entry's bits. -/
theorem program_spec (entry : Nat → Nat) :
    ChipSpec (inputs >>= outputs entry) (fun _ F v => ∃ digit : Vec 10,
      F.Input v "digit" digit ∧ ∀ c ∈ [("x", 0), ("y", 255)], ∀ p ∈ limbPlaces,
        Reads entry digit (c.1 ++ p.1) (c.2 + p.2.1) p.2.2 F v) := by
  unfold inputs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (input_spec "digit" 10) wf fun digit s wf => ?_
  exact ChipSpec.last (outputs_spec entry digit) wf fun _ F v hdigit hread =>
    ⟨digit, hdigit, hread⟩

/-- **Soundness of the table chip.** If its constraints hold on committed vectors `v`, each
limb of each coordinate it gives out holds its bits of the entry its digit names: limb `p` of
coordinate `c` is bits `c.2 + p.2.1` onward of the entry. This holds for any table. -/
theorem table_sound (entry : Nat → Nat) (v : Nat → Bits) (h : (tableChip entry).Holds v) :
    ∀ c ∈ [("x", 0), ("y", 255)], ∀ p ∈ limbPlaces, ∀ i < p.2.2,
      v ((tableChip entry).output (c.1 ++ p.1)) i =
        (entry (number (v ((tableChip entry).input "digit")) 10)).testBit (c.2 + p.2.1 + i) := by
  have hsound := (soundChecks entry).2.1
  obtain ⟨-, F, hF, digit, hdigit, hread⟩ :=
    (program_spec entry).holds_declared (tableChip_eq entry).symm hsound v h
  intro c hc p hp i hi
  obtain ⟨r, hout, hbits⟩ := hread c hc p hp
  have hd := hdigit.val_eq (hF ▸ hsound)
  have ho := hout.val_eq (hF ▸ hsound) i hi
  rw [hF] at hd ho
  rw [ho, hbits i hi, digitOf, hd]

/-- A number's bits from `start`, 255 of them, are the number shifted down and cut. -/
theorem number_testBit_from (n start : Nat) :
    number (fun i => n.testBit (start + i)) 255 = n / 2 ^ start % 2 ^ 255 := by
  rw [← number_testBit (n / 2 ^ start) 255]
  exact number_congr 255 fun i _ => by rw [Nat.testBit_div_two_pow, Nat.add_comm]

/-- A coordinate the chip gives out, as a number: 255 bits of the entry from its start. -/
theorem table_coordinate (entry : Nat → Nat) (v : Nat → Bits) (h : (tableChip entry).Holds v)
    {name : String} {start : Nat} (hc : (name, start) ∈ [("x", 0), ("y", 255)]) :
    chipValue v (tableChip entry).output name =
      entry (number (v ((tableChip entry).input "digit")) 10) / 2 ^ start % 2 ^ 255 := by
  have hsound : ∀ (limb : String) (offset width : Nat), (limb, offset, width) ∈ limbPlaces →
      ∀ j < width, v ((tableChip entry).output (name ++ limb)) j =
        (entry (number (v ((tableChip entry).input "digit")) 10)).testBit (start + offset + j) :=
    fun limb offset width hp => table_sound entry v h (name, start) hc (limb, offset, width) hp
  have t0 : toString (0 : Nat) = "0" := by decide
  have t1 : toString (1 : Nat) = "1" := by decide
  have t2 : toString (2 : Nat) = "2" := by decide
  have t3 : toString (3 : Nat) = "3" := by decide
  rw [← number_testBit_from]
  refine number_congr 255 fun i hi => ?_
  have hcases : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  simp only [limbsBits, hi, decide_true, Bool.true_and]
  rcases hcases with hd | hd | hd | hd <;> rw [hd]
  · rw [t0, hsound "0" 0 64 (by simp [limbPlaces]) (i % 64) (by omega)]
    congr 1; omega
  · rw [t1, hsound "1" 64 64 (by simp [limbPlaces]) (i % 64) (by omega)]
    congr 1; omega
  · rw [t2, hsound "2" 128 64 (by simp [limbPlaces]) (i % 64) (by omega)]
    congr 1; omega
  · rw [t3, hsound "3" 192 63 (by simp [limbPlaces]) (i % 64) (by omega)]
    congr 1; omega

end Gadgets.Lookup
