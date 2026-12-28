import Epoch.Proofs.Arithmetization.Tables

/-!
# Checks

`evalIOCheck_lane`: what an I/O check built from a raw check evaluates to, lane by lane: the XOR
of its ports' lanes, its public word's bit at that lane and its constant's bit.

`check_lane`: for the check of bits `low` to `high - 1` of a copy constraint, that is the
constraint's term at bit `low + k`, in the environment of the witness.
-/

namespace Arithmetization

open R1CS

/-! ## A raw check, lane by lane -/

/-- Lane `k` of a raw check, with `portBit` the lanes of its ports and `pubBit` the bits of the
public words. -/
def RawCheck.lane (portBit : Nat × Nat × Nat → Nat → Bool) (pubBit : Nat → Nat → Bool)
    (raw : RawCheck) (k : Nat) : Bool :=
  xorList (raw.ports.map (portBit · k)) ^^
    ((raw.publicWord.map fun j => pubBit j k).getD false) ^^
    raw.constant.testBit k

theorem foldl_xor_getLsbD {α : Type} (g : α → Word) (k : Nat) : ∀ (l : List α) (init : Word),
    (l.foldl (fun acc x => acc ^^^ g x) init).getLsbD k =
      (init.getLsbD k ^^ xorList (l.map fun x => (g x).getLsbD k))
  | [], _ => by simp
  | x :: l, init => by
    rw [List.foldl_cons, foldl_xor_getLsbD g k l]
    simp

theorem xorList_filterMap {α β : Type} (f : α → Option β) (g : β → Bool) : ∀ l : List α,
    xorList ((l.filterMap f).map g) = xorList (l.map fun x => ((f x).map g).getD false)
  | [] => rfl
  | x :: l => by
    rw [List.filterMap_cons, List.map_cons, xorList_cons, ← xorList_filterMap f g l]
    cases f x <;> simp

/-- Lane `k` of a public operand: its public word's bit, if it has one, and its constant's. -/
theorem publicOperand_getLsbD {pubWords : Nat} (pub : PublicInput pubWords)
    (word : Option Nat) (constant : Nat) {k : Nat} (hk : k < 64) :
    (evalLocalOperand pub (publicOperand pubWords word constant)).getLsbD k =
      (((word.map fun j => publicBit pub j k).getD false) ^^ constant.testBit k) := by
  have hlane := getLsbD_pack64 (fun j : Lane =>
    ((publicOperand pubWords word constant).lanes j).foldl
      (fun acc r => acc ^^ (pub r.word).getLsbD r.bit.val) false) ⟨k, hk⟩
  simp only [evalLocalOperand, BitVec.getLsbD_xor]
  rw [show k = (⟨k, hk⟩ : Lane).val from rfl, hlane]
  have hc : (BitVec.ofNat 64 constant)[k] = constant.testBit k := by
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
    simp [hk]
  cases word with
  | none => simp [publicOperand, LocalOperand.zero, hk, hc]
  | some j =>
    by_cases h : j < pubWords
    · simp [publicOperand, LocalOperand.ofWord, publicBit, h, hk, hc]
    · simp [publicOperand, LocalOperand.zero, publicBit, h, hk, hc]

/-- Lane `k` of the port a raw reference names, and zero if there is no such port. -/
def ChipSystem.portBit (C : ChipSystem) (W : Witness C.wordLog) (ref : Nat × Nat × Nat)
    (k : Nat) : Bool :=
  ((portRef? C.regions ref).map fun r => (C.evalPort W r).getLsbD k).getD false

/-- **An I/O check, lane by lane.** -/
theorem evalIOCheck_lane (C : ChipSystem) (pub : PublicInput C.publicWords)
    (W : Witness C.wordLog) (raw : RawCheck) {k : Nat} (hk : k < 64) :
    (C.evalIOCheck pub W (raw.toIOCheck C.publicWords C.regions)).getLsbD k =
      raw.lane (ChipSystem.portBit C W) (publicBit pub) k := by
  simp only [ChipSystem.evalIOCheck, RawCheck.toIOCheck, List.foldl_toArray, foldl_xor_getLsbD,
    publicOperand_getLsbD pub _ _ hk, RawCheck.lane, xorList_filterMap]
  show _ = (xorList (raw.ports.map fun x =>
    ((portRef? C.regions x).map fun r => (C.evalPort W r).getLsbD k).getD false) ^^ _ ^^ _)
  generalize xorList (List.map _ raw.ports) = a
  generalize (Option.map _ raw.publicWord).getD false = b
  generalize raw.constant.testBit k = c
  cases a <;> cases b <;> cases c <;> rfl

/-! ## The check of a copy constraint -/

/-- What one placement contributes to lane `k` of the check of bits `low` to `high - 1`: its bit
`low + k`. -/
theorem placement_lane (T : Tables) (cols : Nat → Nat → Bool)
    (ref : Nat × PortSpec → Nat × Nat × Nat) (portBit : Nat × Nat × Nat → Nat → Bool)
    (base low high : Nat) (p : Placement Var) (k : Nat)
    (hport : ∀ f spec, T.port? base low high p = some (f, spec) →
      portBit (ref (f, spec)) k = (decide (spec.lane ≤ k ∧ k < spec.lane + spec.length) &&
        cols f (spec.column + (k - spec.lane)))) :
    (((T.port? base low high p).map fun q => portBit (ref q) k).getD false) =
    (decide (low + k < high) && p.bitAt ((T.env cols).shift base) (low + k)) := by
  obtain ⟨⟨frame, id⟩, sl, dl, len⟩ := p
  simp only [Placement.bitAt, Env.shift, Var.shift, Tables.env]
  simp only [Tables.port?] at hport ⊢
  by_cases hlt : max dl low < min (dl + len) high
  · simp only [hlt, ↓reduceIte] at hport ⊢
    cases hv : T.vector? (base + frame) id with
    | none => simp
    | some cw =>
      obtain ⟨column, width⟩ := cw
      simp only [hv] at hport ⊢
      by_cases hw : sl + (max dl low - dl) < width
      · simp only [hw, ↓reduceIte, Option.map_some, Option.getD_some] at hport ⊢
        rw [hport _ _ rfl]
        by_cases h : max dl low - low ≤ k ∧
            k < max dl low - low + min (min (dl + len) high - max dl low)
              (width - (sl + (max dl low - dl)))
        · have h₁ : low + k < high := by omega
          have h₂ : dl ≤ low + k ∧ low + k < dl + len := by omega
          have h₃ : sl + (low + k - dl) < width := by omega
          have e : column + (sl + (max dl low - dl)) + (k - (max dl low - low)) =
              column + (sl + (low + k - dl)) := by omega
          simp [h, h₁, h₂, h₃, e]
        · simp only [h, decide_false, Bool.false_and]
          by_cases h₁ : low + k < high
          · by_cases h₂ : dl ≤ low + k ∧ low + k < dl + len
            · have h₃ : ¬ sl + (low + k - dl) < width := by omega
              simp [h₁, h₂, h₃]
            · simp [h₁, h₂]
          · simp [h₁]
      · simp only [hw, ↓reduceIte, Option.map_none, Option.getD_none]
        by_cases h₁ : low + k < high
        · by_cases h₂ : dl ≤ low + k ∧ low + k < dl + len
          · have h₃ : ¬ sl + (low + k - dl) < width := by omega
            simp [h₁, h₂, h₃]
          · simp [h₁, h₂]
        · simp [h₁]
  · simp only [hlt, ↓reduceIte, Option.map_none, Option.getD_none]
    by_cases h₁ : low + k < high
    · have h₂ : ¬ (dl ≤ low + k ∧ low + k < dl + len) := by omega
      simp [h₁, h₂]
    · simp [h₁]

/-- **The check of a copy constraint, lane by lane**: lane `k` of the check of bits `low` to
`high - 1` is the constraint's term at bit `low + k`, in the environment of the witness. -/
theorem check_lane (T : Tables) (ports : Array (List PortSpec)) (cols : Nat → Nat → Bool)
    (pubs : Nat → Bits) (portBit : Nat × Nat × Nat → Nat → Bool) (c : Copy) (low high k : Nat)
    (hport : ∀ p ∈ c.term.terms, ∀ f spec, T.port? c.base low high p = some (f, spec) →
      portBit (T.region.getD f 0, T.invocation.getD f 0,
          (ports.getD (T.region.getD f 0) []).idxOf spec) k =
        (decide (spec.lane ≤ k ∧ k < spec.lane + spec.length) &&
          cols f (spec.column + (k - spec.lane)))) :
    (T.check ports c low high).lane portBit pubs k =
      (decide (low + k < high) && c.term.eval ((T.env cols).shift c.base) (low + k)) := by
  simp only [RawCheck.lane, Tables.check, List.map_map, Linear.eval, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow, Nat.add_comm k low]
  have hterms : ∀ terms : List (Placement Var), (∀ p ∈ terms, p ∈ c.term.terms) →
      xorList ((terms.filterMap (T.port? c.base low high)).map
          ((fun x => portBit x k) ∘ fun q : Nat × PortSpec =>
            (T.region.getD q.1 0, T.invocation.getD q.1 0,
              (ports.getD (T.region.getD q.1 0) []).idxOf q.2))) =
      (decide (low + k < high) && termsAt ((T.env cols).shift c.base) terms (low + k)) := by
    intro terms
    induction terms with
    | nil => simp
    | cons p ps ih =>
      intro hmem
      have hp := placement_lane T cols (fun q : Nat × PortSpec =>
          (T.region.getD q.1 0, T.invocation.getD q.1 0,
            (ports.getD (T.region.getD q.1 0) []).idxOf q.2)) portBit c.base low high p k
        (hport p (hmem p List.mem_cons_self))
      have ih := ih fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      rw [List.filterMap_cons, termsAt_cons, Bool.and_xor_distrib_left, ← hp, ← ih]
      cases hq : T.port? c.base low high p with
      | none => simp
      | some q => simp
  have := hterms c.term.terms fun _ h => h
  rw [Bool.and_xor_distrib_left, ← this]
  simp

/-- **The check of a public word, lane by lane**: lane `k` of the check of public word `j` is
bit `k` of the circuit's own committed vector `j`, in the environment of the witness, XOR bit
`k` of the public word. -/
theorem publicCheck_lane (T : Tables) (ports : Array (List PortSpec)) (cols : Nat → Nat → Bool)
    (pubs : Nat → Bits) (portBit : Nat × Nat × Nat → Nat → Bool) (j : Nat) {k : Nat} (hk : k < 64)
    (hport : ∀ p ∈ (publicCopy j).term.terms, ∀ f spec, T.port? 0 0 64 p = some (f, spec) →
      portBit (T.region.getD f 0, T.invocation.getD f 0,
          (ports.getD (T.region.getD f 0) []).idxOf spec) k =
        (decide (spec.lane ≤ k ∧ k < spec.lane + spec.length) &&
          cols f (spec.column + (k - spec.lane)))) :
    (T.publicCheck ports j).lane portBit pubs k = (T.env cols (.vec 0 j) k ^^ pubs j k) := by
  have h := check_lane T ports cols pubs portBit (publicCopy j) 0 64 k hport
  have hnone : (T.check ports (publicCopy j) 0 64).publicWord = none := rfl
  simp only [RawCheck.lane, hnone, Option.map_none, Option.getD_none, Bool.xor_false] at h
  simp only [RawCheck.lane, Tables.publicCheck, Option.map_some, Option.getD_some]
  rw [Bool.xor_assoc, Bool.xor_comm (pubs j k), ← Bool.xor_assoc, h]
  simp [publicCopy, Linear.eval, Linear.whole, bitAt_whole, hk]

end Arithmetization
