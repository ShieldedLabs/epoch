import Epoch.Examples.Chains
import Epoch.Proofs.Gadgets.Route
import Epoch.Proofs.Gadgets.Tweak
import Epoch.Proofs.Gadgets.Public
import Epoch.Proofs.Arithmetization.Sound
import Epoch.Proofs.Arithmetization.Compiled

/-!
# Soundness of the chains

On every statement: every witness that satisfies the chip system the circuit compiles to on the
statement's public input holds a signature in the relation with it (`sound`), and every public
input is a statement's (`public_encodes`).

The argument with no circuit in it is `chainEnd_of_made`: if each step's value was made, as the
signature's value of its chain at its digit or as the result of a step of its chain at the
position before, then so was everything made, and it leads to the end of its chain from the
signature's value. `ends_of_routed` gives its hypothesis from what the circuit checks: what is
routed is among what was made (`exists_of_perm`), the steps are of the first of what is routed,
and the rest has the tags of the chains' ends. The digits' sum follows from the same checks
(`digitSum_of_routed`): what is routed is what was made in another order (`route_perm`), so
the positions of their tags sum alike. `program_builds` composes these with the gadgets'
specifications (`step_spec`, `tweakHash_spec`), and `relation_of_holds` reads the result on
the statement's public words. Nothing is evaluated.
-/

namespace Examples.Chains

open Arithmetization Gadgets Gadgets.Blake3

/-- The words of a hash address at layer 0 of tree 0 are the statement's. -/
theorem wordsOf_address (env : Env) (type : Nat) (leaf a : Value 16) (b : Value 32) :
    wordsOf env (Address.words ⟨type, 0, Value.constant 32 0, leaf, a, b⟩) =
      addressWords type (wordOf env leaf) (wordOf env a) (wordOf env b) := by
  apply Vector.ext; intro j hj
  rw [getElem_wordsOf]
  match j, hj with
  | 0, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Address.words, addressWords, wordOf, eval_xor, eval_place, eval_constant, hi]
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
    simp [hi]
  | 1, _ | 2, _ | 3, _ =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Address.words, addressWords, wordOf, eval_xor, eval_place, eval_constant, hi]
    by_cases h : i < 16 <;>
      simp [h, show ¬ i < 16 → (16 ≤ i ∧ i - 16 < 16) by omega,
        show i < 16 → (¬ 16 ≤ i ∧ 16 + i < 32) by omega,
        show ¬ i < 16 → ¬ 16 + i < 32 by omega]

/-- A chain's end from a position before 3 is its end from the next position, after the step. -/
theorem chainEnd_step (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain : Nat)
    {position : Nat} (h : position < 3) (value : Vector Blake3.Word 4) :
    chainEnd seed leaf chain position value =
      chainEnd seed leaf chain (position + 1) (stepValue seed leaf chain position value) := by
  unfold chainEnd
  rw [show 3 - position = (3 - (position + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

/-- What is made: the value `value` of chain `chain` at position `position` is the
signature's value of that chain, at its digit, or the result of a step of that chain at the
position before. -/
def Made {m : Nat} (seed : Vector Blake3.Word 4) (leaf : BitVec 16)
    (digit : BitVec 2 → BitVec 2) (first : BitVec 2 → Vector Blake3.Word 4)
    (chain position : Fin m → BitVec 2) (before : Fin m → Vector Blake3.Word 4)
    (c p : BitVec 2) (value : Vector Blake3.Word 4) : Prop :=
  (p = digit c ∧ value = first c) ∨
    ∃ s, chain s = c ∧ (position s).toNat + 1 = p.toNat ∧
      value = stepValue seed leaf c.toNat (position s).toNat (before s)

/-- **The walk back.** If the value each step is of was made, at the step's chain and
position, then everything made leads to its chain's end from the signature's value: its
chain's end from it is the chain's end from the signature's value at its digit. -/
theorem chainEnd_of_made {m : Nat} (seed : Vector Blake3.Word 4) (leaf : BitVec 16)
    (digit : BitVec 2 → BitVec 2) (first : BitVec 2 → Vector Blake3.Word 4)
    (chain position : Fin m → BitVec 2) (before : Fin m → Vector Blake3.Word 4)
    (hbefore : ∀ s, Made seed leaf digit first chain position before (chain s) (position s) (before s)) :
    ∀ (n : Nat) (c p : BitVec 2) (value : Vector Blake3.Word 4), p.toNat = n →
      Made seed leaf digit first chain position before c p value →
      chainEnd seed leaf c.toNat p.toNat value =
        chainEnd seed leaf c.toNat (digit c).toNat (first c)
  | n, c, p, value, hn, .inl ⟨hp, hvalue⟩ => by rw [hp, hvalue]
  | 0, c, p, value, hn, .inr ⟨s, _, hs, _⟩ => by omega
  | n + 1, c, p, value, hn, .inr ⟨s, hc, hs, hvalue⟩ => by
    have hlt : (position s).toNat < 3 := by have := p.isLt; omega
    rw [hvalue, ← hs, ← chainEnd_step seed leaf c.toNat hlt]
    have := chainEnd_of_made seed leaf digit first chain position before hbefore n (chain s) (position s)
      (before s) (by omega) (hbefore s)
    rw [hc] at this
    exact this

/-! ## Words -/

/-- A slice placed at bit 0 is the slice, zero-extended. -/
theorem wordOf_place {w : Nat} (env : Env) (v : Value w) (low width w' : Nat)
    (h : low + width ≤ w) :
    wordOf env (v.place low width 0 w') = ((wordOf env v).extractLsb' low width).setWidth w' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOf, getLsbD_toWord, eval_place, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_le, true_and,
    Nat.zero_add, Nat.sub_zero]
  by_cases hi' : i < width
  · simp [hi', show low + i < w by omega]
  · simp [hi']

/-- The hash the circuit computes is the specification's. -/
theorem tweakWords_block (seed adrs : Vector Blake3.Word 4) (words : List Blake3.Word)
    (length : Nat) :
    tweakWords seed adrs (Blake3.block words) length = tweak seed adrs words length := by
  unfold tweakWords tweak tweakFlags
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Tags -/

theorem wordOf_tagWord (env : Env) (c p : Value 2) :
    wordOf env (tagWord c p) = tagOf (wordOf env c) (wordOf env p) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [tagWord, tagOf, wordOf, getLsbD_toWord, eval_xor, eval_place, BitVec.getLsbD_xor,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  by_cases h8 : i < 8
  · by_cases h2 : i < 2 <;> simp [h8, h2, show ¬ 8 ≤ i by omega]
  · by_cases h10 : i < 10
    · simp [h8, h10, show 8 ≤ i by omega, show ¬ i < 2 by omega, show i - 8 < 2 by omega]
      intro _; omega
    · simp [h8, h10, show 8 ≤ i by omega, show ¬ i < 2 by omega, show ¬ i - 8 < 2 by omega]

theorem tagOf_chain (c p : BitVec 2) : (tagOf c p).extractLsb' 0 2 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [tagOf, hi, show i < 32 by omega, show i < 8 by omega]

theorem tagOf_position (c p : BitVec 2) : (tagOf c p).extractLsb' 8 2 = p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h2 : c.getLsbD (8 + i) = false := BitVec.getLsbD_of_ge c (8 + i) (by omega)
  simp [tagOf, hi, show 8 + i < 32 by omega, show ¬ 8 + i < 8 by omega, h2]

/-- Tags are equal only if their chains and positions are. -/
theorem tagOf_inj {c p c' p' : BitVec 2} (h : tagOf c p = tagOf c' p') : c = c' ∧ p = p' :=
  ⟨by rw [← tagOf_chain c p, h, tagOf_chain], by rw [← tagOf_position c p, h, tagOf_position]⟩

/-! ## A step -/

/-- A number of two bits is its bits. -/
theorem toNat_two (x : BitVec 2) : x.toNat = (x.getLsbD 0).toNat + 2 * (x.getLsbD 1).toNat := by
  have h := x.isLt
  have h0 : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by simp [BitVec.getLsbD, Nat.testBit_zero]
  have h1 : x.getLsbD 1 = decide (x.toNat / 2 % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_succ, Nat.testBit_zero]
  rw [h0, h1]
  by_cases a : x.toNat % 2 = 1 <;> by_cases b : x.toNat / 2 % 2 = 1 <;> simp [a, b] <;> omega

/-- The position after one that is at most 2 is one more. -/
theorem nextPosition_toNat (env : Env) (position : Value 2)
    (h : wordOf env (position.slice 0 1) &&& wordOf env (position.slice 1 1) = 0) :
    (wordOf env (nextPosition position)).toNat = (wordOf env position).toNat + 1 := by
  have hand := congrArg (·.getLsbD 0) h
  simp only [BitVec.getLsbD_and, wordOf, getLsbD_toWord, eval_slice] at hand
  rw [toNat_two, toNat_two (wordOf env position)]
  simp only [nextPosition, wordOf, getLsbD_toWord, eval_xor, eval_place, eval_constant]
  cases h0 : position.term.eval env 0 <;> cases h1 : position.term.eval env 1 <;>
    simp_all [Nat.testBit]

/-- The words of an item's value. -/
theorem wordsOf_value (env : Env) (tag : Value 32) (value : Vector (Value 32) 4) :
    wordsOf env (Item.value (item tag value)) = wordsOf env value := by
  apply Vector.ext; intro j hj
  rw [getElem_wordsOf, getElem_wordsOf]
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- A step's value is the first half of its hash. -/
theorem stepValue_eq (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain position : Nat)
    (value : Vector Blake3.Word 4) :
    stepValue seed leaf chain position value =
      firstHalf (tweak seed (addressWords 4 leaf (BitVec.ofNat 16 chain)
        (BitVec.ofNat 32 position)) value.toList 16) := by
  unfold stepValue firstHalf
  rfl

/-- **A step**: its items are of one chain, at a position that is at most 2 and at the next,
and the second's value is the step of the first's. -/
theorem step_spec (seed : Vector (Value 32) 4) (leaf : Value 16) :
    Spec (step seed leaf) fun r env => ∃ c p q : BitVec 2, q.toNat = p.toNat + 1 ∧
      wordOf env r.1[0] = tagOf c p ∧ wordOf env r.2[0] = tagOf c q ∧
      wordsOf env (Item.value r.2) = stepValue (wordsOf env seed) (wordOf env leaf) c.toNat
        p.toNat (wordsOf env (Item.value r.1)) := by
  unfold step
  refine Spec.seq (Spec.true _) fun chain => Spec.seq (Spec.true _) fun position =>
    Spec.seq (assertAndZero_spec _ _) fun _ => Spec.seq (chainStep_spec seed _) fun r =>
      Spec.pure fun env hstep hand _ _ => ?_
  refine ⟨wordOf env chain, wordOf env position, wordOf env (nextPosition position),
    nextPosition_toNat env position hand, wordOf_tagWord env _ _, wordOf_tagWord env _ _, ?_⟩
  rw [wordsOf_value, wordsOf_value, hstep, wordsOf_address, tweakWords_block,
    wordOf_place env chain 0 2 16 (by omega), wordOf_place env position 0 2 32 (by omega)]
  rw [stepValue_eq, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.extractLsb'_eq_self,
    BitVec.extractLsb'_eq_self]

/-! ## What is routed -/

/-- Items with the same words have the same tag and the same value. -/
theorem item_congr (env : Env) (x y : Item) (h : wordsOf env x = wordsOf env y) :
    wordOf env x[0] = wordOf env y[0] ∧
      wordsOf env (Item.value x) = wordsOf env (Item.value y) := by
  have hk : ∀ k (hk : k < 5), wordOf env x[k] = wordOf env y[k] := fun k hk => by
    rw [← getElem_wordsOf, ← getElem_wordsOf, h]
  refine ⟨hk 0 (by omega), ?_⟩
  apply Vector.ext; intro j hj
  rw [getElem_wordsOf, getElem_wordsOf]
  match j, hj with
  | 0, _ => exact hk 1 (by omega)
  | 1, _ => exact hk 2 (by omega)
  | 2, _ => exact hk 3 (by omega)
  | 3, _ => exact hk 4 (by omega)

/-- **What is routed to each chain's end is the chain's end.** If what is routed is among the
signature's values, each at its chain and digit, and the steps' results; the first of what is
routed is what the steps are of; and the rest has the tags of the chains' ends; then the rest
is each chain's end from the signature's value at its digit. -/
theorem ends_of_routed (env : Env) (seed : Vector Blake3.Word 4) (leaf : BitVec 16)
    (word : Value 32) (values : Vector (Vector (Value 32) 4) chains)
    (walked : Vector (Item × Item) steps) (routed : Vector Item (chains + steps))
    (hwalked : ∀ s : Fin steps, ∃ c p q : BitVec 2, q.toNat = p.toNat + 1 ∧
      wordOf env walked[s].1[0] = tagOf c p ∧ wordOf env walked[s].2[0] = tagOf c q ∧
      wordsOf env (Item.value walked[s].2) = stepValue seed leaf c.toNat p.toNat
        (wordsOf env (Item.value walked[s].1)))
    (hroute : ∀ t : Fin (chains + steps), ∃ u : Fin (chains + steps),
      wordsOf env routed[t] = wordsOf env
        ((Vector.ofFn fun i : Fin chains =>
          item (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2)) values[i]) ++
            walked.map (·.2))[u])
    (hin : ∀ s : Fin steps, wordsOf env routed[s.val] = wordsOf env walked[s].1)
    (hend : ∀ i : Fin chains,
      wordOf env routed[steps + i.val][0] = tagOf (BitVec.ofNat 2 i.val) 3#2)
    (i : Fin chains) :
    wordsOf env (Item.value routed[steps + i.val]) =
      chainEnd seed leaf i.val ((wordOf env word).extractLsb' (2 * i.val) 2).toNat
        (wordsOf env values[i]) := by
  have hchains : chains = 4 := rfl
  have hsteps : steps = 6 := rfl
  let digit : BitVec 2 → BitVec 2 := fun c => (wordOf env word).extractLsb' (2 * c.toNat) 2
  let first : BitVec 2 → Vector Blake3.Word 4 := fun c =>
    wordsOf env (values[c.toNat]'(show c.toNat < 4 from c.isLt))
  let chain : Fin steps → BitVec 2 := fun s => (wordOf env walked[s].1[0]).extractLsb' 0 2
  let position : Fin steps → BitVec 2 := fun s => (wordOf env walked[s].1[0]).extractLsb' 8 2
  let before : Fin steps → Vector Blake3.Word 4 := fun s => wordsOf env (Item.value walked[s].1)
  -- Whatever is routed, with whatever tag, was made at that tag.
  have hmade : ∀ (t : Fin (chains + steps)) (c p : BitVec 2),
      wordOf env routed[t][0] = tagOf c p →
        Made seed leaf digit first chain position before c p
          (wordsOf env (Item.value routed[t])) := by
    intro t c p htag
    obtain ⟨u, hu⟩ := hroute t
    obtain ⟨htag', hvalue⟩ := item_congr env _ _ hu
    rw [hvalue]
    rw [htag'] at htag
    by_cases hlt : u.val < chains
    · have hget : ((Vector.ofFn fun i : Fin chains =>
          item (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2)) values[i]) ++
            walked.map (·.2))[u] =
          item (tagWord (Value.constant 2 u.val) (word.slice (2 * u.val) 2)) (values[u.val]'hlt) := by
        rw [Fin.getElem_fin, Vector.getElem_append_left hlt, Vector.getElem_ofFn]
        rfl
      rw [hget] at htag ⊢
      rw [show (item (tagWord (Value.constant 2 u.val) (word.slice (2 * u.val) 2))
        (values[u.val]'hlt))[0] = tagWord (Value.constant 2 u.val) (word.slice (2 * u.val) 2) from rfl,
        wordOf_tagWord, wordOf_constant, wordOf_slice env word (by omega)] at htag
      obtain ⟨hc, hp⟩ := tagOf_inj htag
      have hcn : c.toNat = u.val := by
        rw [← hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine .inl ⟨?_, ?_⟩
      · show p = (wordOf env word).extractLsb' (2 * c.toNat) 2
        rw [hcn, hp]
      · rw [wordsOf_value]
        show _ = wordsOf env (values[c.toNat]'(show c.toNat < 4 from c.isLt))
        simp only [hcn]
    · have hs : u.val - chains < steps := by omega
      have hget : ((Vector.ofFn fun i : Fin chains =>
          item (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2)) values[i]) ++
            walked.map (·.2))[u] = (walked[u.val - chains]'hs).2 := by
        rw [Fin.getElem_fin, Vector.getElem_append_right (by omega), Vector.getElem_map]
        omega
      rw [hget] at htag ⊢
      obtain ⟨c', p', q', hq, hfirst, hsecond, hstep⟩ := hwalked ⟨u.val - chains, hs⟩
      obtain ⟨hc, hp⟩ := tagOf_inj (htag.symm.trans hsecond)
      have hchain : chain ⟨u.val - chains, hs⟩ = c' := by
        show (wordOf env _).extractLsb' 0 2 = c'
        rw [hfirst, tagOf_chain]
      have hposition : position ⟨u.val - chains, hs⟩ = p' := by
        show (wordOf env _).extractLsb' 8 2 = p'
        rw [hfirst, tagOf_position]
      refine .inr ⟨⟨u.val - chains, hs⟩, hchain.trans hc.symm, ?_, ?_⟩
      · rw [hposition, hp, hq]
      · rw [hposition, hc]
        exact hstep
  -- What each step is of was made at the step's chain and position.
  have hbefore : ∀ s, Made seed leaf digit first chain position before (chain s) (position s)
      (before s) := by
    intro s
    obtain ⟨c', p', q', -, hfirst, -, -⟩ := hwalked s
    obtain ⟨htag, hvalue⟩ := item_congr env _ _ (hin s)
    have := hmade ⟨s.val, by omega⟩ (chain s) (position s) (by
      show wordOf env routed[s.val][0] = _
      rw [htag]
      show _ = tagOf ((wordOf env walked[s].1[0]).extractLsb' 0 2)
        ((wordOf env walked[s].1[0]).extractLsb' 8 2)
      rw [hfirst, tagOf_chain, tagOf_position])
    rw [show wordsOf env (Item.value routed[(⟨s.val, by omega⟩ : Fin (chains + steps))]) =
      before s from hvalue] at this
    exact this
  have hlast := hmade ⟨steps + i.val, by omega⟩ (BitVec.ofNat 2 i.val) 3#2 (hend i)
  have hi : (BitVec.ofNat 2 i.val).toNat = i.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have := chainEnd_of_made seed leaf digit first chain position before hbefore 3
    (BitVec.ofNat 2 i.val) 3#2 _ rfl hlast
  rw [show chainEnd seed leaf (BitVec.ofNat 2 i.val).toNat (3#2 : BitVec 2).toNat
      (wordsOf env (Item.value routed[(⟨steps + i.val, by omega⟩ : Fin (chains + steps))])) =
    wordsOf env (Item.value routed[steps + i.val]) from rfl] at this
  rw [this]
  show chainEnd seed leaf (BitVec.ofNat 2 i.val).toNat
    ((wordOf env word).extractLsb' (2 * (BitVec.ofNat 2 i.val).toNat) 2).toNat
    (wordsOf env (values[(BitVec.ofNat 2 i.val).toNat]'(show _ < 4 from BitVec.isLt _))) = _
  simp only [hi]
  rfl

/-- A sum of numbers each one more is the sum of the numbers and their count. -/
theorem sum_ofFn_add_one {m : Nat} (f : Fin m → Nat) :
    (List.ofFn fun s => f s + 1).sum = (List.ofFn f).sum + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    rw [ih fun s => f s.succ]
    omega

/-- The position of an item's words: that of its tag. -/
def positionOf (x : Vector Blake3.Word 5) : Nat := (x[0].extractLsb' 8 2).toNat

/-- The positions of items' words. -/
theorem map_positionOf {m : Nat} (env : Env) (v : Vector Item m) :
    (itemWords env v).toList.map positionOf =
      List.ofFn fun t : Fin m => ((wordOf env v[t][0]).extractLsb' 8 2).toNat := by
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn, positionOf,
    getElem_itemWords, getElem_wordsOf]
  rfl

/-- **The digits sum as they must.** If what is routed is what was made, in some order: the
signature's values, each at its chain and digit, and the steps' results, each a position on
from the step's; the first of what is routed is what the steps are of; and the rest is at
position 3; then the positions on the two sides sum alike, and the digits sum to
`3 * chains - steps`, which is `digitSum`. -/
theorem digitSum_of_routed (env : Env) (seed : Vector Blake3.Word 4) (leaf : BitVec 16)
    (word : Value 32) (values : Vector (Vector (Value 32) 4) chains)
    (walked : Vector (Item × Item) steps) (routed : Vector Item (chains + steps))
    (hwalked : ∀ s : Fin steps, ∃ c p q : BitVec 2, q.toNat = p.toNat + 1 ∧
      wordOf env walked[s].1[0] = tagOf c p ∧ wordOf env walked[s].2[0] = tagOf c q ∧
      wordsOf env (Item.value walked[s].2) = stepValue seed leaf c.toNat p.toNat
        (wordsOf env (Item.value walked[s].1)))
    (hperm : (itemWords env routed).toList.Perm (itemWords env
        ((Vector.ofFn fun i : Fin chains =>
          item (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2)) values[i]) ++
            walked.map (·.2))).toList)
    (hin : ∀ s : Fin steps, wordsOf env routed[s.val] = wordsOf env walked[s].1)
    (hend : ∀ i : Fin chains,
      wordOf env routed[steps + i.val][0] = tagOf (BitVec.ofNat 2 i.val) 3#2) :
    ((Vector.ofFn fun i : Fin chains => (wordOf env word).extractLsb' (2 * i.val) 2).toList.map
      (·.toNat)).sum = digitSum := by
  let P : Fin steps → Nat := fun s => ((wordOf env walked[s].1[0]).extractLsb' 8 2).toNat
  have hsum := (hperm.map positionOf).sum_nat
  rw [map_positionOf, map_positionOf] at hsum
  rw [show (List.ofFn fun t : Fin (chains + steps) =>
      ((wordOf env routed[t][0]).extractLsb' 8 2).toNat) =
    List.ofFn (n := steps + chains) fun t =>
      ((wordOf env (routed[t.val]'(by omega))[0]).extractLsb' 8 2).toNat from rfl,
    List.ofFn_add, List.ofFn_add, List.sum_append, List.sum_append] at hsum
  -- What is routed: what the steps are of, then the ends, at position 3.
  have hfirst : (List.ofFn fun s : Fin steps =>
      ((wordOf env (routed[(s.castLE (Nat.le_add_right steps chains)).val]'(by omega))[0]
        ).extractLsb' 8 2).toNat) = List.ofFn P := by
    refine congrArg List.ofFn (funext fun s => ?_)
    show ((wordOf env routed[s.val][0]).extractLsb' 8 2).toNat = _
    rw [← getElem_wordsOf, hin s, getElem_wordsOf]
  have hlast : (List.ofFn fun i : Fin chains =>
      ((wordOf env (routed[(i.natAdd steps).val]'(by omega))[0]).extractLsb' 8 2).toNat) =
        List.ofFn fun _ : Fin chains => 3 := by
    refine congrArg List.ofFn (funext fun i => ?_)
    show ((wordOf env routed[steps + i.val][0]).extractLsb' 8 2).toNat = _
    rw [hend i, tagOf_position]
    rfl
  -- What was made: the signature's values at their digits, then the steps' results.
  have hgiven : (List.ofFn fun i : Fin chains =>
      ((wordOf env ((Vector.ofFn fun i : Fin chains =>
          item (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2)) values[i]) ++
            walked.map (·.2))[i.castLE (Nat.le_add_right chains steps)][0]).extractLsb'
        8 2).toNat) =
      List.ofFn fun i : Fin chains => ((wordOf env word).extractLsb' (2 * i.val) 2).toNat := by
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Fin.getElem_fin, Fin.val_castLE, Vector.getElem_append, i.isLt, dite_true,
      Vector.getElem_ofFn]
    show ((wordOf env (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2))).extractLsb'
      8 2).toNat = _
    rw [wordOf_tagWord, tagOf_position,
      wordOf_slice env word (by have : i.val < 4 := i.isLt; omega)]
  have hmade : (List.ofFn fun s : Fin steps =>
      ((wordOf env ((Vector.ofFn fun i : Fin chains =>
          item (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2)) values[i]) ++
            walked.map (·.2))[s.natAdd chains][0]).extractLsb' 8 2).toNat) =
      List.ofFn fun s => P s + 1 := by
    refine congrArg List.ofFn (funext fun s => ?_)
    simp only [Fin.getElem_fin, Fin.val_natAdd, Vector.getElem_append,
      show ¬ chains + s.val < chains by omega, dite_false, Nat.add_sub_cancel_left,
      Vector.getElem_map]
    obtain ⟨c, p, q, hq, h₁, h₂, -⟩ := hwalked s
    show ((wordOf env walked[s].2[0]).extractLsb' 8 2).toNat =
      ((wordOf env walked[s].1[0]).extractLsb' 8 2).toNat + 1
    rw [h₁, h₂, tagOf_position, tagOf_position, hq]
  rw [hfirst, hlast, hgiven, hmade, sum_ofFn_add_one P] at hsum
  rw [show (List.ofFn fun _ : Fin chains => 3).sum = 12 from rfl] at hsum
  simp only [Vector.toList_ofFn, List.map_ofFn, Function.comp_def]
  have : steps = 6 := rfl
  show _ = 6
  omega

/-! ## The program -/

/-- The words of values, as a list. -/
theorem toList_wordsOf {w n : Nat} (env : Env) (v : Vector (Value w) n) :
    (wordsOf env v).toList = v.toList.map (wordOf env) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [wordsOf]

/-- **What the program builds.** In every environment its log holds in: the digits of the
digest of the public message and the counter sum to 6, and the public key's words are those
of the hash of each chain's end from the signature's value at its digit. -/
theorem program_builds (publics : Vector (Value 64) 8) :
    Spec (program publics) fun h env =>
      let seed := wordsOf env (halfWords publics[0] publics[1])
      let message := wordsOf env (halfWords publics[2] publics[3])
      let leaf := wordOf env h.leaf
      let digest := tweak seed (addressWords 3 leaf 0 0)
        (message.toList ++ [wordOf env h.counter]) 20
      ((Vector.ofFn fun i : Fin chains => digest[0].extractLsb' (2 * i.val) 2).toList.map
        (·.toNat)).sum = digitSum ∧
      ∃ key : Vector (Value 32) 8,
        (∀ j : Fin 4, wordOf env #v[publics[4], publics[5], publics[6], publics[7]][j] =
          joined (wordOf env key[2 * j.val]) (wordOf env key[2 * j.val + 1])) ∧
        wordsOf env key = tweak seed (addressWords 5 leaf 0 0)
          ((List.ofFn fun i : Fin chains =>
            (chainEnd seed leaf i.val (digest[0].extractLsb' (2 * i.val) 2).toNat
              (wordsOf env h.values[i])).toList).flatten) 64 := by
  unfold program
  refine Spec.seq (Spec.true _) fun leaf => Spec.seq (Spec.true _) fun counter =>
    Spec.seq (tweakHash_spec _ _ _ 20) fun digest =>
    Spec.seq (Spec.true _) fun values =>
    Spec.seq (Spec.ofFnM fun _ => step_spec _ leaf) fun walked =>
    Spec.seq (route_perm _ _) fun routed =>
    Spec.seq (Spec.ofFnM fun s : Fin steps => Spec.ofFnM fun k : Fin 5 =>
      assertEqual_spec _ _) fun _ =>
    Spec.seq (Spec.ofFnM fun i : Fin chains => assertEqual_spec _ _) fun _ =>
    Spec.seq (tweakHash_spec _ _ _ 64) fun key =>
    Spec.seq (assertPublicWords_spec key _) fun _ =>
    Spec.pure fun env hpub hkey hends hins hperm hwalked _ hdigest _ _ => ?_
  dsimp only at hdigest hkey hperm ⊢
  rw [wordsOf_address, wordsOf_blockOf, tweakWords_block, wordOf_constant, wordOf_constant,
    List.map_append, ← toList_wordsOf] at hdigest
  have h0 : wordOf env digest[0] = (tweak (wordsOf env (halfWords publics[0] publics[1]))
      (addressWords 3 (wordOf env leaf) 0 0)
      ((wordsOf env (halfWords publics[2] publics[3])).toList ++ [wordOf env counter]) 20)[0] := by
    rw [← getElem_wordsOf, hdigest]
    rfl
  have hin : ∀ s : Fin steps, wordsOf env routed[s.val] = wordsOf env walked[s].1 := fun s => by
    apply Vector.ext; intro k hk
    rw [getElem_wordsOf, getElem_wordsOf]
    exact hins s ⟨k, hk⟩
  have hend : ∀ i : Fin chains,
      wordOf env routed[steps + i.val][0] = tagOf (BitVec.ofNat 2 i.val) 3#2 := fun i => by
    rw [hends i, wordOf_tagWord, wordOf_constant, wordOf_constant]
  refine ⟨?_, key, hpub, ?_⟩
  · rw [← h0]
    exact digitSum_of_routed env _ (wordOf env leaf) digest[0] values walked routed hwalked hperm
      hin hend
  · have hvalues := ends_of_routed env _ (wordOf env leaf) digest[0] values walked routed hwalked
      (exists_of_perm env hperm) hin hend
    have hlist : List.map (wordOf env) (List.flatMap (fun x => x.toList)
        (Vector.ofFn fun i : Fin chains => Item.value routed[steps + i.val]).toList) =
        (List.ofFn fun i : Fin chains =>
          (chainEnd (wordsOf env (halfWords publics[0] publics[1])) (wordOf env leaf) i.val
            ((tweak (wordsOf env (halfWords publics[0] publics[1]))
              (addressWords 3 (wordOf env leaf) 0 0)
              ((wordsOf env (halfWords publics[2] publics[3])).toList ++ [wordOf env counter])
              20)[0].extractLsb' (2 * i.val) 2).toNat
            (wordsOf env values[i])).toList).flatten := by
      simp only [Vector.toList_ofFn, List.flatMap_def, List.map_flatten, List.map_ofFn]
      refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
      show List.map (wordOf env) (Item.value routed[steps + i.val]).toList = _
      rw [← toList_wordsOf, hvalues i, h0]
      rfl
    rw [hkey, wordsOf_address, wordsOf_blockOf, tweakWords_block, wordOf_constant,
      wordOf_constant, hlist]
    rfl

/-! ## The public words -/

theorem joined_low (a b : BitVec 32) : (joined a b).extractLsb' 0 32 = a :=
  (joined_inj (joined_halves (joined a b))).1

theorem joined_high (a b : BitVec 32) : (joined a b).extractLsb' 32 32 = b :=
  (joined_inj (joined_halves (joined a b))).2

/-- The halves of two public words that hold four words are those words. -/
theorem wordsOf_halfWords (env : Env) (low high : Value 64) (v : Vector Blake3.Word 4)
    (hl : wordOf env low = joined v[0] v[1]) (hh : wordOf env high = joined v[2] v[3]) :
    wordsOf env (halfWords low high) = v := by
  apply Vector.ext; intro j hj
  rw [getElem_wordsOf]
  match j, hj with
  | 0, _ =>
    show wordOf env (low.slice 0 32) = _
    rw [wordOf_slice env low (by omega), hl, joined_low]
  | 1, _ =>
    show wordOf env (low.slice 32 32) = _
    rw [wordOf_slice env low (by omega), hl, joined_high]
  | 2, _ =>
    show wordOf env (high.slice 0 32) = _
    rw [wordOf_slice env high (by omega), hh, joined_low]
  | 3, _ =>
    show wordOf env (high.slice 32 32) = _
    rw [wordOf_slice env high (by omega), hh, joined_high]

/-- The statement's words, in the order of the public input. -/
theorem getD_words (x : Statement) (k : Nat) :
    (x.seed.toList ++ x.message.toList ++ x.key.toList).getD k 0 =
      if h : k < 4 then x.seed[k] else if h : k < 8 then x.message[k - 4]
      else if h : k < 16 then x.key[k - 8] else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    Vector.length_toList]
  by_cases h4 : k < 4
  · simp [h4, show k < 8 by omega]
  · by_cases h8 : k < 8
    · have : k - 4 < 4 := by omega
      simp [h4, h8, this]
    · by_cases h16 : k < 16
      · have : k - 8 < 8 := by omega
        simp [h4, h8, h16, this]
      · have : ¬ k - 8 < 8 := by omega
        simp [h4, h8, h16, this]

/-- A statement's words, in the order of the public input. -/
def words (x : Statement) : List Blake3.Word := x.seed.toList ++ x.message.toList ++ x.key.toList

theorem words_seed (x : Statement) (k : Nat) (h : k < 4) : (words x).getD k 0 = x.seed[k] := by
  rw [words, getD_words, dite_eq_left h]

theorem words_message (x : Statement) (k : Nat) (h : k < 4) :
    (words x).getD (4 + k) 0 = x.message[k] := by
  rw [words, getD_words, dite_eq_right (by omega), dite_eq_left (by omega)]
  simp

theorem words_key (x : Statement) (k : Nat) (h : k < 8) :
    (words x).getD (8 + k) 0 = x.key[k] := by
  rw [words, getD_words, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  simp

/-- A public word of a statement: two of its words, joined. -/
theorem encodePublic_eq (x : Statement) (j : Nat) (hj : j < 8) :
    encodePublic x ⟨j, hj⟩ = joined ((words x).getD (2 * j) 0) ((words x).getD (2 * j + 1) 0) :=
  rfl

/-! ## Soundness -/

/-- In an environment where the public words are a statement's and the program's log holds,
the program's handles hold a signature in the relation with the statement. -/
theorem relation_of_holds (x : Statement) (env : Env)
    (hp : ∀ j : Fin 8, wordOf env (publicValues 8)[j] = encodePublic x j)
    (hlog : Entry.HoldsAll env ((program (publicValues 8)).run (Circuit.start 8)).2.2) :
    Relation x (extract env) := by
  obtain ⟨hsum, key, hpub, hkey⟩ := program_builds (publicValues 8) (Circuit.start 8) env hlog
  rw [← handles_eq] at hsum hkey
  have hword : ∀ (j : Nat) (hj : j < 8), wordOf env (publicValues 8)[j] =
      joined ((words x).getD (2 * j) 0) ((words x).getD (2 * j + 1) 0) :=
    fun j hj => (hp ⟨j, hj⟩).trans (encodePublic_eq x j hj)
  have hseed : wordsOf env (halfWords (publicValues 8)[0] (publicValues 8)[1]) = x.seed :=
    wordsOf_halfWords env _ _ _
      ((hword 0 (by omega)).trans (by rw [← words_seed x 0 (by omega), ← words_seed x 1 (by omega)]))
      ((hword 1 (by omega)).trans (by rw [← words_seed x 2 (by omega), ← words_seed x 3 (by omega)]))
  have hmessage : wordsOf env (halfWords (publicValues 8)[2] (publicValues 8)[3]) = x.message :=
    wordsOf_halfWords env _ _ _
      ((hword 2 (by omega)).trans
        (by rw [← words_message x 0 (by omega), ← words_message x 1 (by omega)]))
      ((hword 3 (by omega)).trans
        (by rw [← words_message x 2 (by omega), ← words_message x 3 (by omega)]))
  rw [hseed, hmessage] at hsum hkey
  -- The key's words are the statement's.
  have k0 : wordOf env key[0] = x.key[0] ∧ wordOf env key[1] = x.key[1] := by
    have h₁ : wordOf env (publicValues 8)[4] =
        joined (wordOf env key[0]) (wordOf env key[1]) := hpub ⟨0, by omega⟩
    have h₂ : wordOf env (publicValues 8)[4] = joined x.key[0] x.key[1] :=
      (hword 4 (by omega)).trans (by
        rw [← words_key x 0 (by omega), ← words_key x 1 (by omega)])
    exact joined_inj (h₁.symm.trans h₂)
  have k1 : wordOf env key[2] = x.key[2] ∧ wordOf env key[3] = x.key[3] := by
    have h₁ : wordOf env (publicValues 8)[5] =
        joined (wordOf env key[2]) (wordOf env key[3]) := hpub ⟨1, by omega⟩
    have h₂ : wordOf env (publicValues 8)[5] = joined x.key[2] x.key[3] :=
      (hword 5 (by omega)).trans (by
        rw [← words_key x 2 (by omega), ← words_key x 3 (by omega)])
    exact joined_inj (h₁.symm.trans h₂)
  have k2 : wordOf env key[4] = x.key[4] ∧ wordOf env key[5] = x.key[5] := by
    have h₁ : wordOf env (publicValues 8)[6] =
        joined (wordOf env key[4]) (wordOf env key[5]) := hpub ⟨2, by omega⟩
    have h₂ : wordOf env (publicValues 8)[6] = joined x.key[4] x.key[5] :=
      (hword 6 (by omega)).trans (by
        rw [← words_key x 4 (by omega), ← words_key x 5 (by omega)])
    exact joined_inj (h₁.symm.trans h₂)
  have k3 : wordOf env key[6] = x.key[6] ∧ wordOf env key[7] = x.key[7] := by
    have h₁ : wordOf env (publicValues 8)[7] =
        joined (wordOf env key[6]) (wordOf env key[7]) := hpub ⟨3, by omega⟩
    have h₂ : wordOf env (publicValues 8)[7] = joined x.key[6] x.key[7] :=
      (hword 7 (by omega)).trans (by
        rw [← words_key x 6 (by omega), ← words_key x 7 (by omega)])
    exact joined_inj (h₁.symm.trans h₂)
  have hwords : wordsOf env key = x.key := by
    apply Vector.ext; intro k hk
    rw [getElem_wordsOf]
    match k, hk with
    | 0, _ => exact k0.1
    | 1, _ => exact k0.2
    | 2, _ => exact k1.1
    | 3, _ => exact k1.2
    | 4, _ => exact k2.1
    | 5, _ => exact k2.2
    | 6, _ => exact k3.1
    | 7, _ => exact k3.2
  refine ⟨hsum, ?_⟩
  rw [← hwords, hkey]
  have hl : (extract env).leaf = wordOf env handles.leaf := rfl
  have hc : (extract env).counter = wordOf env handles.counter := rfl
  have hv : ∀ i : Fin chains, (extract env).values[i] = wordsOf env handles.values[i] :=
    fun i => by
      rw [Fin.getElem_fin]
      unfold extract
      rw [Vector.getElem_ofFn]
  have hd : ∀ i : Fin chains, (digits x (extract env))[i] =
      ((tweak x.seed (addressWords 3 (extract env).leaf 0 0)
        (x.message.toList ++ [(extract env).counter]) 20)[0]).extractLsb' (2 * i.val) 2 :=
    fun i => by
      rw [Fin.getElem_fin]
      unfold digits
      rw [Vector.getElem_ofFn]
  simp only [hd, hv]
  rw [hl, hc]

/-- **Soundness of the chains.** Every witness that satisfies the chip system on a statement's
public input holds a signature in the relation with the statement. -/
theorem sound (x : Statement) (W : R1CS.Witness circuit.compiled.wordLog)
    (hsat : circuit.compiled.Satisfies (encodePublic x) W) :
    Relation x (extract (circuit.env circuit.compiled W)) :=
  relation_of_holds x _ (circuit.sound_public_compiled (encodePublic x) W hsat)
    (circuit.sound_compiled (encodePublic x) W hsat)

/-- **Every public input is a statement's**: the public words are eight whole 64-bit words, so
`sound` covers every public input the system can be satisfied on. -/
theorem public_encodes (pub : R1CS.PublicInput 8) : ∃ x, pub = encodePublic x := by
  refine ⟨{ seed := #v[(pub 0).extractLsb' 0 32, (pub 0).extractLsb' 32 32,
              (pub 1).extractLsb' 0 32, (pub 1).extractLsb' 32 32]
            message := #v[(pub 2).extractLsb' 0 32, (pub 2).extractLsb' 32 32,
              (pub 3).extractLsb' 0 32, (pub 3).extractLsb' 32 32]
            key := #v[(pub 4).extractLsb' 0 32, (pub 4).extractLsb' 32 32,
              (pub 5).extractLsb' 0 32, (pub 5).extractLsb' 32 32,
              (pub 6).extractLsb' 0 32, (pub 6).extractLsb' 32 32,
              (pub 7).extractLsb' 0 32, (pub 7).extractLsb' 32 32] }, ?_⟩
  funext j
  match j with
  | ⟨0, _⟩ =>
    rw [encodePublic_eq _ 0 (by omega)]
    show pub 0 = joined ((words _).getD 0 0) ((words _).getD 1 0)
    rw [words_seed _ 0 (by omega), words_seed _ 1 (by omega)]
    exact (joined_halves (pub 0)).symm
  | ⟨1, _⟩ =>
    rw [encodePublic_eq _ 1 (by omega)]
    show pub 1 = joined ((words _).getD 2 0) ((words _).getD 3 0)
    rw [words_seed _ 2 (by omega), words_seed _ 3 (by omega)]
    exact (joined_halves (pub 1)).symm
  | ⟨2, _⟩ =>
    rw [encodePublic_eq _ 2 (by omega)]
    show pub 2 = joined ((words _).getD (4 + 0) 0) ((words _).getD (4 + 1) 0)
    rw [words_message _ 0 (by omega), words_message _ 1 (by omega)]
    exact (joined_halves (pub 2)).symm
  | ⟨3, _⟩ =>
    rw [encodePublic_eq _ 3 (by omega)]
    show pub 3 = joined ((words _).getD (4 + 2) 0) ((words _).getD (4 + 3) 0)
    rw [words_message _ 2 (by omega), words_message _ 3 (by omega)]
    exact (joined_halves (pub 3)).symm
  | ⟨4, _⟩ =>
    rw [encodePublic_eq _ 4 (by omega)]
    show pub 4 = joined ((words _).getD (8 + 0) 0) ((words _).getD (8 + 1) 0)
    rw [words_key _ 0 (by omega), words_key _ 1 (by omega)]
    exact (joined_halves (pub 4)).symm
  | ⟨5, _⟩ =>
    rw [encodePublic_eq _ 5 (by omega)]
    show pub 5 = joined ((words _).getD (8 + 2) 0) ((words _).getD (8 + 3) 0)
    rw [words_key _ 2 (by omega), words_key _ 3 (by omega)]
    exact (joined_halves (pub 5)).symm
  | ⟨6, _⟩ =>
    rw [encodePublic_eq _ 6 (by omega)]
    show pub 6 = joined ((words _).getD (8 + 4) 0) ((words _).getD (8 + 5) 0)
    rw [words_key _ 4 (by omega), words_key _ 5 (by omega)]
    exact (joined_halves (pub 6)).symm
  | ⟨7, _⟩ =>
    rw [encodePublic_eq _ 7 (by omega)]
    show pub 7 = joined ((words _).getD (8 + 6) 0) ((words _).getD (8 + 7) 0)
    rw [words_key _ 6 (by omega), words_key _ 7 (by omega)]
    exact (joined_halves (pub 7)).symm

end Examples.Chains
