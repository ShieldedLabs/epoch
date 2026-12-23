import Epoch.Proofs.Arithmetization.Reads
import Epoch.Proofs.Examples.Chains
import Epoch.Proofs.Gadgets.Triangle
import Epoch.Proofs.Arithmetization.Complete

/-!
# Completeness of the chains, and what their system accepts

The witness generated from the private inputs of a signature in the relation with a statement
satisfies the chip system the circuit compiles to on the statement's public input (`complete`).
With soundness, the system the circuit is exported as holds a signature at fixed places
(`decodes`): every signature in the relation is held by some vector that satisfies it on the
statement's words, and whatever satisfies it holds a signature of the statement it is
satisfied on.

An honest prover can run each gadget (`digitSumChip_honest`, `step_honest`, and the tweakable
hash's, the chain step's and the routing's rules with theirs), and so the program
(`program_honest`), given switch settings that route what is made to what is wanted. The
generator's settings are such settings (`settings_route`): what is made, the signature's values
and the steps' results, is what is wanted, the steps' inputs and the chains' ends, in another
order (`made_perm`, chain by chain: `chainSteps_made`), and the triangle's settings make of its
items whatever is wanted that is the items in another order
(`Network.apply_triangleSettings`). The private inputs the generator gives are those the
program was run on (`privateInputs_eq`).
-/

namespace Examples.Chains

open Arithmetization Gadgets Gadgets.Blake3

/-! ## The gadgets -/

/-- **An honest prover can run the digit sum chip**, on a word in scope. -/
theorem digitSumChip_honest (word : Value 32) {c : Counters} {pre : Env → Prop}
    (hw : word.term.Below c) :
    Honest (call digitSumChip word) c pre (fun r c' => r.term.Below c') fun _ _ => True := by
  unfold digitSumChip
  refine (call_honest (I := Value 32) (O := Value 8) (P := fun _ => True)
    (R := fun _ _ => True) ?_ _ word ((below_value _).mpr hw) fun _ _ => trivial).mono
    (fun _ h => h) (fun r c' h => (below_value _).mp h) fun _ _ _ h => h
  have hw₀ := (below_value _).mp (below_ofVectors (Value 32))
  refine Honest.seq (wrappingAdd_honest _ _ (by omega) (by scope) (by scope))
    fun s₁ c₁ h₁ hs₁ => Honest.seq (wrappingAdd_honest _ _ (by omega) (by scope) (by scope))
      fun s₂ c₂ h₂ hs₂ => (wrappingAdd_honest _ _ (by omega) (by scope) (by scope)).mono
        (fun _ _ => trivial) (fun r c' h => (below_value _).mpr h) fun _ _ _ h => h

theorem below_address {c : Counters} {type : Nat} {leaf a : Value 16} {b : Value 32}
    (hl : leaf.term.Below c) (ha : a.term.Below c) (hb : b.term.Below c) :
    Wires.Below c (Address.words ⟨type, 0, Value.constant 32 0, leaf, a, b⟩) :=
  below_of_getElem fun i hi => by
    match i, hi with
    | 0, _ => exact below_xor (below_constant _ _ _) (below_place (below_constant _ _ _) _ _ _ _)
    | 1, _ => exact below_xor (below_place (below_constant _ _ _) _ _ _ _) (below_place hl _ _ _ _)
    | 2, _ => exact below_xor (below_place ha _ _ _ _) (below_place hb _ _ _ _)
    | 3, _ => exact below_place hb _ _ _ _

theorem below_tagWord {c : Counters} {chain position : Value 2} (hc : chain.term.Below c)
    (hp : position.term.Below c) : (tagWord chain position).term.Below c :=
  below_xor (below_place hc _ _ _ _) (below_place hp _ _ _ _)

theorem below_item {c : Counters} {tag : Value 32} {value : Vector (Value 32) 4}
    (ht : tag.term.Below c) (hv : Wires.Below c value) : Wires.Below c (item tag value) :=
  below_of_getElem fun i hi => by
    match i, hi with
    | 0, _ => exact ht
    | 1, _ | 2, _ | 3, _ | 4, _ => exact below_getElem hv _ _

/-- **A step**, of chain `cv` at position `pv`, at most 2, from the value `v`: the next six of
the private inputs. -/
theorem step_honest (seed : Vector (Value 32) 4) (leaf : Value 16) (cv pv : BitVec 2)
    (v : Vector Blake3.Word 4) (hp : pv.toNat ≤ 2) {c : Counters} {pre : Env → Prop}
    (hs : Wires.Below c seed) (hl : leaf.term.Below c) :
    Honest (step seed leaf) c pre (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => wordOf e r.1[0] = tagOf cv pv ∧ wordsOf e (Item.value r.1) = v)
      ([fun i => cv.getLsbD i, fun i => pv.getLsbD i] ++ bitsOf v) := by
  unfold step
  refine Honest.seq (privateInput_honest 2 cv) (fun chain c₁ h₁ hchain =>
    Honest.seq (privateInput_honest 2 pv) (fun position c₂ h₂ hposition =>
      Honest.seq (assertAndZero_honest _ _ (by scope) (by scope) fun e he => ?_)
        (fun _ c₃ h₃ _ => Honest.seq (chainStep_honest seed _ v (by scope) ?_)
          (fun ⟨value, next⟩ c₄ h₄ hstep => Honest.pure ⟨?_, ?_⟩ fun e he => ⟨?_, ?_⟩))))
    (by simp)
  · have hzero : ∀ p : BitVec 2, p.toNat ≤ 2 → p.extractLsb' 0 1 &&& p.extractLsb' 1 1 = 0 := by
      decide
    rw [wordOf_slice e position (by omega), wordOf_slice e position (by omega), he.1]
    exact hzero pv hp
  · exact below_address (by scope) (by scope) (by scope)
  · exact below_item (below_tagWord (by scope) (by scope)) hstep.1
  · exact below_item (below_tagWord (by scope) (below_xor (below_xor (by scope) (by scope))
      (below_xor (by scope) (by scope)))) hstep.2
  · obtain ⟨-, -, hposition', hchain', -⟩ := he
    show wordOf e (tagWord chain position) = _
    rw [wordOf_tagWord, hposition', hchain']
  · rw [wordsOf_value]
    exact he.1

/-! ## What is made is what is wanted, in another order -/

theorem chainSteps_length (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain : Nat) :
    ∀ (count position : Nat) (value : Vector Blake3.Word 4),
      (chainSteps seed leaf chain position count value).length = count
  | 0, _, _ => rfl
  | count + 1, position, value => by
    rw [chainSteps, List.length_cons, chainSteps_length seed leaf chain count]

theorem chainSteps_mem (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain : Nat) :
    ∀ (count position : Nat) (value : Vector Blake3.Word 4),
      ∀ s ∈ chainSteps seed leaf chain position count value,
        s.1 = chain ∧ s.2.1 < position + count
  | 0, _, _, s, h => by simp [chainSteps] at h
  | count + 1, position, value, s, h => by
    rw [chainSteps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, by show position < _; omega⟩
    · have := chainSteps_mem seed leaf chain count (position + 1) _ s h
      exact ⟨this.1, by omega⟩

/-- **A chain's items.** The value a chain starts from and what its steps make are what its
steps are of and its end. -/
theorem chainSteps_made (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain : Nat) :
    ∀ (count position : Nat) (value : Vector Blake3.Word 4), position + count = 3 →
      itemW chain position value ::
          (chainSteps seed leaf chain position count value).map (stepOut seed leaf) =
        (chainSteps seed leaf chain position count value).map stepIn ++
          [itemW chain 3 (chainEnd seed leaf chain position value)]
  | 0, position, value, h => by
    obtain rfl : position = 3 := by omega
    simp [chainSteps, chainEnd]
  | count + 1, position, value, h => by
    rw [chainSteps, List.map_cons, List.map_cons,
      chainEnd_step seed leaf chain (by omega) value]
    show _ :: (itemW chain (position + 1) _ :: _) = _
    rw [chainSteps_made seed leaf chain count (position + 1) _ (by omega)]
    rfl

theorem perm_map_flatMap {α β : Type} (g : α → β) (o : α → List β) :
    ∀ l : List α, (l.map g ++ l.flatMap o).Perm (l.flatMap fun a => g a :: o a)
  | [] => .refl _
  | a :: l => by
    simp only [List.map_cons, List.flatMap_cons, List.cons_append]
    refine List.Perm.cons _ ?_
    have h : (l.map g ++ (o a ++ l.flatMap o)).Perm (o a ++ (l.map g ++ l.flatMap o)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    exact h.trans ((perm_map_flatMap g o l).append_left _)

theorem perm_flatMap_map {α β : Type} (n : α → List β) (e : α → β) :
    ∀ l : List α, (l.flatMap fun a => n a ++ [e a]).Perm (l.flatMap n ++ l.map e)
  | [] => .refl _
  | a :: l => by
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, List.singleton_append]
    exact List.Perm.append_left _
      (((perm_flatMap_map n e l).cons (e a)).trans List.perm_middle.symm)

/-- **What is made is what is wanted, in another order.** -/
theorem made_perm (x : Statement) (w : Signature) : (made x w).Perm (wanted x w) := by
  unfold made wanted walk
  rw [List.map_flatMap, List.map_flatMap]
  refine (perm_map_flatMap _ _ _).trans ?_
  have h : (fun i : Fin chains => itemW i.val (digits x w)[i].toNat w.values[i] ::
      (chainSteps x.seed w.leaf i.val (digits x w)[i].toNat (3 - (digits x w)[i].toNat)
        w.values[i]).map (stepOut x.seed w.leaf)) = fun i =>
      (chainSteps x.seed w.leaf i.val (digits x w)[i].toNat (3 - (digits x w)[i].toNat)
        w.values[i]).map stepIn ++
        [itemW i.val 3 (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i])] :=
    funext fun i => chainSteps_made x.seed w.leaf i.val _ _ _ (by
      have := (digits x w)[i].isLt
      omega)
  rw [h]
  exact perm_flatMap_map _ _ _

theorem toList_four {α : Type} (v : Vector α 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [Vector.getElem_toList]
  have hi : i < 4 := by simpa using h₂
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem length_flatMap_four {α : Type} (f : Fin 4 → List α) :
    ((List.finRange 4).flatMap f).length =
      (f 0).length + (f 1).length + (f 2).length + (f 3).length := by
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, Nat.add_zero,
    Nat.add_assoc]
  rfl

/-- With digits that sum as they must, the steps are as many as the circuit has. -/
theorem walk_length (x : Statement) (w : Signature)
    (h : ((digits x w).toList.map (·.toNat)).sum = digitSum) : (walk x w).length = steps := by
  unfold walk
  generalize digits x w = d at h ⊢
  rw [toList_four] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  have h₀ := d[0].isLt
  have h₁ := d[1].isLt
  have h₂ := d[2].isLt
  have h₃ := d[3].isLt
  have hsteps : steps = 6 := rfl
  have hsum : digitSum = 6 := rfl
  refine (length_flatMap_four _).trans ?_
  simp only [chainSteps_length, Fin.getElem_fin]
  show 3 - d[0].toNat + (3 - d[1].toNat) + (3 - d[2].toNat) + (3 - d[3].toNat) = steps
  omega

theorem walk_mem (x : Statement) (w : Signature) :
    ∀ s ∈ walk x w, s.1 < chains ∧ s.2.1 < 3 := by
  intro s hs
  unfold walk at hs
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hs
  generalize digits x w = d at hi
  have h := chainSteps_mem _ _ _ _ _ _ s hi
  have hd := d[i].isLt
  exact ⟨h.1 ▸ i.isLt, by omega⟩

/-- Step `s` of the walk: its chain, its position and the value it is of. -/
def entry (x : Statement) (w : Signature) (h : (walk x w).length = steps) (s : Fin steps) :
    Nat × Nat × Vector Blake3.Word 4 :=
  (walk x w)[s.val]'(by rw [h]; exact s.isLt)

theorem entry_lt (x : Statement) (w : Signature) (h : (walk x w).length = steps)
    (s : Fin steps) : (entry x w h s).1 < chains ∧ (entry x w h s).2.1 < 3 :=
  walk_mem x w _ (List.getElem_mem _)

theorem madeV_given (x : Statement) (w : Signature) (h : (walk x w).length = steps)
    (i : Fin chains) :
    (madeV x w h)[i.val] = itemW i.val (digits x w)[i].toNat w.values[i] := by
  simp only [madeV, made, Vector.getElem_mk, List.getElem_toArray]
  rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_finRange]
  rfl

theorem madeV_step (x : Statement) (w : Signature) (h : (walk x w).length = steps)
    (s : Fin steps) :
    (madeV x w h)[chains + s.val] = stepOut x.seed w.leaf (entry x w h s) := by
  simp only [madeV, made, Vector.getElem_mk, List.getElem_toArray]
  rw [List.getElem_append_right (by simp), List.getElem_map]
  simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
  rfl

theorem wantedV_step (x : Statement) (w : Signature) (h : (walk x w).length = steps)
    (s : Fin steps) : (wantedV x w h)[s.val] = stepIn (entry x w h s) := by
  simp only [wantedV, wanted, Vector.getElem_mk, List.getElem_toArray]
  rw [List.getElem_append_left (by simp [h]), List.getElem_map]
  rfl

theorem wantedV_end (x : Statement) (w : Signature) (h : (walk x w).length = steps)
    (i : Fin chains) :
    (wantedV x w h)[steps + i.val] =
      itemW i.val 3 (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i]) := by
  simp only [wantedV, wanted, Vector.getElem_mk, List.getElem_toArray]
  rw [List.getElem_append_right (by simp [h]), List.getElem_map, List.getElem_finRange]
  simp only [List.length_map, h, Nat.add_sub_cancel_left]
  rfl

/-- **The settings route what is made to what is wanted.** -/
theorem settings_route (x : Statement) (w : Signature) (h : (walk x w).length = steps) :
    (settings x w).length = (Network.triangle (chains + steps)).length ∧
      Network.apply (Network.triangle (chains + steps)) (settings x w) (madeV x w h) =
        wantedV x w h := by
  simp only [settings, h, ↓reduceDIte]
  exact Network.apply_triangleSettings _ _ (made_perm x w)

/-! ## What the program's values hold -/

/-- An item with a tag and a value holds their words. -/
theorem wordsOf_item (e : Env) (it : Item) (c p : Nat) (v : Vector Blake3.Word 4)
    (ht : wordOf e it[0] = tagOf (BitVec.ofNat 2 c) (BitVec.ofNat 2 p))
    (hv : wordsOf e (Item.value it) = v) : wordsOf e it = itemW c p v := by
  have hval : ∀ (j : Nat) (hj : j < 4), wordOf e (Item.value it)[j] = v[j] := fun j hj => by
    rw [← getElem_wordsOf, hv]
  apply Vector.ext; intro k hk
  rw [getElem_wordsOf]
  match k, hk with
  | 0, _ => exact ht
  | 1, _ => exact hval 0 (by omega)
  | 2, _ => exact hval 1 (by omega)
  | 3, _ => exact hval 2 (by omega)
  | 4, _ => exact hval 3 (by omega)

/-- An item that holds a value's words has that value. -/
theorem wordsOf_value_of_item (e : Env) (it : Item) (c p : Nat) (v : Vector Blake3.Word 4)
    (h : wordsOf e it = itemW c p v) : wordsOf e (Item.value it) = v := by
  have hword : ∀ (j : Nat) (hj : j < 5), wordOf e it[j] = (itemW c p v)[j] := fun j hj => by
    rw [← getElem_wordsOf, h]
  apply Vector.ext; intro k hk
  rw [getElem_wordsOf]
  match k, hk with
  | 0, _ => exact hword 1 (by omega)
  | 1, _ => exact hword 2 (by omega)
  | 2, _ => exact hword 3 (by omega)
  | 3, _ => exact hword 4 (by omega)

theorem below_halfWords {c : Counters} {low high : Value 64} (hl : low.term.Below c)
    (hh : high.term.Below c) : Wires.Below c (halfWords low high) :=
  below_of_getElem fun i hi => by
    match i, hi with
    | 0, _ | 1, _ => exact below_slice hl _ _
    | 2, _ | 3, _ => exact below_slice hh _ _

theorem below_of_mem {c : Counters} {w n : Nat} {v : Vector (Value w) n} (h : Wires.Below c v) :
    ∀ x ∈ v.toList, x.term.Below c := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hx)
  exact below_getElem h i hi

theorem below_itemValue {c : Counters} {it : Item} (h : Wires.Below c it) :
    Wires.Below c (Item.value it) :=
  below_of_getElem fun i hi => by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact below_getElem h _ _

/-- The word the digits are read from: the first of the digest of the message and the
counter. -/
def digestWord (x : Statement) (w : Signature) : Blake3.Word :=
  (tweak x.seed (addressWords 3 w.leaf 0 0) (x.message.toList ++ [w.counter]) 20)[0]

theorem digits_getElem (x : Statement) (w : Signature) (i : Fin chains) :
    (digits x w)[i] = (digestWord x w).extractLsb' (2 * i.val) 2 := by
  rw [Fin.getElem_fin]
  unfold digits digestWord
  rw [Vector.getElem_ofFn]

/-- Digits that sum to 6 have the total 6. -/
theorem digitTotal_of_sum (word : BitVec 32)
    (h : ((Vector.ofFn fun i : Fin chains => word.extractLsb' (2 * i.val) 2).toList.map
      (·.toNat)).sum = digitSum) : digitTotal word = 6#8 := by
  have h : ((Vector.ofFn fun i : Fin 4 => word.extractLsb' (2 * i.val) 2).toList.map
    (·.toNat)).sum = 6 := h
  have h₀ := (word.extractLsb' 0 2).isLt
  have h₁ := (word.extractLsb' 2 2).isLt
  have h₂ := (word.extractLsb' 4 2).isLt
  have h₃ := (word.extractLsb' 6 2).isLt
  simp only [Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_succ, Nat.mul_zero, Nat.zero_add,
    Nat.reduceAdd, Nat.reduceMul] at h
  apply BitVec.eq_of_toNat_eq
  simp only [digitTotal, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem digitTotal_digestWord (x : Statement) (w : Signature)
    (h : ((digits x w).toList.map (·.toNat)).sum = digitSum) :
    digitTotal (digestWord x w) = 6#8 := by
  unfold digits at h
  exact digitTotal_of_sum _ h

/-- The digest's first word is the word the digits are read from. -/
theorem wordOf_digest (x : Statement) (w : Signature) (e : Env) (seed message : Vector (Value 32) 4)
    (leaf : Value 16) (counter : Value 32) (digest : Vector (Value 32) 8)
    (hs : wordsOf e seed = x.seed) (hm : wordsOf e message = x.message)
    (hl : wordOf e leaf = w.leaf) (hc : wordOf e counter = w.counter)
    (hd : wordsOf e digest = tweakWords (wordsOf e seed)
      (wordsOf e (Address.words ⟨3, 0, Value.constant 32 0, leaf, Value.constant 16 0,
        Value.constant 32 0⟩)) (wordsOf e (blockOf (message.toList ++ [counter]))) 20) :
    wordOf e digest[0] = digestWord x w := by
  rw [wordsOf_address, wordsOf_blockOf, tweakWords_block, wordOf_constant, wordOf_constant,
    List.map_append, ← toList_wordsOf, hs, hm, hl, List.map_cons, List.map_nil, hc] at hd
  rw [← getElem_wordsOf, hd]
  rfl

/-- **What is made holds the words of what is made.** -/
theorem made_words (x : Statement) (w : Signature) (hlen : (walk x w).length = steps) (e : Env)
    (seed : Vector (Value 32) 4) (leaf : Value 16) (word : Value 32)
    (values : Vector (Vector (Value 32) 4) chains) (walked : Vector (Item × Item) steps)
    (hs : wordsOf e seed = x.seed) (hl : wordOf e leaf = w.leaf)
    (hw : wordOf e word = digestWord x w)
    (hvalues : ∀ i : Fin chains, wordsOf e values[i] = w.values[i])
    (hspec : ∀ s : Fin steps, ∃ c p q : BitVec 2, q.toNat = p.toNat + 1 ∧
      wordOf e walked[s].1[0] = tagOf c p ∧ wordOf e walked[s].2[0] = tagOf c q ∧
      wordsOf e (Item.value walked[s].2) = stepValue (wordsOf e seed) (wordOf e leaf) c.toNat
        p.toNat (wordsOf e (Item.value walked[s].1)))
    (hQ : ∀ s : Fin steps,
      wordOf e walked[s].1[0] = tagOf (BitVec.ofNat 2 (entry x w hlen s).1)
        (BitVec.ofNat 2 (entry x w hlen s).2.1) ∧
      wordsOf e (Item.value walked[s].1) = (entry x w hlen s).2.2) :
    itemWords e ((Vector.ofFn fun i : Fin chains =>
      item (tagWord (Value.constant 2 i.val) (word.slice (2 * i.val) 2)) values[i]) ++
        walked.map (·.2)) = madeV x w hlen := by
  have hchains : chains = 4 := rfl
  apply Vector.ext; intro u hu
  rw [getElem_itemWords, Vector.getElem_append]
  split
  · rename_i hlt
    rw [Vector.getElem_ofFn, madeV_given x w hlen ⟨u, hlt⟩]
    refine wordsOf_item e _ _ _ _ ?_ (by rw [wordsOf_value]; exact hvalues ⟨u, hlt⟩)
    show wordOf e (tagWord _ _) = _
    rw [wordOf_tagWord, wordOf_constant, wordOf_slice e word (by omega), hw, digits_getElem,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i hge
    obtain ⟨s, rfl⟩ : ∃ s : Nat, u = chains + s := ⟨u - chains, by omega⟩
    have hs' : s < steps := by omega
    rw [Vector.getElem_map]
    simp only [Nat.add_sub_cancel_left]
    rw [madeV_step x w hlen ⟨s, hs'⟩]
    obtain ⟨c, p, q, hq, h1, h2, h3⟩ := hspec ⟨s, hs'⟩
    obtain ⟨ht, hv⟩ := hQ ⟨s, hs'⟩
    obtain ⟨rfl, rfl⟩ := tagOf_inj (h1.symm.trans ht)
    have hlt := entry_lt x w hlen ⟨s, hs'⟩
    have hc : (BitVec.ofNat 2 (entry x w hlen ⟨s, hs'⟩).1).toNat = (entry x w hlen ⟨s, hs'⟩).1 := by
      rw [BitVec.toNat_ofNat]; omega
    have hp : (BitVec.ofNat 2 (entry x w hlen ⟨s, hs'⟩).2.1).toNat =
        (entry x w hlen ⟨s, hs'⟩).2.1 := by
      rw [BitVec.toNat_ofNat]; omega
    rw [hc, hp, hs, hl, hv] at h3
    rw [hp] at hq
    simp only [Fin.getElem_fin] at h2 h3
    refine wordsOf_item e _ _ _ _ ?_ h3
    rw [h2]
    exact congrArg (tagOf _) (BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_ofNat]; omega))

theorem ofFn_getElem_map {α β : Type} (l : List α) (n : Nat) (h : l.length = n) (f : α → β) :
    (List.ofFn fun s : Fin n => f (l[s.val]'(by rw [h]; exact s.isLt))) = l.map f := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

theorem ofFn_entry {α : Type} (x : Statement) (w : Signature) (h : (walk x w).length = steps)
    (f : Nat × Nat × Vector Blake3.Word 4 → α) :
    (List.ofFn fun s : Fin steps => f (entry x w h s)) = (walk x w).map f :=
  ofFn_getElem_map (walk x w) steps h f

/-- What the public words of a statement hold: the seed, the message and the key. -/
theorem public_words (x : Statement) (e : Env)
    (hp : ∀ j : Fin 8, wordOf e (publicValues 8)[j] = encodePublic x j) :
    wordsOf e (halfWords (publicValues 8)[0] (publicValues 8)[1]) = x.seed ∧
      wordsOf e (halfWords (publicValues 8)[2] (publicValues 8)[3]) = x.message ∧
      ∀ j : Fin 4, wordOf e #v[(publicValues 8)[4], (publicValues 8)[5], (publicValues 8)[6],
        (publicValues 8)[7]][j] = joined x.key[2 * j.val] x.key[2 * j.val + 1] := by
  have hword : ∀ (j : Nat) (hj : j < 8), wordOf e (publicValues 8)[j] =
      joined ((words x).getD (2 * j) 0) ((words x).getD (2 * j + 1) 0) :=
    fun j hj => (hp ⟨j, hj⟩).trans (encodePublic_eq x j hj)
  refine ⟨wordsOf_halfWords e _ _ _
      ((hword 0 (by omega)).trans (by rw [← words_seed x 0 (by omega), ← words_seed x 1 (by omega)]))
      ((hword 1 (by omega)).trans (by rw [← words_seed x 2 (by omega), ← words_seed x 3 (by omega)])),
    wordsOf_halfWords e _ _ _
      ((hword 2 (by omega)).trans
        (by rw [← words_message x 0 (by omega), ← words_message x 1 (by omega)]))
      ((hword 3 (by omega)).trans
        (by rw [← words_message x 2 (by omega), ← words_message x 3 (by omega)])), fun j => ?_⟩
  obtain ⟨j, hj⟩ := j
  match j, hj with
  | 0, _ =>
    show wordOf e (publicValues 8)[4] = joined x.key[0] x.key[1]
    exact (hword 4 (by omega)).trans
      (by rw [← words_key x 0 (by omega), ← words_key x 1 (by omega)])
  | 1, _ =>
    show wordOf e (publicValues 8)[5] = joined x.key[2] x.key[3]
    exact (hword 5 (by omega)).trans
      (by rw [← words_key x 2 (by omega), ← words_key x 3 (by omega)])
  | 2, _ =>
    show wordOf e (publicValues 8)[6] = joined x.key[4] x.key[5]
    exact (hword 6 (by omega)).trans
      (by rw [← words_key x 4 (by omega), ← words_key x 5 (by omega)])
  | 3, _ =>
    show wordOf e (publicValues 8)[7] = joined x.key[6] x.key[7]
    exact (hword 7 (by omega)).trans
      (by rw [← words_key x 6 (by omega), ← words_key x 7 (by omega)])

theorem itemW_zero (c p : Nat) (v : Vector Blake3.Word 4) :
    (itemW c p v)[0] = tagOf (BitVec.ofNat 2 c) (BitVec.ofNat 2 p) := rfl

/-- **What is routed holds the words of what is wanted**, with settings that route what is
made to it. -/
theorem routed_wanted (x : Statement) (w : Signature) (hlen : (walk x w).length = steps)
    (bits : List Bool)
    (hroute : Network.apply (Network.triangle (chains + steps)) bits (madeV x w hlen) =
      wantedV x w hlen) (e : Env) (seed message : Vector (Value 32) 4) (leaf : Value 16)
    (counter : Value 32) (digest : Vector (Value 32) 8)
    (values : Vector (Vector (Value 32) 4) chains) (walked : Vector (Item × Item) steps)
    (routed : Vector Item (chains + steps))
    (hs : wordsOf e seed = x.seed) (hm : wordsOf e message = x.message)
    (hl : wordOf e leaf = w.leaf) (hc : wordOf e counter = w.counter)
    (hd : wordsOf e digest = tweakWords (wordsOf e seed)
      (wordsOf e (Address.words ⟨3, 0, Value.constant 32 0, leaf, Value.constant 16 0,
        Value.constant 32 0⟩)) (wordsOf e (blockOf (message.toList ++ [counter]))) 20)
    (hvalues : ∀ i : Fin chains, wordsOf e values[i] = w.values[i])
    (hspec : ∀ s : Fin steps, ∃ c p q : BitVec 2, q.toNat = p.toNat + 1 ∧
      wordOf e walked[s].1[0] = tagOf c p ∧ wordOf e walked[s].2[0] = tagOf c q ∧
      wordsOf e (Item.value walked[s].2) = stepValue (wordsOf e seed) (wordOf e leaf) c.toNat
        p.toNat (wordsOf e (Item.value walked[s].1)))
    (hQ : ∀ s : Fin steps,
      wordOf e walked[s].1[0] = tagOf (BitVec.ofNat 2 (entry x w hlen s).1)
        (BitVec.ofNat 2 (entry x w hlen s).2.1) ∧
      wordsOf e (Item.value walked[s].1) = (entry x w hlen s).2.2)
    (hr : itemWords e routed = Network.apply (Network.triangle (chains + steps)) bits
      (itemWords e ((Vector.ofFn fun i : Fin chains =>
        item (tagWord (Value.constant 2 i.val) (digest[0].slice (2 * i.val) 2)) values[i]) ++
          walked.map (·.2)))) :
    itemWords e routed = wantedV x w hlen := by
  rw [hr, made_words x w hlen e seed leaf digest[0] values walked hs hl
    (wordOf_digest x w e seed message leaf counter digest hs hm hl hc hd) hvalues hspec hQ,
    hroute]

/-- **The key's words**, where what is routed holds the words of what is wanted. -/
theorem key_words (x : Statement) (w : Signature) (hrel : Relation x w)
    (hlen : (walk x w).length = steps) (e : Env) (seed : Vector (Value 32) 4) (leaf : Value 16)
    (routed : Vector Item (chains + steps)) (key : Vector (Value 32) 8)
    (hs : wordsOf e seed = x.seed) (hl : wordOf e leaf = w.leaf)
    (hrouted : itemWords e routed = wantedV x w hlen)
    (hk : wordsOf e key = tweakWords (wordsOf e seed)
      (wordsOf e (Address.words ⟨5, 0, Value.constant 32 0, leaf, Value.constant 16 0,
        Value.constant 32 0⟩))
      (wordsOf e (blockOf ((Vector.ofFn fun i : Fin chains =>
        Item.value routed[steps + i.val]).toList.flatMap (·.toList)))) 64) :
    wordsOf e key = x.key := by
  have hvalues : ∀ i : Fin chains, wordsOf e (Item.value routed[steps + i.val]) =
      chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i] := fun i =>
    wordsOf_value_of_item e _ i.val 3 _ (by
      rw [← getElem_itemWords e routed (steps + i.val) (by have := i.isLt; omega), hrouted,
        wantedV_end])
  have hlist : List.map (wordOf e) (List.flatMap (fun x => x.toList)
      (Vector.ofFn fun i : Fin chains => Item.value routed[steps + i.val]).toList) =
      (List.ofFn fun i : Fin chains =>
        (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i]).toList).flatten := by
    simp only [Vector.toList_ofFn, List.flatMap_def, List.map_flatten, List.map_ofFn]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    show List.map (wordOf e) (Item.value routed[steps + i.val]).toList = _
    rw [← toList_wordsOf, hvalues i]
  rw [wordsOf_address, wordsOf_blockOf, tweakWords_block, wordOf_constant, wordOf_constant,
    hlist, hs, hl] at hk
  exact hk.trans hrel.2

/-! ## An honest prover can run the program -/

/-- The private inputs of a step: its chain, its position and the value it is of. -/
def stepInputs (s : Nat × Nat × Vector Blake3.Word 4) : List Bits :=
  [fun i => (BitVec.ofNat 2 s.1).getLsbD i, fun i => (BitVec.ofNat 2 s.2.1).getLsbD i] ++
    bitsOf s.2.2

/-- The private inputs of a signature on a statement, with the switches' settings `bits`, in
the order the program takes them: the leaf, the counter, the signature's values, each step's
chain, position and value, and each switch's setting. -/
def inputsWith (x : Statement) (w : Signature) (bits : List Bool) : List Bits :=
  [fun i => w.leaf.getLsbD i, fun i => w.counter.getLsbD i] ++
    (List.ofFn fun i : Fin chains => bitsOf w.values[i]).flatten ++
    (walk x w).flatMap stepInputs ++ bits.map settingBits

/-- **An honest prover can run the program.** With the public words those of a statement, a
signature in the relation with it, and settings that route what is made to what is wanted,
witness generation on their private inputs fills the program's vectors so that its log holds. -/
theorem program_honest (x : Statement) (w : Signature) (hrel : Relation x w)
    (hlen : (walk x w).length = steps) (bits : List Bool)
    (hbits : bits.length = (Network.triangle (chains + steps)).length)
    (hroute : Network.apply (Network.triangle (chains + steps)) bits (madeV x w hlen) =
      wantedV x w hlen) :
    Honest (program (publicValues 8)) (Circuit.start 8)
      (fun e => ∀ j : Fin 8, wordOf e (publicValues 8)[j] = encodePublic x j)
      (fun _ _ => True)
      (fun r e => wordOf e r.leaf = w.leaf ∧ wordOf e r.counter = w.counter ∧
        ∀ i : Fin chains, wordsOf e r.values[i] = w.values[i])
      (inputsWith x w bits) := by
  unfold program
  have hseed : Wires.Below (Circuit.start 8)
      (halfWords (publicValues 8)[0] (publicValues 8)[1]) :=
    below_halfWords (publics_below 0 (by omega)) (publics_below 1 (by omega))
  have hmessage : Wires.Below (Circuit.start 8)
      (halfWords (publicValues 8)[2] (publicValues 8)[3]) :=
    below_halfWords (publics_below 2 (by omega)) (publics_below 3 (by omega))
  refine Honest.seq (privateInput_honest 16 w.leaf) (fun leaf c₁ h₁ hleaf =>
    Honest.seq (privateInput_honest 32 w.counter) (fun counter c₂ h₂ hcounter =>
    Honest.seqSpec (tweakHash_honest _ _ _ 20 (by scope)
        (below_address (by scope) (below_constant _ _ _) (below_constant _ _ _))
        (below_blockOf fun v hv => ?_)) (tweakHash_spec _ _ _ 20) (fun digest c₃ h₃ hdigest =>
    Honest.seqSpec (digitSumChip_honest digest[0] (by scope)) (digitSumChip_spec digest[0])
      (fun sum c₄ h₄ hsum =>
    Honest.seq (assertEqual_honest _ _ fun e he => ?_) (fun _ c₅ h₅ _ =>
    Honest.seq (Honest.ofFnM_taking (fun (r : Vector (Value 32) 4) c' => Wires.Below c' r)
        (fun _ _ _ hle h => h.mono hle) (Q := fun i r e => wordsOf e r = w.values[i])
        (fun i => bitsOf w.values[i]) c₅ fun i c' _ =>
          (privateInputs_honest 4 32 w.values[i]).mono (fun _ h => h) (fun _ _ h => h)
            fun r e _ h => Vector.ext fun k hk => by rw [getElem_wordsOf]; exact h k hk)
      (fun values c₆ h₆ hvalues =>
    Honest.seqSpec (Honest.ofFnM_taking
        (fun (r : Item × Item) c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
        (fun _ _ _ hle h => ⟨h.1.mono hle, h.2.mono hle⟩)
        (Q := fun s r e =>
          wordOf e r.1[0] = tagOf (BitVec.ofNat 2 (entry x w hlen s).1)
            (BitVec.ofNat 2 (entry x w hlen s).2.1) ∧
          wordsOf e (Item.value r.1) = (entry x w hlen s).2.2)
        (fun s => stepInputs (entry x w hlen s)) c₆ fun s c' hle =>
          step_honest _ leaf _ _ _ ?_ (by scope) (by scope))
      (Spec.ofFnM fun _ => step_spec _ leaf) (fun walked c₇ h₇ hwalked =>
    Honest.seq (route_honest (Network.triangle (chains + steps)) bits _ hbits ?_)
      (fun routed c₈ h₈ hrouted =>
    Honest.seq (Honest.ofFnM (fun (_ : Vector Unit 5) _ => True) (fun _ _ _ _ _ => trivial)
        (Q := fun _ _ _ => True) c₈ fun s c' _ =>
          (Honest.ofFnM (fun (_ : Unit) _ => True) (fun _ _ _ _ _ => trivial)
            (Q := fun _ _ _ => True) c' fun k c'' _ =>
              assertEqual_honest _ _ fun e he => ?_).mono (fun _ h => h) (fun _ _ _ => trivial)
            fun _ _ _ _ => trivial) (fun _ c₉ h₉ _ =>
    Honest.seq (Honest.ofFnM (fun (_ : Unit) _ => True) (fun _ _ _ _ _ => trivial)
        (Q := fun _ _ _ => True) c₉ fun i c' _ => assertEqual_honest _ _ fun e he => ?_)
      (fun _ c₁₀ h₁₀ _ =>
    Honest.seqSpec (tweakHash_honest _ _ _ 64 (by scope)
        (below_address (by scope) (below_constant _ _ _) (below_constant _ _ _))
        (below_blockOf fun v hv => ?_)) (tweakHash_spec _ _ _ 64) (fun key c₁₁ h₁₁ hkey =>
    Honest.seq (assertPublicWords_honest key _ fun e he j => ?_) (fun _ _ _ _ =>
      Honest.pure trivial fun _ he => by
        obtain ⟨-, -, -, -, -, -, -, -, hvalues, -, -, -, -, -, hc, hl, -⟩ := he
        exact ⟨hl, hc, hvalues⟩)))))))))))) ?_
  · rcases List.mem_append.mp hv with h | h
    · exact (below_of_mem hmessage v h).mono (Counters.le_trans h₁ h₂)
    · obtain rfl := List.mem_singleton.mp h
      exact hcounter.1
  · obtain ⟨hsumspec, -, hd, -, hc, hl, hp⟩ := he
    obtain ⟨hs, hm, -⟩ := public_words x e hp
    rw [hsumspec, wordOf_digest x w e _ _ leaf counter digest hs hm hl hc hd,
      digitTotal_digestWord x w hrel.1, wordOf_constant]
  · have := (entry_lt x w hlen s).2
    rw [BitVec.toNat_ofNat]
    omega
  · intro u hu
    rw [Vector.getElem_append]
    split
    · rw [Vector.getElem_ofFn]
      exact below_item (below_tagWord (below_constant _ _ _) (below_slice (by scope) _ _))
        ((hvalues ⟨u, by assumption⟩).mono h₇)
    · rw [Vector.getElem_map]
      exact (hwalked ⟨u - chains, by omega⟩).2
  · obtain ⟨hr, hspec, hQ, hvals, -, -, -, hd, -, hc, hl, hp⟩ := he
    obtain ⟨hs, hm, -⟩ := public_words x e hp
    have H := routed_wanted x w hlen bits hroute e _ _ leaf counter digest values walked routed
      hs hm hl hc hd hvals hspec hQ hr
    have h1 : wordsOf e routed[s.val] = stepIn (entry x w hlen s) := by
      rw [← getElem_itemWords e routed s.val (by omega), H, wantedV_step]
    have h2 : wordsOf e walked[s].1 = stepIn (entry x w hlen s) :=
      wordsOf_item e _ _ _ _ (hQ s).1 (hQ s).2
    rw [Fin.getElem_fin, Fin.getElem_fin, ← getElem_wordsOf, ← getElem_wordsOf, h1, ← h2]
  · obtain ⟨-, hr, hspec, hQ, hvals, -, -, -, hd, -, hc, hl, hp⟩ := he
    obtain ⟨hs, hm, -⟩ := public_words x e hp
    have H := routed_wanted x w hlen bits hroute e _ _ leaf counter digest values walked routed
      hs hm hl hc hd hvals hspec hQ hr
    rw [← getElem_wordsOf, ← getElem_itemWords e routed (steps + i.val) (by omega), H,
      wantedV_end, itemW_zero, wordOf_tagWord, wordOf_constant, wordOf_constant]
  · obtain ⟨it, hit, hv⟩ := List.mem_flatMap.mp hv
    rw [Vector.toList_ofFn, List.mem_ofFn] at hit
    obtain ⟨i, rfl⟩ := hit
    exact below_of_mem (below_itemValue ((hrouted _ (by omega)).mono
      (Counters.le_trans h₉ h₁₀))) v hv
  · obtain ⟨hk, -, -, -, hr, hspec, hQ, hvals, -, -, -, hd, -, hc, hl, hp⟩ := he
    obtain ⟨hs, hm, hkey⟩ := public_words x e hp
    have H := routed_wanted x w hlen bits hroute e _ _ leaf counter digest values walked routed
      hs hm hl hc hd hvals hspec hQ hr
    have hwords := key_words x w hrel hlen e _ leaf routed key hs hl H hk
    rw [hkey j, ← hwords, getElem_wordsOf, getElem_wordsOf]
  · simp only [inputsWith, ofFn_entry, List.flatMap_def, List.nil_append, List.append_nil,
      List.append_assoc, List.cons_append]

/-! ## The private inputs the generator gives -/

theorem bits_toNat {w n : Nat} (v : Vector (BitVec w) n) :
    v.toList.map ((fun value i => value.testBit i) ∘ fun x => BitVec.toNat x) = bitsOf v := by
  apply List.ext_getElem (by simp [bitsOf])
  intro i h₁ h₂
  simp [bitsOf, BitVec.getLsbD]

theorem flatMap_toList {α β : Type} {n : Nat} (v : Vector α n) (f : α → List β) :
    v.toList.flatMap f = (List.ofFn fun i : Fin n => f v[i]).flatten := by
  rw [List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  simp

theorem append_congr {α : Type} {a a' b b' : List α} (ha : a = a') (hb : b = b') :
    a ++ b = a' ++ b' := by rw [ha, hb]

/-- **The private inputs the generator gives** are those an honest prover runs the program on,
with the generator's settings. -/
theorem privateInputs_eq (x : Statement) (w : Signature) :
    privateInputs x w = inputsWith x w (settings x w) := by
  unfold privateInputs inputNumbers inputsWith
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.map_map]
  refine append_congr (append_congr (append_congr rfl ?_) ?_) ?_
  · simp only [bits_toNat]
    exact flatMap_toList w.values bitsOf
  · rw [List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun a ha => ?_)
    obtain ⟨hc, hp⟩ := walk_mem x w a ha
    have hbits : ∀ k : Nat, k < 4 →
        (fun i => k.testBit i) = fun i => (BitVec.ofNat 2 k).getLsbD i := fun k hk => by
      funext i
      simp [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    rw [bits_toNat, hbits a.1 hc, hbits a.2.1 (by omega)]
    rfl
  · refine List.map_congr_left fun b _ => ?_
    funext i
    cases b
    · simp [settingBits]
    · show Nat.testBit 1 i = (BitVec.ofBool true).getLsbD i
      cases i <;> simp [BitVec.getLsbD, Nat.testBit]

/-! ## Completeness, and what the system accepts -/

/-- **Completeness of the chains.** The witness generated from the private inputs of a
signature in the relation with a statement satisfies the chip system on the statement's public
input. -/
theorem complete (x : Statement) (w : Signature) (hrel : Relation x w) :
    circuit.compiled.Satisfies (encodePublic x)
      (circuit.generate circuit.compiled (encodePublic x) (privateInputs x w)) := by
  have hlen := walk_length x w hrel.1
  obtain ⟨hbits, hroute⟩ := settings_route x w hlen
  rw [privateInputs_eq]
  exact Circuit.complete_of_honest 8 program circuit.valid (encodePublic x)
    (program_honest x w hrel hlen _ hbits hroute)

/-- An environment in which the handles hold a signature decodes to it. -/
theorem extract_of (e : Env) (w : Signature)
    (held : wordOf e handles.leaf = w.leaf ∧ wordOf e handles.counter = w.counter ∧
      ∀ i : Fin chains, wordsOf e handles.values[i] = w.values[i]) : extract e = w := by
  obtain ⟨leaf, counter, values⟩ := w
  obtain ⟨hl, hc, hv⟩ := held
  simp only [extract, hl, hc, Signature.mk.injEq, true_and]
  exact Vector.ext fun i hi => by simpa using hv ⟨i, hi⟩

/-- **The witness generated from a signature in the relation holds it:** it satisfies the chip
system on the statement's public input, and decodes to that signature. -/
theorem holds (x : Statement) (w : Signature) (hrel : Relation x w) :
    ∃ W : R1CS.Witness circuit.compiled.toSystem.wordLog,
      circuit.compiled.toSystem.Satisfies (encodePublic x) W ∧
        extract (circuit.env circuit.compiled W) = w := by
  have hlen := walk_length x w hrel.1
  -- `obtain` here makes Lean evaluate the circuit.
  have route := settings_route x w hlen
  have post := Circuit.post_of_honest 8 program circuit.valid (encodePublic x)
    (program_honest x w hrel hlen _ route.1 route.2)
  rw [← handles_eq, ← privateInputs_eq] at post
  exact ⟨_, complete x w hrel, extract_of _ w post⟩

/-- No two signatures are written as the same bits. -/
theorem signatureBits_distinct (w w' : Signature)
    (h : ∀ i < signatureBitCount, signatureBits w i = signatureBits w' i) : w = w' := by
  obtain ⟨leaf, counter, values⟩ := w
  obtain ⟨leaf', counter', values'⟩ := w'
  unfold signatureBitCount chains at h
  have hleaf : leaf = leaf' := BitVec.eq_of_getLsbD_eq fun j hj => by
    have := h j (by omega)
    simpa only [signatureBits, hj, ↓reduceIte] using this
  have hcounter : counter = counter' := BitVec.eq_of_getLsbD_eq fun j hj => by
    obtain ⟨k, hk⟩ : ∃ k, k = 16 + j := ⟨_, rfl⟩
    have := h k (by omega)
    have past : ¬ k < 16 := by omega
    have below : k < 48 := by omega
    have lane : k - 16 = j := by omega
    simpa only [signatureBits, past, below, lane, ↓reduceIte] using this
  have hvalues : values = values' := Vector.ext fun c hc => Vector.ext fun u hu =>
    BitVec.eq_of_getLsbD_eq fun j hj => by
      have hc' : c < 4 := hc
      obtain ⟨k, hk⟩ : ∃ k, k = 48 + 128 * c + 32 * u + j := ⟨_, rfl⟩
      have := h k (by omega)
      have past : ¬ k < 16 := by omega
      have past' : ¬ k < 48 := by omega
      have chain : (k - 48) / 128 = c := by omega
      have word : (k - 48) % 128 / 32 = u := by omega
      have lane : (k - 48) % 32 = j := by omega
      simp only [signatureBits, past, past', chain, word, lane, hc, ↓reduceIte,
        ↓reduceDIte] at this
      exact this
  rw [hleaf, hcounter, hvalues]

theorem extract_values (env : Env) (c u : Nat) (hc : c < chains) (hu : u < 4) :
    (extract env).values[c][u] = wordOf env handles.values[c][u] := by
  simp [extract]

/-- Each bit of the signature a witness's environment holds is a bit of a handle. -/
theorem signatureBits_extract (i : Nat) (hi : i < signatureBitCount) :
    ∃ (t : Term) (j : Nat), ∀ env, signatureBits (extract env) i = t.eval env j := by
  unfold signatureBitCount chains at hi
  by_cases leaf : i < 16
  · refine ⟨handles.leaf.term, i, fun env => ?_⟩
    simp only [signatureBits, leaf, ↓reduceIte]
    simp [extract, leaf]
  · by_cases counter : i < 48
    · have lane : i - 16 < 32 := by omega
      refine ⟨handles.counter.term, i - 16, fun env => ?_⟩
      simp only [signatureBits, leaf, counter, ↓reduceIte]
      simp [extract, lane]
    · have chain : (i - 48) / 128 < chains := by unfold chains; omega
      have word : (i - 48) % 128 / 32 < 4 := by omega
      have lane : (i - 48) % 32 < 32 := Nat.mod_lt _ (by omega)
      refine ⟨((handles.values[(i - 48) / 128]'chain)[(i - 48) % 128 / 32]'word).term,
        (i - 48) % 32, fun env => ?_⟩
      simp only [signatureBits, leaf, counter, chain, ↓reduceIte, ↓reduceDIte]
      rw [extract_values env _ _ chain word, getLsbD_toWord]
      simp [lane]

/-- No two statements have the same public words. -/
theorem encodePublic_distinct (x y : Statement) (h : encodePublic x = encodePublic y) :
    x = y := by
  have word : ∀ k < 16, (words x).getD k 0 = (words y).getD k 0 := fun k hk => by
    have both := joined_inj (((encodePublic_eq x (k / 2) (by omega)).symm.trans
      (congrFun h ⟨k / 2, by omega⟩)).trans (encodePublic_eq y (k / 2) (by omega)))
    rcases Nat.mod_two_eq_zero_or_one k with even | odd
    · have at' : 2 * (k / 2) = k := by omega
      simpa only [at'] using both.1
    · have at' : 2 * (k / 2) + 1 = k := by omega
      simpa only [at'] using both.2
  obtain ⟨seed, message, key⟩ := x
  obtain ⟨seed', message', key'⟩ := y
  have hseed : seed = seed' := Vector.ext fun k hk => by
    have := word k (by omega)
    rwa [words_seed _ k hk, words_seed _ k hk] at this
  have hmessage : message = message' := Vector.ext fun k hk => by
    have := word (4 + k) (by omega)
    rwa [words_message _ k hk, words_message _ k hk] at this
  have hkey : key = key' := Vector.ext fun k hk => by
    have := word (8 + k) (by omega)
    rwa [words_key _ k hk, words_key _ k hk] at this
  rw [hseed, hmessage, hkey]

/-- **The chains' system holds a signature.** It accepts every statement that has a signature;
and whatever satisfies it holds, at fixed places, a signature in the relation with the public
input's statement. -/
theorem decodes (forProver : Bool) :
    (circuit.exported forProver).Decodes encodePublic signatureBitCount signatureBits
      Relation := by
  refine Circuit.decodes circuit forProver encodePublic signatureBitCount signatureBits Relation
    extract rfl holds encodePublic_distinct signatureBits_distinct signatureBits_extract ?_
  intro pub W hsat
  -- `obtain` here makes Lean evaluate the circuit.
  refine (public_encodes pub).elim fun x hx => ?_
  subst hx
  exact ⟨x, rfl, sound x W hsat⟩

end Examples.Chains
