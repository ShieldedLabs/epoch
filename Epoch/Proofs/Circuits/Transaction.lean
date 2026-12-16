import Epoch.Circuits.Transaction
import Epoch.Proofs.Gadgets.Transaction
import Epoch.Proofs.Gadgets.ValueChecks
import Epoch.Proofs.Arithmetization.Lowering

/-!
# Soundness of the transaction circuit

For every number of Actions `N` up to 16, for every chip system `C` the circuit lowers to, and on
every public input, every witness that satisfies `C` on the public input's encoding decodes to a
witness that satisfies the specification's relation, without spend authority (`sound`).

The proof composes the program's specification from those of its gadgets: one Action's
(`action_spec`), the loop of value checks and the assertions on the balance (`balance_spec`);
then it reads the program's handles as the specification's witness, and the public words as its
public input.
-/

namespace Circuits.Transaction

open R1CS (ChipSystem)
open Arithmetization Gadgets.Blake3 Gadgets.Transaction Gadgets.ValueChecks

/-! ## Reading values as the specification's -/

theorem toList_diversifierOfWords (ws : Vector Blake3.Word 3) :
    (diversifierOfWords ws).toList = (ws.toList.flatMap Blake3.bytesOfWord).take 11 := by
  have hlen : (ws.toList.flatMap Blake3.bytesOfWord).length = 12 := by
    rw [Blake3.length_flatMap_bytesOfWord]; simp
  apply List.ext_getElem (by simp [hlen]); intro i h₁ h₂
  simp [diversifierOfWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
    simp at h₁; omega : i < (ws.toList.flatMap Blake3.bytesOfWord).length)]

theorem testBit_position (env : Env) (a : ActionInputs) {l : Nat} (hl : l < 32) :
    (actionWitness env a).position.toNat.testBit l = a.path[l].2.term.eval env 0 := by
  simp [actionWitness, BitVec.testBit_toNat, hl]

theorem siblings_actionWitness (env : Env) (a : ActionInputs) :
    (actionWitness env a).siblings.toList =
      a.path.toList.map fun layer => Blake3.digest (wordsOf env layer.1) := by
  apply List.ext_getElem (by simp); intro l h₁ h₂
  simp [actionWitness]

/-! ## One Action -/

/-- What one Action's handles hold, where `ivk` and `nk` hold the keys: the root above the spent
note's commitment, the nullifier, and the new commitment, as the specification derives them from
the Action's private witness. -/
def ActionFacts (env : Env) (ivk nk : Vector (Value 32) 8) (h : ActionHandles) : Prop :=
  let a := actionWitness env h.inputs
  let commitmentOld := _root_.Transaction.noteCommitment
    (_root_.Transaction.payingKey (Blake3.digest (wordsOf env ivk)) a.diversifier) a.valueOld
    a.rhoOld a.rcmOld
  Blake3.digest (wordsOf env h.root) =
      _root_.Transaction.merkleRoot commitmentOld a.position.toNat a.siblings.toList ∧
    Blake3.digest (wordsOf env h.nullifier) =
      _root_.Transaction.nullifier (Blake3.digest (wordsOf env nk)) commitmentOld ∧
    Blake3.digest (wordsOf env h.newCommitment) =
      _root_.Transaction.noteCommitment a.apkNew a.valueNew
        (Blake3.digest (wordsOf env h.nullifier)) a.rcmNew

/-- **One Action.** Its handles hold what the specification derives. -/
theorem action_spec (ivk nk : Vector (Value 32) 8) :
    Spec (action ivk nk) fun h env => ActionFacts env ivk nk h := by
  unfold action
  refine composite_spec ?_
  refine Spec.seq (Spec.true actionInputs) fun a =>
    Spec.seq (payingKey_spec ivk a.diversifier) fun apkOld =>
    Spec.seq (noteCommitment_spec apkOld a.valueOld a.rhoOld a.rcmOld) fun commitmentOld =>
    Spec.seq (merkleRoot_spec (nodeKeys 32) commitmentOld a.path) fun root =>
    Spec.seq (nullifier_spec nk commitmentOld) fun nf =>
    Spec.seq (noteCommitment_spec a.apkNew a.valueNew nf a.rcmNew) fun commitmentNew =>
    Spec.pure fun env hcmNew hnf hroot hcmOld hapk _ => ?_
  -- The spent note's commitment, as the specification derives it.
  have hcm : Blake3.digest (wordsOf env commitmentOld) =
      _root_.Transaction.noteCommitment
        (_root_.Transaction.payingKey (Blake3.digest (wordsOf env ivk))
          (actionWitness env a).diversifier)
        (actionWitness env a).valueOld (actionWitness env a).rhoOld
        (actionWitness env a).rcmOld := by
    rw [hcmOld, hapk _ (toList_diversifierOfWords _)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hroot (actionWitness env a).position.toNat fun l hl =>
      ⟨by simp [nodeKeys, wordsOf_domainKeyValues], testBit_position env a hl⟩,
      siblings_actionWitness, hcm]
  · rw [hnf, hcm]
  · rw [hcmNew]
    rfl

/-! ## The value checks of each Action -/

/-- The balance's two 64-bit limbs as one number, low limb first. -/
def balanceOf (env : Env) (b : Vector (Value 64) 2) : Int :=
  (wordOf env b[0]).toNat + 2 ^ 64 * (wordOf env b[1]).toNat

/-- The anchor and flag rules of one Action: a spent note of non-zero value has its root equal
to the anchor, and spends and outputs of non-zero value are enabled. -/
def ActionChecks (env : Env) (anchor : Vector (Value 32) 8) (enableSpends enableOutputs : Value 1)
    (h : ActionHandles) : Prop :=
  (wordOf env h.inputs.valueOld ≠ 0 → wordsOf env h.root = wordsOf env anchor) ∧
  (wordOf env h.inputs.valueOld ≠ 0 → enableSpends.term.eval env 0 = true) ∧
  (wordOf env h.inputs.valueNew ≠ 0 → enableOutputs.term.eval env 0 = true)

/-- **The value checks of one Action.** The balance gains the Action's values, and its rules
hold. -/
theorem checkStep_spec {N : Nat} (anchor : Vector (Value 32) 8)
    (enableSpends enableOutputs : Value 1) (actions : Vector ActionHandles N)
    (balance : Vector (Value 64) 2) (i : Fin N) :
    Spec (checkStep anchor enableSpends enableOutputs actions balance i)
      (fun r env => balanceOf env r =
          (balanceOf env balance + (wordOf env actions[i].inputs.valueOld).toNat -
            (wordOf env actions[i].inputs.valueNew).toNat) % 2 ^ 128 ∧
        ActionChecks env anchor enableSpends enableOutputs actions[i]) := by
  unfold checkStep
  refine (checkAction_spec _ _ _ _ _ balance).mono fun r env hcheck => ?_
  obtain ⟨hroot, hspend, houtput, hbalance⟩ := hcheck
  refine ⟨hbalance, fun hne => ?_, hspend, houtput⟩
  have hz := hroot hne
  apply Vector.ext; intro k hk
  have := congrArg (·[k]) hz
  simp only [wordsOf, Vector.getElem_ofFn, Fin.getElem_fin, wordOf_xor,
    Vector.getElem_replicate] at this
  simpa using BitVec.xor_eq_zero_iff.mp this

/-- The high limb of a 64-bit two's complement value sign-extended to 128 bits, for sign `b`. -/
def highLimbWord (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

theorem getLsbD_highLimbWord (b : Bool) {row : Nat} (h : row < 64) :
    (highLimbWord b).getLsbD row = b := by
  cases b
  · simp [highLimbWord]
  · simp only [highLimbWord, ↓reduceIte, BitVec.getLsbD_allOnes, h, decide_true]

theorem eq_of_xor_eq_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-! ## Sums -/

theorem foldl_add_emod {α : Type} (d : α → Int) (M : Int) :
    ∀ (l : List α) (b : Int),
      l.foldl (fun b a => (b + d a) % M) b % M = (b + (l.map d).sum) % M
  | [], b => by simp
  | a :: l, b => by
    rw [List.foldl_cons, foldl_add_emod d M l, Int.emod_add_emod, List.map_cons, List.sum_cons,
      Int.add_assoc]

theorem sum_map_natCast {α : Type} (f : α → Nat) :
    ∀ l : List α, (((l.map f).sum : Nat) : Int) = (l.map fun a => (f a : Int)).sum
  | [] => by simp
  | a :: l => by simp [sum_map_natCast f l]

theorem sum_map_sub {α : Type} (f g : α → Int) :
    ∀ l : List α, (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | a :: l => by simp [sum_map_sub f g l]; omega

theorem sum_map_le {α : Type} (f : α → Nat) (B : Nat) (hf : ∀ a, f a ≤ B) :
    ∀ l : List α, (l.map f).sum ≤ l.length * B
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_map_le f B hf l
    have := hf a
    omega

/-- **The balance is the value balance.** A sum of differences of 64-bit values that is
congruent, modulo `2 ^ 128`, to the 128-bit number with low limb `v` and high limb 64 copies of
`v`'s bit 63 is `v` as a two's complement integer, if it is smaller than `2 ^ 68` in absolute
value: no sum of at most 16 Actions wraps. -/
theorem balance_eq (S : Int) (hlo : -2 ^ 68 < S) (hhi : S < 2 ^ 68) (v : BitVec 64)
    (high : Nat) (hhigh : high = (highLimbWord (v.getLsbD 63)).toNat)
    (hmod : S % 2 ^ 128 = (v.toNat + 2 ^ 64 * high : Int)) : S = v.toInt := by
  replace hhigh : high = if v.getLsbD 63 then 2 ^ 64 - 1 else 0 := by
    rw [hhigh, highLimbWord]; cases v.getLsbD 63 <;> simp
  have hv := v.isLt
  have hbit : v.getLsbD 63 = decide (2 ^ 63 ≤ v.toNat) := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    apply decide_eq_decide.mpr
    omega
  rw [BitVec.toInt_eq_toNat_cond]
  rw [hbit] at hhigh
  by_cases h : 2 ^ 63 ≤ v.toNat
  · simp only [h, decide_true, ↓reduceIte] at hhigh
    subst hhigh
    simp only [show ¬ 2 * v.toNat < 2 ^ 64 by omega, ↓reduceIte]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hhigh
    subst hhigh
    simp only [show 2 * v.toNat < 2 ^ 64 by omega, ↓reduceIte]
    omega

theorem sum_sub_eq {N : Nat} (a b : Fin N → Nat) :
    ((List.finRange N).map fun i => (a i : Int) - b i).sum =
      (((List.finRange N).map a).sum : Int) - ((List.finRange N).map b).sum := by
  rw [sum_map_sub, sum_map_natCast, sum_map_natCast]

/-- A sum of at most 16 values of 64 bits is below `16 · 2 ^ 64`. -/
theorem sum_toNat_le {N : Nat} (f : Fin N → BitVec 64) (hN : N ≤ 16) :
    ((List.finRange N).map fun i => (f i).toNat).sum ≤ 16 * (2 ^ 64 - 1) := by
  have h := sum_map_le (fun i => (f i).toNat) (2 ^ 64 - 1)
    (fun i => by have := (f i).isLt; omega) (List.finRange N)
  rw [List.length_finRange] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ hN)

/-- **The value balance, from the limbs.** If the balance after the Actions, as two 64-bit limbs,
is the sum of their values modulo `2 ^ 128`, and its limbs are `v` sign-extended, the sum is `v`
as a two's complement integer. -/
theorem valueBalance_of_limbs {N : Nat} (hN : N ≤ 16) (vo vn : Fin N → BitVec 64)
    (b₀ b₁ v : BitVec 64)
    (hfold : (b₀.toNat : Int) + 2 ^ 64 * (b₁.toNat : Int) =
      (List.finRange N).foldl
        (fun (b : Int) i => (b + ((vo i).toNat : Int) - ((vn i).toNat : Int)) % 2 ^ 128) 0)
    (hlow : b₀ = v) (hhigh : b₁ = highLimbWord (v.getLsbD 63)) :
    (List.ofFn fun i => ((vo i).toNat : Int)).sum -
      (List.ofFn fun i => ((vn i).toNat : Int)).sum = v.toInt := by
  have hofFn : ∀ f : Fin N → Nat, (List.ofFn fun i => (f i : Int)).sum =
      (((List.finRange N).map f).sum : Int) := fun f => by
    rw [sum_map_natCast]; simp [List.finRange, List.map_ofFn]; rfl
  rw [hofFn (fun i => (vo i).toNat), hofFn (fun i => (vn i).toNat)]
  have hS := sum_sub_eq (fun i => (vo i).toNat) (fun i => (vn i).toNat)
  have hvo := sum_toNat_le vo hN
  have hvn := sum_toNat_le vn hN
  have hstep : (fun b (i : Fin N) => (b + (vo i).toNat - (vn i).toNat) % (2 : Int) ^ 128) =
      fun b i => (b + (((vo i).toNat : Int) - (vn i).toNat)) % 2 ^ 128 := by
    funext b i; rw [Int.add_sub_assoc]
  have hfold' := foldl_add_emod (fun i => ((vo i).toNat : Int) - (vn i).toNat) (2 ^ 128)
    (List.finRange N) 0
  rw [← hstep, ← hfold] at hfold'
  have hb₀ := b₀.isLt
  have hb₁ := b₁.isLt
  rw [← hS]
  refine balance_eq _ (by rw [hS]; omega) (by rw [hS]; omega) v b₁.toNat ?_ ?_
  · rw [hhigh]
  · rw [← hlow]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.zero_add] at hfold'
    exact hfold'.symm

/-- **The value balance.** Each Action's anchor and flag rules hold, and the spent notes' values
less the new notes' are the value balance, as a two's complement integer. -/
theorem balance_spec {N : Nat} (hN : N ≤ 16) (p : PublicHandles)
    (actions : Vector ActionHandles N) :
    Spec (balance p actions) fun _ env =>
      (∀ i : Fin N, ActionChecks env p.anchor p.enableSpends p.enableOutputs actions[i]) ∧
      (List.ofFn fun i : Fin N => ((wordOf env actions[i].inputs.valueOld).toNat : Int)).sum -
          (List.ofFn fun i : Fin N => ((wordOf env actions[i].inputs.valueNew).toNat : Int)).sum =
        (wordOf env p.valueBalance).toInt := by
  have hloop := Spec.foldlM_facts (f := checkStep p.anchor p.enableSpends p.enableOutputs actions)
    (fun b env => balanceOf env b)
    (fun env (b : Int) (i : Fin N) => (b + (wordOf env actions[i].inputs.valueOld).toNat -
      (wordOf env actions[i].inputs.valueNew).toNat) % 2 ^ 128)
    (fun i env => ActionChecks env p.anchor p.enableSpends p.enableOutputs actions[i])
    (fun acc i => checkStep_spec p.anchor p.enableSpends p.enableOutputs actions acc i)
    (List.finRange N) #v[Value.constant 64 0, Value.constant 64 0]
  unfold balance
  refine Spec.seq hloop fun b =>
    Spec.seq (assertValueZero_spec _) fun _ => Spec.seq (assertValueZero_spec _) fun _ =>
    Spec.pure fun env hhigh hlow hchecks => ?_
  refine ⟨fun i => hchecks.2 i (List.mem_finRange i), ?_⟩
  have hzero : balanceOf env #v[Value.constant 64 0, Value.constant 64 0] = 0 := by
    simp [balanceOf, wordOf_constant]
  have hc := hchecks.1
  rw [hzero] at hc
  have hlowWord : wordOf env (b[0]'(by decide)) = wordOf env p.valueBalance := by
    apply BitVec.eq_of_getLsbD_eq; intro row hrow
    have := hlow row hrow
    rw [eval_xor] at this
    simp only [wordOf, getLsbD_toWord, hrow, decide_true, Bool.true_and]
    exact eq_of_xor_eq_false this
  have h63 : p.valueBalance.term.eval env 63 = (wordOf env p.valueBalance).getLsbD 63 := by
    rw [wordOf, getLsbD_toWord]; rfl
  have hhighWord : wordOf env (b[1]'(by decide)) =
      highLimbWord ((wordOf env p.valueBalance).getLsbD 63) := by
    apply BitVec.eq_of_getLsbD_eq; intro row hrow
    have := hhigh row hrow
    rw [eval_xor, eval_broadcast, eval_slice] at this
    simp only [hrow, decide_true, Bool.true_and, Nat.zero_lt_one, Nat.add_zero, h63] at this
    rw [getLsbD_highLimbWord _ hrow]
    generalize (wordOf env p.valueBalance).getLsbD 63 = c at this ⊢
    simp only [wordOf, getLsbD_toWord, hrow, decide_true, Bool.true_and]
    exact eq_of_xor_eq_false this
  exact valueBalance_of_limbs hN (fun i => wordOf env actions[i].inputs.valueOld)
    (fun i => wordOf env actions[i].inputs.valueNew) (wordOf env (b[0]'(by decide)))
    (wordOf env (b[1]'(by decide))) _ hc hlowWord hhighWord

/-! ## The public inputs -/

/-- The public inputs' bits are those of public input `x`'s numbers. -/
def PublicBits {N : Nat} (env : Env) (x : _root_.Transaction.PublicInput N) : Prop :=
  ∀ j < 19, ∀ row < 64, env (.publicValue j) row = (publicNat x j).testBit row

/-- The public handles hold public input `x`'s values. -/
def PublicsHold {N : Nat} (env : Env) (p : PublicHandles) (x : _root_.Transaction.PublicInput N) :
    Prop :=
  wordsOf env p.sighash = digestWords x.sighash ∧ wordsOf env p.anchor = digestWords x.anchor ∧
    wordOf env p.valueBalance = x.valueBalance ∧
    p.enableSpends.term.eval env 0 = x.enableSpends ∧
    p.enableOutputs.term.eval env 0 = x.enableOutputs

theorem publicNat_anchor {N : Nat} (x : _root_.Transaction.PublicInput N) {k : Nat} (hk : k < 8) :
    publicNat x (8 + k) = (digestWords x.anchor)[k].toNat := by
  simp only [publicNat, show ¬ 8 + k < 8 by omega, show 8 + k < 16 by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left]

theorem publicNat_valueBalance {N : Nat} (x : _root_.Transaction.PublicInput N) :
    publicNat x 16 = x.valueBalance.toNat := by simp [publicNat]

theorem publicNat_enableSpends {N : Nat} (x : _root_.Transaction.PublicInput N) :
    publicNat x 17 = x.enableSpends.toNat := by simp [publicNat]

theorem publicNat_enableOutputs {N : Nat} (x : _root_.Transaction.PublicInput N) :
    publicNat x 18 = x.enableOutputs.toNat := by simp [publicNat]

theorem publicNat_nullifier {N : Nat} (x : _root_.Transaction.PublicInput N) {i k : Nat}
    (hi : i < N) (hk : k < 8) :
    publicNat x (19 + 16 * i + k) = (digestWords x.nullifiers[i])[k].toNat := by
  have e₁ : (19 + 16 * i + k - 19) / 16 = i := by omega
  have e₂ : (19 + 16 * i + k - 19) % 16 = k := by omega
  simp only [publicNat, show ¬ 19 + 16 * i + k < 8 by omega,
    show ¬ 19 + 16 * i + k < 16 by omega, show ¬ 19 + 16 * i + k = 16 by omega,
    show ¬ 19 + 16 * i + k = 17 by omega, show ¬ 19 + 16 * i + k = 18 by omega, ↓reduceDIte,
    ↓reduceIte, e₁, e₂, hi, hk]

theorem publicNat_newCommitment {N : Nat} (x : _root_.Transaction.PublicInput N) {i k : Nat}
    (hi : i < N) (hk : k < 8) :
    publicNat x (19 + 16 * i + 8 + k) = (digestWords x.newCommitments[i])[k].toNat := by
  have e₁ : (19 + 16 * i + 8 + k - 19) / 16 = i := by omega
  have e₂ : (19 + 16 * i + 8 + k - 19) % 16 = 8 + k := by omega
  simp only [publicNat, show ¬ 19 + 16 * i + 8 + k < 8 by omega,
    show ¬ 19 + 16 * i + 8 + k < 16 by omega, show ¬ 19 + 16 * i + 8 + k = 16 by omega,
    show ¬ 19 + 16 * i + 8 + k = 17 by omega, show ¬ 19 + 16 * i + 8 + k = 18 by omega,
    ↓reduceDIte, ↓reduceIte, e₁, e₂, hi, show ¬ 8 + k < 8 by omega, Nat.add_sub_cancel_left]

theorem publicNat_sighash {N : Nat} (x : _root_.Transaction.PublicInput N) {k : Nat}
    (hk : k < 8) : publicNat x k = (digestWords x.sighash)[k].toNat := by
  simp [publicNat, hk]

/-- **The public inputs.** Where their bits are a public input's numbers', they hold its
values. -/
theorem publicsHold_of_bits {N : Nat} {env : Env} {x : _root_.Transaction.PublicInput N}
    (hpub : PublicBits env x) : PublicsHold env publicInputs x := by
  -- A public input's word, from the public input's numbers.
  have hword : ∀ (w j : Nat), j < 19 → w ≤ 64 →
      wordOf env (publicValue w j) = BitVec.ofNat w (publicNat x j) := by
    intro w j hj hw
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [wordOf, getLsbD_toWord, BitVec.getLsbD_ofNat, publicValue, Value.eval_whole _ _ _ hi,
      hpub j hj i (by omega)]
  have hbit : ∀ (j : Nat) (b : Bool), j < 19 → publicNat x j = b.toNat →
      (publicValue 1 j).term.eval env 0 = b := by
    intro j b hj hn
    have := congrArg (·.getLsbD 0) (hword 1 j hj (by decide))
    simp only [wordOf, getLsbD_toWord, Nat.zero_lt_one, decide_true, Bool.true_and,
      BitVec.getLsbD_ofNat, hn] at this
    rw [this]; cases b <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Vector.ext; intro k hk
    rw [show (wordsOf env publicInputs.sighash)[k] = wordOf env (publicValue 32 k) by
      simp [wordsOf, publicInputs]]
    rw [hword 32 k (by omega) (by decide), publicNat_sighash x hk]
    simp
  · apply Vector.ext; intro k hk
    rw [show (wordsOf env publicInputs.anchor)[k] = wordOf env (publicValue 32 (8 + k)) by
      simp [wordsOf, publicInputs]]
    rw [hword 32 (8 + k) (by omega) (by decide), publicNat_anchor x hk]
    simp
  · simp only [publicInputs]
    rw [hword 64 16 (by omega) (by decide), publicNat_valueBalance]
    simp
  · exact hbit 17 _ (by omega) (publicNat_enableSpends x)
  · exact hbit 18 _ (by omega) (publicNat_enableOutputs x)

/-! ## The program -/

/-- **The keys.** `ivk` holds the incoming viewing key of the bytes `ak` and `nk` hold. -/
theorem keys_spec :
    Spec keys fun k env => Blake3.digest (wordsOf env k.2.2) =
      _root_.Transaction.incomingViewingKey (Blake3.digest (wordsOf env k.1))
        (Blake3.digest (wordsOf env k.2.1)) := by
  unfold keys
  exact Spec.seq (Spec.true _) fun ak => Spec.seq (Spec.true _) fun nk =>
    Spec.seq (incomingViewingKey_spec ak nk) fun _ => Spec.pure fun _ hivk _ _ => hivk

/-- **What the program builds.** In every environment its log holds in, if the public inputs'
bits are a public input `x`'s numbers, and each Action's nullifier and new commitment are `x`'s,
the handles hold a witness of the relation with `x`, without spend authority. -/
theorem program_spec (N : Nat) (hN : N ≤ 16) :
    Spec (program N) fun h env => ∀ x : _root_.Transaction.PublicInput N, PublicBits env x →
      (∀ i : Fin N, Blake3.digest (wordsOf env h.actions[i].nullifier) = x.nullifiers[i] ∧
        Blake3.digest (wordsOf env h.actions[i].newCommitment) = x.newCommitments[i]) →
      _root_.Transaction.RelationWithoutSpendAuthority N x (witnessOf env h) := by
  unfold program
  refine Spec.seq keys_spec fun k =>
    Spec.seq (Spec.ofFnM fun _ => action_spec k.2.2 k.2.1) fun actions =>
    Spec.seq (balance_spec hN publicInputs actions) fun _ =>
    Spec.pure fun env hbalance hactions hivk x hpub houts => ?_
  obtain ⟨-, hanchorWords, hvbalWord, henSBit, henOBit⟩ := publicsHold_of_bits hpub
  obtain ⟨hchecks, hsum⟩ := hbalance
  refine ⟨fun i => ?_, ?_⟩
  · -- Action `i`.
    obtain ⟨hroot, hnf, hcm⟩ := hactions i
    obtain ⟨hnfBytes, hcmBytes⟩ := houts i
    have hci := hchecks i
    simp only [Fin.getElem_fin] at hci
    obtain ⟨hmerkle, hspend, houtput⟩ := hci
    rw [show (witnessOf env ⟨k.1, k.2.1, actions⟩).ak = Blake3.digest (wordsOf env k.1) from rfl,
      show (witnessOf env ⟨k.1, k.2.1, actions⟩).nk = Blake3.digest (wordsOf env k.2.1) from rfl,
      ← hivk]
    unfold _root_.Transaction.ActionHolds
    simp only [witnessOf, Fin.getElem_fin, Vector.getElem_ofFn]
    simp only [Fin.getElem_fin] at hroot hnf hcm hnfBytes hcmBytes
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_cases hvo : (actionWitness env actions[i].inputs).valueOld = 0
      · exact .inl hvo
      · refine .inr ?_
        rw [← hroot, hmerkle hvo, hanchorWords, digestWords, Blake3.digest_keyWords]
    · rw [← hnf, hnfBytes]
    · rw [← hnfBytes, ← hcm, hcmBytes]
    · by_cases hvo : (actionWitness env actions[i].inputs).valueOld = 0
      · exact .inl hvo
      · exact .inr (henSBit ▸ hspend hvo)
    · by_cases hvn : (actionWitness env actions[i].inputs).valueNew = 0
      · exact .inl hvn
      · exact .inr (henOBit ▸ houtput hvn)
  · -- The value balance.
    unfold _root_.Transaction.ValueBalanceHolds
    simp only [witnessOf, Vector.toList_ofFn, List.map_ofFn]
    rw [← hvbalWord]
    exact hsum

/-! ## The public values -/

/-- Entry `n * i + k` of a list's lists of `n` each is entry `k` of list `i`. -/
theorem getElem?_flatMap_of_length {α β : Type} (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) : ∀ (l : List α) (i k : Nat) (hi : i < l.length), k < n →
      (l.flatMap f)[n * i + k]? = (f l[i])[k]?
  | [], _, _, h, _ => absurd h (by simp)
  | a :: l, 0, k, _, hk => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by rw [hf]; exact hk)]
    rfl
  | a :: l, i + 1, k, hi, hk => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega),
      hf, show n * (i + 1) + k - n = n * i + k by rw [Nat.mul_succ]; omega,
      getElem?_flatMap_of_length f n hf l i k (by simpa using hi) hk]
    rfl

theorem length_flatMap_of_length {α β : Type} (f : α → List β) (n : Nat)
    (hf : ∀ a, (f a).length = n) : ∀ l : List α, (l.flatMap f).length = n * l.length
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_of_length f n hf l]
    simp [Nat.mul_succ]; omega

/-- One Action's public values: its nullifier's words, then its new commitment's. -/
def actionPublics (a : ActionHandles) : List Term :=
  (a.nullifier.toList ++ a.newCommitment.toList).map (·.term)

theorem length_actionPublics (a : ActionHandles) : (actionPublics a).length = 16 := by
  simp [actionPublics]

theorem publics_eq {N : Nat} (h : Handles N) :
    publics h = ((publicInputs.sighash.toList ++ publicInputs.anchor.toList).map (·.term) ++
      [publicInputs.valueBalance.term, publicInputs.enableSpends.term,
        publicInputs.enableOutputs.term]) ++ h.actions.toList.flatMap actionPublics := rfl

theorem length_inputPublics :
    ((publicInputs.sighash.toList ++ publicInputs.anchor.toList).map (·.term) ++
      [publicInputs.valueBalance.term, publicInputs.enableSpends.term,
        publicInputs.enableOutputs.term]).length = 19 := by simp

theorem length_publics {N : Nat} (h : Handles N) : (publics h).length = 19 + 16 * N := by
  rw [publics_eq, List.length_append, length_inputPublics,
    length_flatMap_of_length _ 16 length_actionPublics]
  simp

/-- Public value `19 + 16 i + k` is word `k` of Action `i`'s nullifier, then of its new
commitment. -/
theorem getElem?_publics_action {N : Nat} (h : Handles N) (i : Fin N) {k : Nat} (hk : k < 16) :
    (publics h)[19 + 16 * i.val + k]? = (actionPublics h.actions[i])[k]? := by
  rw [publics_eq, List.getElem?_append_right (by rw [length_inputPublics]; omega),
    length_inputPublics, show 19 + 16 * i.val + k - 19 = 16 * i.val + k by omega,
    getElem?_flatMap_of_length _ 16 length_actionPublics _ _ _ (by simp) hk]
  simp

/-- The width of public value `j`: 32 for the words of `sighash` and `anchor`, 64 for `vbal`,
one for each flag, and 32 for each Action's words. -/
theorem width_publics {N : Nat} (h : Handles N) {j : Nat} (hj : j < 19 + 16 * N) :
    ((publics h)[j]?.map (·.width)) =
      some (if j < 16 then 32 else if j = 16 then 64 else if j < 19 then 1 else 32) := by
  by_cases h19 : j < 19
  · rw [publics_eq, List.getElem?_append_left (by rw [length_inputPublics]; exact h19)]
    by_cases h16 : j < 16
    · rw [List.getElem?_append_left (by simp; omega)]
      simp only [h16, ↓reduceIte, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp [Value.width_eq]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_append, Vector.length_toList]
      have : j = 16 ∨ j = 17 ∨ j = 18 := by omega
      rcases this with rfl | rfl | rfl <;>
        simp [publicInputs, publicValue, Value.whole, Linear.whole]
  · have hi : (j - 19) / 16 < N := by omega
    have hjk : j = 19 + 16 * (⟨(j - 19) / 16, hi⟩ : Fin N).val + (j - 19) % 16 := by
      simp only; omega
    rw [hjk, getElem?_publics_action h _ (Nat.mod_lt _ (by decide))]
    simp only [show ¬ (19 + 16 * ((j - 19) / 16) + (j - 19) % 16 < 16) by omega,
      show ¬ (19 + 16 * ((j - 19) / 16) + (j - 19) % 16 = 16) by omega,
      show ¬ (19 + 16 * ((j - 19) / 16) + (j - 19) % 16 < 19) by omega, ↓reduceIte]
    rw [actionPublics, List.getElem?_map,
      List.getElem?_eq_getElem (by simp; exact Nat.mod_lt _ (by decide))]
    simp only [Option.map_some, Option.some.injEq]
    rw [List.getElem_append]
    split <;> simp [Value.width_eq]

/-! ## Soundness -/

theorem publicWords_eq (N : Nat) {C : ChipSystem} (hC : (circuit N).lower = some C) :
    C.publicWords = 19 + 16 * N :=
  (Circuit.lower_publicWords _ hC).trans (by
    show (assembled (program N) publics).1.publicWidths.size = _
    simp [assembled_publicWidths hC, length_publics])

/-- **Soundness of the transaction circuit, without spend authority.** For every number of
Actions up to 16 and every chip system `C` the circuit lowers to, every witness that satisfies
`C` on the encoding of public input `x` decodes to a witness that, with `x`, satisfies the
transaction statement's relation without spend authority. -/
theorem sound (N : Nat) (hN : N ≤ 16) (C : ChipSystem) (hC : (circuit N).lower = some C) :
    (reduction N C).Sound (_root_.Transaction.RelationWithoutSpendAuthority N) := by
  intro x (W : R1CS.Witness C.wordLog) hsat
  refine ⟨extract N C (encodePublic C x) W, rfl, ?_⟩
  obtain ⟨hlog, hpubs⟩ := assemble_sound (program N) publics hC (encodePublic C x) W hsat
  have hpw := publicWords_eq N hC
  -- The environment the witness gives.
  let env := assembledVal (program N) publics
    ⟨vectorBits (circuit N) C W, publicBits C (encodePublic C x)⟩
  rw [← handles_eq] at hpubs
  -- Public value `j`'s bits are public word `j`'s, those of `x`'s number `j`.
  have hbits : ∀ j < 19 + 16 * N, ∀ row < 64,
      publicBits C (encodePublic C x) j row = (publicNat x j).testBit row := by
    intro j hj row hrow
    simp only [publicBits, hpw, hj, ↓reduceDIte, encodePublic, BitVec.getLsbD_ofNat, hrow,
      decide_true, Bool.true_and]
  have hspec := program_spec N hN {} env hlog x (fun j hj row hrow => hbits j (by omega) row hrow)
  rw [← handles_eq] at hspec
  refine hspec fun i => ?_
  -- Each Action's public words are `x`'s.
  have hword : ∀ k (hk : k < 16) (t : Term), (actionPublics (handles N).actions[i])[k]? = some t →
      toWord 32 (t.eval env) = BitVec.ofNat 32 (publicNat x (19 + 16 * i.val + k)) := by
    intro k hk t ht
    have hj : 19 + 16 * i.val + k < (publics (handles N)).length := by
      rw [length_publics]; omega
    have hget : (publics (handles N))[19 + 16 * i.val + k] = t := by
      have := getElem?_publics_action (handles N) i hk
      rw [ht, List.getElem?_eq_getElem hj, Option.some.injEq] at this
      exact this
    have hw : t.width = 32 := by
      have := width_publics (handles N) (j := 19 + 16 * i.val + k) (by omega)
      rw [List.getElem?_eq_getElem hj, hget] at this
      simpa [show ¬ (19 + 16 * i.val + k < 16) by omega,
        show ¬ (19 + 16 * i.val + k = 16) by omega,
        show ¬ (19 + 16 * i.val + k < 19) by omega] using this
    have := hpubs _ hj
    rw [hget, hw] at this
    refine this.symm.trans ?_
    apply BitVec.eq_of_getLsbD_eq; intro row hrow
    rw [getLsbD_toWord, BitVec.getLsbD_ofNat, hbits _ (by omega) row (by omega)]
  have hdigest : ∀ (v : Vector (Value 32) 8) (d : _root_.Transaction.Digest) (off : Nat),
      off + 8 ≤ 16 →
      (∀ k : Fin 8, (actionPublics (handles N).actions[i])[off + k]? = some v[k].term) →
      (∀ k : Fin 8, publicNat x (19 + 16 * i.val + (off + k)) = (digestWords d)[k].toNat) →
      Blake3.digest (wordsOf env v) = d := by
    intro v d off hoff hv hn
    have hw : wordsOf env v = digestWords d := by
      apply Vector.ext; intro k hk
      simp only [wordsOf, wordOf, Vector.getElem_ofFn]
      rw [hword (off + k) (by omega) _ (hv ⟨k, hk⟩), hn ⟨k, hk⟩]
      simp
    rw [hw, digestWords, Blake3.digest_keyWords]
  refine ⟨hdigest _ _ 0 (by decide) (fun k => ?_) (fun k => ?_),
    hdigest _ _ 8 (by decide) (fun k => ?_) (fun k => ?_)⟩
  · rw [actionPublics, List.getElem?_map, List.getElem?_append_left (by simp)]
    simp
  · simpa using publicNat_nullifier x i.isLt k.isLt
  · rw [actionPublics, List.getElem?_map, List.getElem?_append_right (by simp)]
    simp
  · simpa [Nat.add_assoc] using publicNat_newCommitment x i.isLt k.isLt

/-! ## The public input's one encoding -/

theorem toNat_lt_of_high_zero (x : BitVec 64) {w : Nat}
    (h : ∀ i, w ≤ i → x.getLsbD i = false) : x.toNat < 2 ^ w :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [BitVec.testBit_toNat]; exact h i hi

theorem digestWords_publicDigestAt (C : ChipSystem) (pub : R1CS.PublicInput C.publicWords)
    (first : Nat) {k : Nat} (hk : k < 8) :
    (digestWords (publicDigestAt C pub first))[k] = publicWord 32 C pub (first + k) := by
  rw [digestWords, publicDigestAt, Blake3.keyWords_digest]
  simp

theorem toNat_publicWord (C : ChipSystem) (pub : R1CS.PublicInput C.publicWords) {w j : Nat}
    (hj : j < C.publicWords) (hlt : (pub ⟨j, hj⟩).toNat < 2 ^ w) :
    (publicWord w C pub j).toNat = (pub ⟨j, hj⟩).toNat := by
  simp only [publicWord, hj, ↓reduceDIte, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

/-- **A public input has one encoding.** Every public input on which a chip system the circuit
lowers to is satisfiable is the encoding of the public input it states. -/
theorem encodePublic_publicOf (N : Nat) (C : ChipSystem)
    (hC : (circuit N).lower = some C) (pub : R1CS.PublicInput C.publicWords)
    (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W) :
    encodePublic C (publicOf N C pub) = pub := by
  have hpw := publicWords_eq N hC
  funext j
  have hj : j.val < 19 + 16 * N := hpw ▸ j.isLt
  -- Each public word is below `2` to the power of its width.
  have hlt : (pub j).toNat < 2 ^ (if j.val < 16 then 32 else if j.val = 16 then 64
      else if j.val < 19 then 1 else 32) := by
    refine toNat_lt_of_high_zero _ fun i hi => Circuit.publicInput_canonical _ hC pub W hsat j i ?_
    show (assembled (program N) publics).1.publicWidths[j.val]! ≤ i
    have hw := width_publics (program N {}).1 hj
    rw [assembled_publicWidths hC, getElem!_pos _ _ (by simp [length_publics]; exact hj)]
    simp only [List.getElem_toArray, List.getElem_map]
    rw [List.getElem?_eq_getElem (by rw [length_publics]; exact hj)] at hw
    simp only [Option.map_some, Option.some.injEq] at hw
    rw [hw]; exact hi
  apply BitVec.eq_of_toNat_eq
  rw [encodePublic, BitVec.toNat_ofNat]
  suffices h : publicNat (publicOf N C pub) j.val = (pub j).toNat by
    rw [h, Nat.mod_eq_of_lt (pub j).isLt]
  have hword : ∀ (w first k : Nat), first + k = j.val → (pub j).toNat < 2 ^ w →
      (publicWord w C pub (first + k)).toNat = (pub j).toNat := by
    intro w first k hfk hb
    have : (⟨first + k, by omega⟩ : Fin C.publicWords) = j := Fin.ext hfk
    rw [toNat_publicWord C pub (by omega) (by rw [this]; exact hb), this]
  unfold publicNat
  by_cases h₁ : j.val < 8
  · simp only [h₁, ↓reduceDIte, show j.val < 16 by omega, ↓reduceIte] at hlt ⊢
    simp only [publicOf, digestWords_publicDigestAt C pub 0 h₁]
    exact hword 32 0 j.val (by omega) hlt
  by_cases h₂ : j.val < 16
  · simp only [h₁, h₂, ↓reduceDIte, ↓reduceIte] at hlt ⊢
    simp only [publicOf, digestWords_publicDigestAt C pub 8 (show j.val - 8 < 8 by omega)]
    exact hword 32 8 (j.val - 8) (by omega) hlt
  by_cases h₃ : j.val = 16
  · simp only [h₃, ↓reduceIte] at hlt ⊢
    simp only [publicOf]
    exact hword 64 16 0 (by omega) hlt
  by_cases h₄ : j.val < 19
  · simp only [h₁, h₂, h₃, h₄, ↓reduceDIte, ↓reduceIte] at hlt ⊢
    have hb : (pub j).toNat < 2 := hlt
    have hbit : ∀ first, first = j.val →
        ((publicWord 1 C pub first).getLsbD 0).toNat = (pub j).toNat := by
      intro first hf
      have := hword 1 first 0 (by omega) hb
      rw [Nat.add_zero] at this
      rw [← this, ← BitVec.testBit_toNat]
      have hlt1 := (publicWord 1 C pub first).isLt
      generalize (publicWord 1 C pub first).toNat = n at hlt1 ⊢
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl
    by_cases h₅ : j.val = 17
    · simp only [h₅, ↓reduceIte, publicOf]; exact hbit 17 h₅.symm
    · simp only [show j.val = 18 by omega, ↓reduceIte, publicOf]; exact hbit 18 (by omega)
  · simp only [h₁, h₂, h₃, h₄, ↓reduceDIte, ↓reduceIte, show ¬ j.val = 17 by omega,
      show ¬ j.val = 18 by omega] at hlt ⊢
    have hi : (j.val - 19) / 16 < N := by omega
    simp only [hi, ↓reduceDIte]
    by_cases h₅ : (j.val - 19) % 16 < 8
    · simp only [h₅, ↓reduceDIte, publicOf, Vector.getElem_ofFn,
        digestWords_publicDigestAt C pub _ h₅]
      exact hword 32 (19 + 16 * ((j.val - 19) / 16)) ((j.val - 19) % 16) (by omega) hlt
    · simp only [h₅, ↓reduceDIte, publicOf, Vector.getElem_ofFn,
        digestWords_publicDigestAt C pub _ (show (j.val - 19) % 16 - 8 < 8 by omega)]
      exact hword 32 (27 + 16 * ((j.val - 19) / 16)) ((j.val - 19) % 16 - 8) (by omega) hlt

end Circuits.Transaction
