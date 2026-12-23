import Epoch.Gadgets.Balance
import Epoch.Proofs.Arithmetization.Honest

/-!
# The value balance gadget balances values

`valueBalance_spec`: each value is zero unless its kind is enabled, and the two 128-bit sums end
equal (`balanceEnds`). `balance_of_ends` reads that as the statement's equation over the
integers, for fewer than `2 ^ 63` values, and `ends_of_balance` is its converse, for
completeness.
-/

namespace Gadgets

open Arithmetization

/-! ## Values -/

theorem wordOf_widen (env : Env) (v : Value 64) :
    wordOf env (widen v) = (wordOf env v).setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOf, getLsbD_toWord, widen, eval_place, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]

/-! ## Soundness -/

/-- `assertZeroUnless enabled v`: `enabled` is set, or `v` is zero. -/
theorem assertZeroUnless_spec (enabled : Value 1) (v : Value 64) :
    Spec (assertZeroUnless enabled v) fun _ env => wordOf env enabled = 1 ∨ wordOf env v = 0 := by
  unfold assertZeroUnless
  refine (assertAndZero_spec _ _).mono fun _ env h => ?_
  cases hen : enabled.term.eval env 0 with
  | true =>
    left
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    obtain rfl : i = 0 := by omega
    simp [wordOf, hen]
  | false =>
    right
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (·.getLsbD i) h
    simpa [wordOf, eval_broadcast, eval_xor, eval_constant, hi, hen] using this

/-- What a balance step's inputs mean. -/
abbrev BalanceMeaning := BitVec 64 × BitVec 64 × BitVec 128 × BitVec 128 × BitVec 64

/-- The spent value `old` is zero unless bit 0 of the word `flags` is set, and the new value `new`
is zero unless bit 1 is. -/
def Enabled (flags old new : BitVec 64) : Prop :=
  (flags.extractLsb' 0 1 = 1 ∨ old = 0) ∧ (flags.extractLsb' 1 1 = 1 ∨ new = 0)

/-- The word `flags` is zero above its two flags, the spent value `old` is zero unless bit 0 of
it is set, and the new value `new` is zero unless bit 1 is. -/
def Guarded (flags old new : BitVec 64) : Prop :=
  flags.extractLsb' 2 62 = 0 ∧ Enabled flags old new

/-- A balance step's flags and values are `Guarded`. -/
def BalanceGuards : BalanceMeaning → Prop
  | (old, new, _, _, flags) => Guarded flags old new

/-- What a balance step shows of what its inputs and result mean: each sum has its value added,
and a value is zero unless its kind is enabled. -/
def BalanceStep : BalanceMeaning → BitVec 128 × BitVec 128 → Prop
  | (old, new, sumOld, sumNew, flags), out =>
    out = (sumOld + old.setWidth 128, sumNew + new.setWidth 128) ∧
      BalanceGuards (old, new, sumOld, sumNew, flags)

/-- `assertFlags flags`: the word is zero above its two flags. -/
theorem assertFlags_spec (flags : Value 64) :
    Spec (assertFlags flags) fun _ env => (wordOf env flags).extractLsb' 2 62 = 0 :=
  (assertAndZero_spec _ (flags.slice 2 62)).mono fun _ env h => by
    have hones : BitVec.ofNat 62 (2 ^ 62 - 1) = BitVec.allOnes 62 := by decide
    rwa [wordOf_constant, wordOf_slice env _ (by decide), hones, BitVec.allOnes_and] at h

/-- `addValues`: each sum has its value added, and each value is zero unless its kind is
enabled. -/
theorem addValues_spec (old new : Value 64) (sumOld sumNew : Value 128) (flags : Value 64) :
    Spec (addValues (old, new, sumOld, sumNew, flags)) fun out env =>
      (wordOf env out.1, wordOf env out.2) =
          (wordOf env sumOld + (wordOf env old).setWidth 128,
            wordOf env sumNew + (wordOf env new).setWidth 128) ∧
        Enabled (wordOf env flags) (wordOf env old) (wordOf env new) := by
  refine Spec.seq (assertZeroUnless_spec (flags.slice 0 1) old) fun _ =>
    Spec.seq (assertZeroUnless_spec (flags.slice 1 1) new) fun _ =>
      Spec.seq (wrappingAdd_spec sumOld (widen old) (by decide)) fun sumOld' =>
        Spec.seq (wrappingAdd_spec sumNew (widen new) (by decide)) fun sumNew' =>
          Spec.pure fun env hnew hold hgo hgs => ?_
  rw [wordOf_slice env _ (by decide)] at hgs hgo
  exact ⟨Prod.ext (by rw [hold, wordOf_widen]) (by rw [hnew, wordOf_widen]), hgs, hgo⟩

/-- The balance step's program shows `BalanceStep` of its inputs and result. -/
theorem balanceStepOf_spec (inputs : BalanceInputs) :
    Spec (balanceStepOf inputs) fun out env =>
      BalanceStep (Wires.read env inputs) (Wires.read env out) := by
  obtain ⟨old, new, sumOld, sumNew, flags⟩ := inputs
  exact Spec.seq (assertFlags_spec flags) fun _ =>
    (addValues_spec old new sumOld sumNew flags).mono fun _ _ h hflags => ⟨h.1, hflags, h.2⟩

/-- **A balance step**: `BalanceStep` holds of the values it returns, the sums and flags it
is given, and the sums it returns. -/
theorem balanceStep_spec (flags : Value 64) (sums : Value 128 × Value 128) :
    Spec (balanceStep flags sums) fun r env =>
      BalanceStep (wordOf env r.1.1, wordOf env r.1.2, wordOf env sums.1, wordOf env sums.2,
        wordOf env flags) (wordOf env r.2.1, wordOf env r.2.2) := by
  unfold balanceStep
  exact Spec.seq (callWhere_spec_args (I := BalanceInputs) (O := Value 128 × Value 128)
    (program := balanceStepOf) (R := fun i o => BalanceStep i o) balanceStepOf_spec _ _)
    fun ⟨⟨old, new, sumOld, sumNew, fl⟩, out⟩ => Spec.pure fun env h => h

/-- The sums after one more pair of values. -/
def balanceNext (sums : BitVec 128 × BitVec 128) (v : BitVec 64 × BitVec 64) :
    BitVec 128 × BitVec 128 :=
  (sums.1 + v.1.setWidth 128, sums.2 + v.2.setWidth 128)

/-- The sums a balance starts from: `2 ^ 63` for the spent values, and for the new values the
balance with its top bit flipped, which is the balance plus `2 ^ 63`. -/
def balanceStart (b : BitVec 64) : BitVec 128 × BitVec 128 :=
  (BitVec.ofNat 128 (2 ^ 63), (b ^^^ BitVec.ofNat 64 (2 ^ 63)).setWidth 128)

/-- The sums a balance ends with, after the values `values`. -/
def balanceEnds (b : BitVec 64) (values : List (BitVec 64 × BitVec 64)) :
    BitVec 128 × BitVec 128 :=
  values.foldl balanceNext (balanceStart b)

/-- The steps of a value balance: the sums they return are those they start from with the
values they return added, each of which is zero unless its kind is enabled. -/
theorem balanceSteps_spec (n : Nat) (flags : Value 64) (init : Value 128 × Value 128) :
    Spec (chainM (fun (_ : Fin n) sums => balanceStep flags sums) init)
      fun r env =>
        (wordOf env r.2.1, wordOf env r.2.2) = (List.ofFn fun i : Fin n =>
            (wordOf env r.1[i].1, wordOf env r.1[i].2)).foldl balanceNext
              (wordOf env init.1, wordOf env init.2) ∧
          ∀ i : Fin n, Guarded (wordOf env flags) (wordOf env r.1[i].1) (wordOf env r.1[i].2) :=
  Spec.chainM
    (step := fun (_ : Fin n) sums => balanceStep flags sums)
    (fun (sums : Value 128 × Value 128) env => (wordOf env sums.1, wordOf env sums.2)) balanceNext
    (fun _ (v : Value 64 × Value 64) env => (wordOf env v.1, wordOf env v.2))
    (fun _ v env => Guarded (wordOf env flags) (wordOf env v.1) (wordOf env v.2))
    (fun _ sums => (balanceStep_spec flags sums).mono fun _ _ h =>
      ⟨h.1, h.2⟩) init

/-- What the sums a balance starts from mean. -/
theorem wordOf_start (env : Env) (balance : Value 64) :
    (wordOf env (startSums balance).1, wordOf env (startSums balance).2) =
      balanceStart (wordOf env balance) := by
  rw [startSums, wordOf_constant, wordOf_widen, wordOf_xor, wordOf_constant]
  rfl

/-- **The value balance, in 128 bits.** At every step the word of flags is zero above its two
flags and a value is zero unless its kind is enabled, and the sums end equal. -/
theorem valueBalance_spec (n : Nat) (flags balance : Value 64) :
    Spec (valueBalance n flags balance) fun values env =>
      (∀ i : Fin n, Guarded (wordOf env flags) (wordOf env values[i].1)
        (wordOf env values[i].2)) ∧
      (balanceEnds (wordOf env balance) (List.ofFn fun i : Fin n =>
          (wordOf env values[i].1, wordOf env values[i].2))).1 =
        (balanceEnds (wordOf env balance) (List.ofFn fun i : Fin n =>
          (wordOf env values[i].1, wordOf env values[i].2))).2 := by
  unfold valueBalance
  refine Spec.seq (balanceSteps_spec n flags _) fun ⟨values, sums⟩ =>
    Spec.seq (assertEqual_spec sums.1 sums.2) fun _ =>
      Spec.pure fun env heq hchain => ⟨hchain.2, ?_⟩
  have hsums := hchain.1
  rw [wordOf_start] at hsums
  rw [balanceEnds, ← hsums]
  exact heq

/-! ## An honest prover can run them -/

/-- `assertZeroUnless enabled v`, of values in scope, where `enabled` is set or `v` is zero. -/
theorem assertZeroUnless_honest (enabled : Value 1) (v : Value 64) {c : Counters}
    {pre : Env → Prop} (hen : enabled.term.Below c) (hv : v.term.Below c)
    (h : ∀ e, pre e → wordOf e enabled = 1 ∨ wordOf e v = 0) :
    Honest (assertZeroUnless enabled v) c pre (fun _ _ => True) fun _ _ => True := by
  unfold assertZeroUnless
  refine assertAndZero_honest _ _ (below_broadcast (below_xor hen (below_constant _ _ _)) 64) hv
    fun e he => ?_
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases h e he with h | h
  · have hbit : enabled.term.eval e 0 = true := by
      have := congrArg (·.getLsbD 0) h
      simpa [wordOf] using this
    simp [wordOf, eval_broadcast, eval_xor, eval_constant, hi, hbit]
  · simp [h]

/-- `assertFlags flags`, of a word in scope that is zero above its two flags. -/
theorem assertFlags_honest (flags : Value 64) {c : Counters} {pre : Env → Prop}
    (hfl : flags.term.Below c) (h : ∀ e, pre e → (wordOf e flags).extractLsb' 2 62 = 0) :
    Honest (assertFlags flags) c pre (fun _ _ => True) fun _ _ => True :=
  assertAndZero_honest _ (flags.slice 2 62) (below_constant _ _ _) (below_slice hfl _ _)
    fun e he => by
      rw [wordOf_slice e _ (by decide), h e he]
      exact BitVec.and_zero

/-- `addValues`, of values in scope that are zero unless enabled. -/
theorem addValues_honest (old new : Value 64) (sumOld sumNew : Value 128) (flags : Value 64)
    {c : Counters} {pre : Env → Prop} (ho : old.term.Below c) (hn : new.term.Below c)
    (hso : sumOld.term.Below c) (hsn : sumNew.term.Below c) (hfl : flags.term.Below c)
    (hpre : ∀ e, pre e → Enabled (wordOf e flags) (wordOf e old) (wordOf e new)) :
    Honest (addValues (old, new, sumOld, sumNew, flags)) c pre
      (fun r c' => r.1.term.Below c' ∧ r.2.term.Below c') fun _ _ => True := by
  refine Honest.seq (assertZeroUnless_honest (flags.slice 0 1) old (by scope) (by scope)
      fun e he => ?_) fun _ c₁ h₁ _ =>
    Honest.seq (assertZeroUnless_honest (flags.slice 1 1) new (by scope) (by scope)
      fun e he => ?_) fun _ c₂ h₂ _ =>
      Honest.seq (wrappingAdd_honest sumOld (widen old) (by decide) (by scope)
        (by scope)) fun sumOld' c₃ h₃ hso' =>
        Honest.seq (wrappingAdd_honest sumNew (widen new) (by decide)
          (by scope) (by scope))
          fun sumNew' c₄ h₄ hsn' => Honest.pure ⟨by scope, hsn'⟩ fun _ _ => trivial
  · rw [wordOf_slice e _ (by decide)]
    exact (hpre e he).1
  · rw [wordOf_slice e _ (by decide)]
    exact (hpre e he.2).2

/-- **An honest prover can run the balance step's program**, on inputs in scope whose values
are zero unless enabled. -/
theorem balanceStepOf_honest (inputs : BalanceInputs) {c : Counters} {pre : Env → Prop}
    (hin : Wires.Below c inputs)
    (hpre : ∀ e, pre e → BalanceGuards (Wires.read e inputs)) :
    Honest (balanceStepOf inputs) c pre (fun r c' => Wires.Below c' r) fun _ _ => True := by
  obtain ⟨old, new, sumOld, sumNew, flags⟩ := inputs
  simp only [below_prod, below_value] at hin
  obtain ⟨ho, hn, hso, hsn, hfl⟩ := hin
  have hguard : ∀ e, pre e → Guarded (wordOf e flags) (wordOf e old) (wordOf e new) := hpre
  exact Honest.seq (assertFlags_honest flags hfl fun e he => (hguard e he).1) fun _ c₀ h₀ _ =>
    (addValues_honest old new sumOld sumNew flags (by scope) (by scope) (by scope) (by scope)
      (by scope) fun e he => (hguard e he.2).2).mono (fun _ h => h)
      (fun _ _ h => by simpa only [below_prod, below_value] using h) fun _ _ _ h => h

/-- The sums a value balance starts from are in scope. -/
theorem startSums_below {balance : Value 64} {c : Counters} (hb : balance.term.Below c) :
    Wires.Below c (startSums balance) :=
  (below_prod _).mpr ⟨(below_value _).mpr (below_constant _ _ _),
    (below_value _).mpr (below_place (below_xor hb (below_constant _ _ _)) _ _ _ _)⟩

/-- **A balance step**, holding any spent and new values that are zero unless enabled. -/
theorem balanceStep_honest (flags : Value 64) (sums : Value 128 × Value 128)
    (old new : BitVec 64) {c : Counters} {pre : Env → Prop}
    (hfl : flags.term.Below c) (hsums : Wires.Below c sums)
    (hpre : ∀ e, pre e → Guarded (wordOf e flags) old new) :
    Honest (balanceStep flags sums) c pre
      (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => wordOf e r.1.1 = old ∧ wordOf e r.1.2 = new)
      [fun j => old.getLsbD j, fun j => new.getLsbD j] := by
  unfold balanceStep
  simp only [below_prod, below_value] at hsums
  -- What the prover gives the chip's inputs: the values, and the rest as it is.
  let given : BalanceInputs :=
    (Wires.constant old, Wires.constant new, sums.1, sums.2, flags)
  refine Honest.seq (callWhere_honest_given (I := BalanceInputs) (O := Value 128 × Value 128)
    (program := balanceStepOf) (P := fun m => BalanceGuards m) (R := fun _ _ => True)
    (ps := [fun j => old.getLsbD j, fun j => new.getLsbD j])
    (balanceStepOf_honest _ (below_ofVectors BalanceInputs) fun _ h => h) _ _ given ?_
    (fun hpos => ?_) fun e he => ?_) (fun ⟨⟨old', new', _, _, _⟩, out⟩ c₁ h₁ hscope =>
      Honest.pure ?_ fun e he => ?_)
  · simp only [given, below_prod, below_value]
    exact ⟨(below_value _).mp (below_wiresConstant (α := Value 64) c old),
      (below_value _).mp (below_wiresConstant (α := Value 64) c new),
      hsums.1, hsums.2, hfl⟩
  · -- The values are the chip's own inputs; the sums and the flags are given as they are.
    exact argsGiven_prod (argsGiven_private (α := Value 64) c.frames 0 old)
      (argsGiven_prod (argsGiven_private (α := Value 64) c.frames _ new)
      (argsGiven_prod (argsGiven_given hpos _ ((below_value _).mpr hsums.1))
        (argsGiven_prod (argsGiven_given hpos _ ((below_value _).mpr hsums.2))
          (argsGiven_given hpos _ ((below_value _).mpr hfl)))))
  · have := hpre e he
    simpa [given, Wires.read, BalanceGuards] using this
  · have hin := (below_prod _).mp hscope.1
    exact ⟨(below_prod _).mpr ⟨hin.1, ((below_prod _).mp hin.2).1⟩, hscope.2⟩
  · have hread : (Wires.read e (old', new') : BitVec 64 × BitVec 64) =
        (wordOf e given.1, wordOf e given.2.1) :=
      Prod.ext (congrArg (fun m => m.1) he.1.2) (congrArg (fun m => m.2.1) he.1.2)
    exact ⟨(congrArg Prod.fst hread).trans (wordOf_wiresConstant e old),
      (congrArg Prod.snd hread).trans (wordOf_wiresConstant e new)⟩

/-- **The value balance**, holding any values that are zero unless enabled and whose sums end
equal. -/
theorem valueBalance_honest (n : Nat) (flags balance : Value 64)
    (values : Vector (BitVec 64 × BitVec 64) n) {c : Counters} {pre : Env → Prop}
    (hfl : flags.term.Below c) (hb : balance.term.Below c)
    (hguard : ∀ e, pre e → ∀ i : Fin n, Guarded (wordOf e flags) values[i].1 values[i].2)
    (hsums : ∀ e, pre e → (balanceEnds (wordOf e balance) values.toList).1 =
      (balanceEnds (wordOf e balance) values.toList).2) :
    Honest (valueBalance n flags balance) c pre
      (fun r c' => ∀ i : Fin n, Wires.Below c' r[i])
      (fun r e => ∀ i : Fin n, wordOf e r[i].1 = values[i].1 ∧ wordOf e r[i].2 = values[i].2)
      (balanceInputs values) := by
  unfold valueBalance
  refine Honest.seqSpec (Honest.chainM
      (step := fun (_ : Fin n) sums => balanceStep flags sums)
      (Q := fun i v e => wordOf e v.1 = values[i].1 ∧ wordOf e v.2 = values[i].2)
      (fun (sums : Value 128 × Value 128) c' => Wires.Below c' sums)
      (fun (v : Value 64 × Value 64) c' => Wires.Below c' v) (fun _ _ _ hle h => h.mono hle)
      (fun i => [fun j => values[i].1.getLsbD j, fun j => values[i].2.getLsbD j])
      (startSums balance) c (startSums_below hb)
      fun i sums c₁ hle hs =>
        balanceStep_honest flags sums values[i].1 values[i].2
          (by scope) hs fun e he => hguard e he i)
    (balanceSteps_spec n flags _) (fun ⟨vs, sums⟩ c₁ h₁ hscope =>
      Honest.seq (assertEqual_honest sums.1 sums.2 fun e he => ?_)
        fun _ c₂ h₂ _ => Honest.pure (fun i => (hscope.1 i).mono h₂)
          fun e he i => by
            obtain ⟨-, -, hv, -⟩ := he
            exact hv i)
    (by simp [balanceInputs])
  obtain ⟨hchain, hvalues, hp⟩ := he
  have hlist : (List.ofFn fun i : Fin n => (wordOf e vs[i].1, wordOf e vs[i].2)) =
      values.toList :=
    List.ext_getElem (by simp) fun l h₁ h₂ => by
      have hl : l < n := by simpa using h₂
      have := hvalues ⟨l, hl⟩
      simp only [Fin.getElem_fin] at this
      simp [this.1, this.2]
  have hends := hchain.1
  rw [hlist, wordOf_start] at hends
  have h := hsums e hp
  rw [balanceEnds, ← hends] at h
  exact h

/-! ## The sums, over the integers -/

theorem sum_toNat_le (l : List (BitVec 64)) : (l.map (·.toNat)).sum ≤ l.length * (2 ^ 64 - 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := x.isLt
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- A sum of values as integers is their sum as naturals. -/
theorem sum_toNat_cast (l : List (BitVec 64)) :
    (l.map fun x => (x.toNat : Int)).sum = ((l.map (·.toNat)).sum : Nat) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add]

theorem sum_cast_fst (vs : List (BitVec 64 × BitVec 64)) :
    (vs.map fun v => (v.1.toNat : Int)).sum = (((vs.map (·.1)).map (·.toNat)).sum : Nat) := by
  rw [← sum_toNat_cast, List.map_map]; rfl

theorem sum_cast_snd (vs : List (BitVec 64 × BitVec 64)) :
    (vs.map fun v => (v.2.toNat : Int)).sum = (((vs.map (·.2)).map (·.toNat)).sum : Nat) := by
  rw [← sum_toNat_cast, List.map_map]; rfl

/-- The 128-bit sums are the sums of the values, modulo `2 ^ 128`. -/
theorem toNat_foldl_balanceNext (vs : List (BitVec 64 × BitVec 64)) :
    ∀ sums : BitVec 128 × BitVec 128,
      (vs.foldl balanceNext sums).1.toNat =
          (sums.1.toNat + ((vs.map (·.1)).map (·.toNat)).sum) % 2 ^ 128 ∧
        (vs.foldl balanceNext sums).2.toNat =
          (sums.2.toNat + ((vs.map (·.2)).map (·.toNat)).sum) % 2 ^ 128 := by
  induction vs with
  | nil =>
    intro sums
    have h₁ := sums.1.isLt
    have h₂ := sums.2.isLt
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨(Nat.mod_eq_of_lt h₁).symm, (Nat.mod_eq_of_lt h₂).symm⟩
  | cons v vs ih =>
    intro sums
    have h₁ := v.1.isLt
    have h₂ := v.2.isLt
    obtain ⟨ih₁, ih₂⟩ := ih (balanceNext sums v)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih₁, ih₂]
    simp only [balanceNext, BitVec.toNat_add, BitVec.toNat_setWidth]
    constructor <;> omega

/-- Flipping the top bit of a 64-bit word adds `2 ^ 63` to it, modulo `2 ^ 64`. -/
theorem toNat_flipTop (b : BitVec 64) :
    (b ^^^ BitVec.ofNat 64 (2 ^ 63)).toNat = (b.toNat + 2 ^ 63) % 2 ^ 64 := by
  have hx : b ^^^ BitVec.twoPow 64 63 = BitVec.cons (!b.msb) (b.setWidth 63) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i = 63
    · simp [BitVec.getElem_cons, BitVec.msb_eq_getLsbD_last, h]
    · simp [BitVec.getElem_cons, h, hi]
  have hb := b.isLt
  have hmsb := BitVec.msb_eq_decide b
  rw [show BitVec.ofNat 64 (2 ^ 63) = BitVec.twoPow 64 63 from by decide, hx, BitVec.toNat_cons',
    BitVec.toNat_setWidth]
  cases hm : b.msb <;> simp [hm] at hmsb ⊢ <;> omega

/-- The sums a balance ends with are those it starts from with the values' sums added, modulo
`2 ^ 128`. -/
theorem toNat_balanceEnds (b : BitVec 64) (vs : List (BitVec 64 × BitVec 64)) :
    (balanceEnds b vs).1.toNat = (2 ^ 63 + ((vs.map (·.1)).map (·.toNat)).sum) % 2 ^ 128 ∧
      (balanceEnds b vs).2.toNat =
        ((b.toNat + 2 ^ 63) % 2 ^ 64 + ((vs.map (·.2)).map (·.toNat)).sum) % 2 ^ 128 := by
  have h := toNat_foldl_balanceNext vs (balanceStart b)
  have h₁ : (balanceStart b).1.toNat = 2 ^ 63 :=
    (by decide : (BitVec.ofNat 128 (2 ^ 63)).toNat = 2 ^ 63)
  have h₂ : (balanceStart b).2.toNat = (b.toNat + 2 ^ 63) % 2 ^ 64 := by
    show ((b ^^^ BitVec.ofNat 64 (2 ^ 63)).setWidth 128).toNat = _
    rw [BitVec.toNat_setWidth, toNat_flipTop]
    omega
  rw [h₁, h₂] at h
  exact h

/-- **The balance over the integers, from the sums.** For fewer than `2 ^ 63` pairs of values,
if the sums end equal, the spent values less the new values are the balance, over the
integers. -/
theorem balance_of_ends (vs : List (BitVec 64 × BitVec 64)) (b : BitVec 64)
    (hn : vs.length < 2 ^ 63) (h : (balanceEnds b vs).1 = (balanceEnds b vs).2) :
    ((vs.map (·.1.toNat)).sum : Int) - ((vs.map (·.2.toNat)).sum : Int) = b.toInt := by
  rw [sum_cast_fst, sum_cast_snd]
  obtain ⟨h₁, h₂⟩ := toNat_balanceEnds b vs
  have hold := sum_toNat_le (vs.map (·.1))
  have hnew := sum_toNat_le (vs.map (·.2))
  rw [List.length_map] at hold hnew
  have h := congrArg BitVec.toNat h
  rw [h₁, h₂] at h
  have hb := b.isLt
  have hmsb := BitVec.msb_eq_decide b
  rw [BitVec.toInt_eq_msb_cond]
  cases hm : b.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    simp [hm] at hmsb <;> omega

/-- **The sums, from the balance over the integers**: the converse, for any number of values. -/
theorem ends_of_balance (vs : List (BitVec 64 × BitVec 64)) (b : BitVec 64)
    (h : ((vs.map (·.1.toNat)).sum : Int) - ((vs.map (·.2.toNat)).sum : Int) = b.toInt) :
    (balanceEnds b vs).1 = (balanceEnds b vs).2 := by
  rw [sum_cast_fst, sum_cast_snd] at h
  obtain ⟨h₁, h₂⟩ := toNat_balanceEnds b vs
  apply BitVec.eq_of_toNat_eq
  rw [h₁, h₂]
  have hb := b.isLt
  have hmsb := BitVec.msb_eq_decide b
  rw [BitVec.toInt_eq_msb_cond] at h
  cases hm : b.msb <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h <;>
    simp [hm] at hmsb <;> omega

end Gadgets
