import Epoch.Gadgets.Balance
import Epoch.Proofs.Arithmetization.ChipTemplate

/-!
# The value balance, proved

`assertBalance_spec`: where the check's constraints hold, the two values spent are the two made
plus the net value, over the integers.
-/

namespace Gadgets.Balance

open Arithmetization Arithmetization.Builder

/-- A materialized value's word is the value's. -/
theorem word_of_materialized {w : Nat} {F : ChipState} {env : Env} {x : Vec w} {value : Value w}
    (h : ∀ i < w, F.frame.val (F.vectors env) x.expr i = value.term.eval env i) :
    F.frame.word (F.vectors env) x = wordOf env value := toWord_congr h

/-- Two carries count as a carry and a sign do, if their XORs and their ANDs agree. -/
theorem carries_eq {a b c d : Bool} (hxor : (a ^^ b) = (c ^^ d)) (hand : (a && b) = (c && d)) :
    a.toNat + b.toNat = c.toNat + d.toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem balanceBody_spec (arguments : Value 64 × Value 64 × Value 64 × Value 64 × Value 64) :
    BodySpec (balanceBody arguments) (fun _ _ env =>
      ((wordOf env arguments.1).toNat : Int) + (wordOf env arguments.2.1).toNat =
        (wordOf env arguments.2.2.1).toNat + (wordOf env arguments.2.2.2.1).toNat +
          (wordOf env arguments.2.2.2.2).toInt) := by
  unfold balanceBody
  refine Logic.Spec.intro fun s wf _ => ?_
  refine BodySpec.step (materialize_spec arguments.1) wf fun spent0 s wf => ?_
  refine BodySpec.step (materialize_spec arguments.2.1) wf fun spent1 s wf => ?_
  refine BodySpec.step (materialize_spec arguments.2.2.1) wf fun made0 s wf => ?_
  refine BodySpec.step (materialize_spec arguments.2.2.2.1) wf fun made1 s wf => ?_
  refine BodySpec.step (materialize_spec arguments.2.2.2.2) wf fun net s wf => ?_
  refine BodySpec.step (.rows (constant_spec 1 0)) wf fun zero s wf => ?_
  refine BodySpec.step (.rows (constant_spec 1 1)) wf fun one s wf => ?_
  refine BodySpec.step (.rows (addWithCarryOut_spec spent0 spent1 zero (by decide))) wf
    fun spent s wf => ?_
  refine BodySpec.step (.rows (addWithCarryOut_spec made0 made1 zero (by decide))) wf
    fun made s wf => ?_
  refine BodySpec.step (.rows (addWithCarryOut_spec made.1 net zero (by decide))) wf
    fun total s wf => ?_
  refine BodySpec.step (.rows (slice_spec net 63 1)) wf fun negative s wf => ?_
  refine BodySpec.step (.rows (assertEqualWhere_spec one spent.1 total.1)) wf fun _ s wf => ?_
  refine BodySpec.step (.rows (xor_spec spent.2 negative)) wf fun left s wf => ?_
  refine BodySpec.step (.rows (xor_spec made.2 total.2)) wf fun right s wf => ?_
  refine BodySpec.step (.rows (assertEqualWhere_spec one left right)) wf fun _ s wf => ?_
  refine BodySpec.step (.rows (and_spec spent.2 negative)) wf fun both s wf => ?_
  refine BodySpec.step (.rows (and_spec made.2 total.2)) wf fun carries s wf => ?_
  refine BodySpec.last (.rows (assertEqualWhere_spec one both carries)) wf
    fun _ F env h0 h1 h2 h3 hn hzero hone hspent hmade htotal hnegative hlow hleft hright hxor
      hboth hcarries hand => ?_
  dsimp only at h0 h1 h2 h3 hn hzero hone hspent hmade htotal hnegative hlow hleft hright hxor
  dsimp only at hboth hcarries hand
  have hone0 : F.frame.val (F.vectors env) one.expr 0 = true := by rw [hone]; decide
  have hzero0 : F.frame.val (F.vectors env) zero.expr 0 = false := by rw [hzero]; decide
  rw [hzero0] at hspent hmade htotal
  rw [word_of_materialized h0, word_of_materialized h1] at hspent
  rw [word_of_materialized h2, word_of_materialized h3] at hmade
  rw [word_of_materialized hn] at htotal
  have hsame : F.frame.word (F.vectors env) spent.1 = F.frame.word (F.vectors env) total.1 :=
    toWord_congr (hlow hone0)
  have hxor0 := hxor hone0 0 (by decide)
  rw [congrFun hleft 0, congrFun hright 0] at hxor0
  have hand0 := hand hone0 0 (by decide)
  rw [hboth 0 (by decide), hcarries 0 (by decide)] at hand0
  have hcount := carries_eq hxor0 hand0
  have hsign : F.frame.val (F.vectors env) negative.expr 0 =
      (wordOf env arguments.2.2.2.2).msb := by
    rw [congrFun hnegative 0, BitVec.msb_eq_getLsbD_last, hn 63 (by decide)]
    simp [wordOf]
  rw [hsign] at hcount
  rw [hsame] at hspent
  simp only [Bool.toNat_false, Nat.add_zero] at hspent hmade htotal
  have hc₁ := Bool.toNat_le (F.frame.val (F.vectors env) spent.2.expr 0)
  have hc₂ := Bool.toNat_le (F.frame.val (F.vectors env) made.2.expr 0)
  have hc₃ := Bool.toNat_le (F.frame.val (F.vectors env) total.2.expr 0)
  have hnat : (wordOf env arguments.1).toNat + (wordOf env arguments.2.1).toNat +
      2 ^ 64 * ((wordOf env arguments.2.2.2.2).msb).toNat =
      (wordOf env arguments.2.2.1).toNat + (wordOf env arguments.2.2.2.1).toNat +
        (wordOf env arguments.2.2.2.2).toNat := by omega
  have hpower : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [BitVec.toInt_eq_msb_cond, hpower]
  cases hmsb : (wordOf env arguments.2.2.2.2).msb <;> rw [hmsb] at hnat <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hnat ⊢ <;>
    omega

/-- **The value balance.** -/
theorem assertBalance_spec (spent0 spent1 made0 made1 net : Value 64) :
    Spec (assertBalance spent0 spent1 made0 made1 net) (fun _ env =>
      ((wordOf env spent0).toNat : Int) + (wordOf env spent1).toNat =
        (wordOf env made0).toNat + (wordOf env made1).toNat + (wordOf env net).toInt) := by
  have hbody : ∀ a : Value 64 × Value 64 × Value 64 × Value 64 × Value 64,
      BodySpec (balanceBody a) fun r _ env =>
        (fun (a : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (_ : Unit) =>
          (a.1.toNat : Int) + a.2.1.toNat = a.2.2.1.toNat + a.2.2.2.1.toNat + a.2.2.2.2.toInt)
          (Meaning.meaning env a) (Meaning.meaning env r) :=
    balanceBody_spec
  unfold assertBalance
  rw [balanceTemplate_eq]
  exact ChipTemplate.call_spec (name := "value balance") (body := balanceBody)
    (G := fun (a : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (_ : Unit) =>
      (a.1.toNat : Int) + a.2.1.toNat = a.2.2.1.toNat + a.2.2.2.1.toNat + a.2.2.2.2.toInt)
    hbody (spent0, spent1, made0, made1, net)

end Gadgets.Balance
