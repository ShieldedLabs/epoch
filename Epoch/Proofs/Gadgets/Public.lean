import Epoch.Gadgets.Public
import Epoch.Proofs.Arithmetization.Honest

/-!
# Public values are the public words
-/

namespace Gadgets

open Arithmetization

/-- Bit `i` of a join of two words is the low word's below bit 32 and the high word's above. -/
theorem getLsbD_joined (low high : BitVec 32) (i : Nat) :
    (joined low high).getLsbD i = if i < 32 then low.getLsbD i else high.getLsbD (i - 32) := by
  rw [joined, BitVec.getLsbD_append]

/-- A join determines its halves. -/
theorem joined_inj {a b c d : BitVec 32} (h : joined a b = joined c d) : a = c ∧ b = d := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have := congrArg (·.getLsbD i) h
    simpa [getLsbD_joined, hi] using this
  · have := congrArg (·.getLsbD (32 + i)) h
    simpa [getLsbD_joined, show ¬ 32 + i < 32 by omega] using this

/-- A word is the join of its halves. -/
theorem joined_halves (x : BitVec 64) : joined (x.extractLsb' 0 32) (x.extractLsb' 32 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_joined]
  by_cases h : i < 32
  · simp [h]
  · simp [h, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

/-- A join of two values is the join of their words. -/
theorem wordOf_joinWords (env : Env) (low high : Value 32) :
    wordOf env (joinWords low high) = joined (wordOf env low) (wordOf env high) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_joined]
  simp only [wordOf, getLsbD_toWord, joinWords, eval_xor, eval_place, hi, decide_true,
    Bool.true_and]
  by_cases h : i < 32
  · simp [h, show ¬ 32 ≤ i by omega]
  · simp [h, show 32 ≤ i by omega, show i - 32 < 32 by omega]

/-- **Public words.** Public word `j` is words `2 * j` and `2 * j + 1`, joined. -/
theorem assertPublicWords_spec (words : Vector (Value 32) 8) (publics : Vector (Value 64) 4) :
    Spec (assertPublicWords words publics) fun _ env => ∀ j : Fin 4,
      wordOf env publics[j] =
        joined (wordOf env words[2 * j.val]) (wordOf env words[2 * j.val + 1]) := by
  unfold assertPublicWords
  refine Spec.seq (Spec.ofFnM fun j : Fin 4 => assertZero_spec _) fun _ =>
    Spec.pure fun env hzero j => ?_
  have hw : wordOf env ((joinWords words[2 * j.val] words[2 * j.val + 1]).xor
      publics[j]) = 0 :=
    BitVec.eq_of_getLsbD_eq fun i hi => by
      rw [getLsbD_toWord, hzero j i hi]
      simp
  rw [wordOf_xor, wordOf_joinWords] at hw
  exact (BitVec.xor_eq_zero_iff.mp hw).symm

/-- **Public words**, where the public words are the words, joined. -/
theorem assertPublicWords_honest (words : Vector (Value 32) 8)
    (publics : Vector (Value 64) 4) {c : Counters}
    {pre : Env → Prop}
    (h : ∀ e, pre e → ∀ j : Fin 4, wordOf e publics[j] =
      joined (wordOf e words[2 * j.val]) (wordOf e words[2 * j.val + 1])) :
    Honest (assertPublicWords words publics) c pre (fun _ _ => True) fun _ _ => True := by
  unfold assertPublicWords
  refine Honest.seq (Honest.ofFnM (fun (_ : Unit) _ => True) (fun _ _ _ _ _ => trivial) c
    fun j c₁ _ => assertZero_honest _ fun e he i hi => ?_) fun _ _ _ _ =>
      Honest.pure trivial fun _ _ => trivial
  have hi64 : i < 64 := by
    rw [← ((joinWords words[2 * j.val] words[2 * j.val + 1]).xor
      publics[j]).width_eq]
    exact hi
  have hw : wordOf e ((joinWords words[2 * j.val] words[2 * j.val + 1]).xor
      publics[j]) = 0 := by
    rw [wordOf_xor, wordOf_joinWords, h e he j, BitVec.xor_self]
    rfl
  have := congrArg (·.getLsbD i) hw
  simpa [wordOf, hi64] using this

end Gadgets
