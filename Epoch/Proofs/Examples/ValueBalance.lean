import Epoch.Proofs.Arithmetization.Reads
import Epoch.Proofs.Arithmetization.Complete
import Epoch.Examples.ValueBalance
import Epoch.Proofs.Gadgets.Balance
import Epoch.Proofs.Arithmetization.Sound
import Epoch.Proofs.Arithmetization.Compiled

/-!
# Soundness and completeness of the value balance

For fewer than `2 ^ 63` actions, and the chip system `C` the circuit compiles to: every witness
that satisfies `C` on a statement's public input holds values that are zero unless enabled and
whose difference is the balance, over the integers (`sound`); and for any number of actions,
the witness generated from such values satisfies `C` (`complete`). With at least one action,
`C` is satisfied only on public inputs that are a statement's (`public_encodes`): every step
checks that the word of flags is zero above its flags. With these, for at least one action, the
system the circuit is exported as holds, at fixed places, values that balance for the statement
it is satisfied on, and of every statement's such values some satisfying vector holds them
(`decodes`).

Soundness is the program's specification (`program_builds`) and the compiler's soundness;
completeness is an honest prover's run of the program (`program_honest`) and the compiler's
completeness. Nothing is evaluated.
-/

namespace Examples.ValueBalance

open Arithmetization Gadgets

/-- The witness of `n` actions' values: what witness generation fills from the statement's
public input and the values, as private inputs. -/
def encodeWitness (n : Nat) (x : Statement) (w : Values n) :
    R1CS.Witness (circuit n).compiled.wordLog :=
  (circuit n).generate (circuit n).compiled (encodePublic x) (balanceInputs w)

/-- **The value balance as a reduction** to the chip system its circuit compiles to: a
statement is encoded as two public words, the values as the witness generated from them as
private inputs, and a witness decodes to the values its vectors hold. -/
def reduction (n : Nat) :
    R1CS.Reduction (circuit n).compiled.toSystem Statement (Values n) where
  encodePublic := encodePublic
  encodeWitness := encodeWitness n
  decodeWitness _ W :=
    some (extract n ((circuit n).env (circuit n).compiled W))

/-! ## The word of flags -/

theorem flag_spends (x : Statement) :
    (flagsWord x).extractLsb' 0 1 = 1 ↔ x.enableSpends = true := by
  obtain ⟨b, s, o⟩ := x
  cases s <;> cases o <;> simp [flagsWord] <;> decide

theorem flag_outputs (x : Statement) :
    (flagsWord x).extractLsb' 1 1 = 1 ↔ x.enableOutputs = true := by
  obtain ⟨b, s, o⟩ := x
  cases s <;> cases o <;> simp [flagsWord] <;> decide

theorem flags_above (x : Statement) : (flagsWord x).extractLsb' 2 62 = 0 := by
  obtain ⟨b, s, o⟩ := x
  cases s <;> cases o <;> simp [flagsWord] <;> decide

/-! ## Soundness -/

/-- **What the program builds.** In every environment its log holds in, at each action the word
of flags is zero above its two flags and a value is zero unless its flag is set, and the sums of
the balance in the first public word end equal. -/
theorem program_builds (n : Nat) (publics : Vector (Value 64) 2) :
    Spec (program n publics) fun values env =>
      (∀ i : Fin n, Guarded (wordOf env publics[1]) (wordOf env values[i].1)
        (wordOf env values[i].2)) ∧
      (balanceEnds (wordOf env publics[0]) (List.ofFn fun i : Fin n =>
          (wordOf env values[i].1, wordOf env values[i].2))).1 =
        (balanceEnds (wordOf env publics[0]) (List.ofFn fun i : Fin n =>
          (wordOf env values[i].1, wordOf env values[i].2))).2 := by
  unfold program
  exact valueBalance_spec n _ _

/-- In an environment where the public words are a statement's and the program's log holds, the
program's handles hold values in the relation with the statement. -/
theorem relation_of_holds (n : Nat) (hn : n < 2 ^ 63) (x : Statement) (env : Env)
    (hp : ∀ j : Fin 2, wordOf env (publicValues 2)[j] = encodePublic x j)
    (hlog : Entry.HoldsAll env ((program n (publicValues 2)).run (Circuit.start 2)).2.2) :
    Relation n x (extract n env) := by
  obtain ⟨hguard, hsum⟩ := program_builds n (publicValues 2) (Circuit.start 2) env hlog
  rw [← handles_eq] at hguard hsum
  have h₀ : wordOf env (publicValues 2)[0] = x.balance := hp 0
  have h₁ : wordOf env (publicValues 2)[1] = flagsWord x := hp 1
  rw [h₁] at hguard
  rw [h₀] at hsum
  have hlist : (List.ofFn fun i : Fin n =>
      (wordOf env (handles n)[i].1, wordOf env (handles n)[i].2)) = (extract n env).toList := by
    simp [extract, Vector.toList_ofFn]
  rw [hlist] at hsum
  refine ⟨fun i => ?_, balance_of_ends _ _ (by simpa using hn) hsum⟩
  have hi : (extract n env)[i] = (wordOf env (handles n)[i].1, wordOf env (handles n)[i].2) := by
    simp [extract]
  rw [hi]
  exact ⟨(hguard i).2.1.elim (fun h => .inr ((flag_spends x).mp h)) .inl,
    (hguard i).2.2.elim (fun h => .inr ((flag_outputs x).mp h)) .inl⟩

/-- **With an action, the system is satisfied only on a statement's public input**: every step
checks that the word of flags is zero above its two flags, so `sound` covers every public input
the system can be satisfied on. -/
theorem public_encodes (n : Nat) (hn : 0 < n) (pub : R1CS.PublicInput 2)
    (W : R1CS.Witness (circuit n).compiled.wordLog)
    (hsat : (circuit n).compiled.Satisfies pub W) : ∃ x, pub = encodePublic x := by
  have hp : wordOf ((circuit n).env (circuit n).compiled W) (publicValues 2)[1] = pub 1 :=
    Circuit.sound_public (circuit n) (circuit n).valid pub W hsat (1 : Fin 2)
  have hlog : Entry.HoldsAll ((circuit n).env (circuit n).compiled W)
      ((program n (publicValues 2)).run (Circuit.start 2)).2.2 :=
    Circuit.sound (circuit n) (circuit n).valid pub W hsat
  have habove := ((program_builds n (publicValues 2) (Circuit.start 2) _ hlog).1 ⟨0, hn⟩).1
  rw [hp] at habove
  refine ⟨⟨pub 0, (pub 1).getLsbD 0, (pub 1).getLsbD 1⟩, funext fun j => ?_⟩
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    show pub 1 = flagsWord _
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [flagsWord, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    obtain rfl | rfl | h2 : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
    · cases (pub 1).getLsbD 0 <;> cases (pub 1).getLsbD 1 <;> rfl
    · cases (pub 1).getLsbD 0 <;> cases (pub 1).getLsbD 1 <;> rfl
    · have hz := congrArg (·.getLsbD (i - 2)) habove
      simp only [BitVec.getLsbD_extractLsb', show i - 2 < 62 by omega, decide_true,
        Bool.true_and, show 2 + (i - 2) = i by omega] at hz
      have hpow : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h2
      have h₀ : ((pub 1).getLsbD 0).toNat ≤ 1 := Bool.toNat_le _
      have h₁ : ((pub 1).getLsbD 1).toNat ≤ 1 := Bool.toNat_le _
      rw [hz, Nat.testBit_lt_two_pow (by omega)]
      simp

/-! ## Completeness -/

/-- **An honest prover can run the program.** With the public words a statement's, and values
in the relation with it, witness generation on the values fills the program's vectors so that
its log holds. -/
theorem program_honest (n : Nat) (x : Statement) (w : Values n) (hrel : Relation n x w) :
    Honest (program n (publicValues 2)) (Circuit.start 2)
      (fun e => ∀ j : Fin 2, wordOf e (publicValues 2)[j] = encodePublic x j)
      (fun _ _ => True)
      (fun r e => ∀ i : Fin n, wordOf e r[i].1 = w[i].1 ∧ wordOf e r[i].2 = w[i].2)
      (balanceInputs w) := by
  unfold program
  refine (valueBalance_honest n _ _ w (publics_below 1 (by decide)) (publics_below 0 (by decide))
    (fun e he i => ?_)
    fun e he => ?_).mono (fun _ h => h) (fun _ _ _ => trivial) fun _ _ _ h => h
  · have h₁ : wordOf e (publicValues 2)[1] = flagsWord x := he 1
    rw [h₁]
    exact ⟨flags_above x, (hrel.1 i).1.elim .inr fun h => .inl ((flag_spends x).mpr h),
      (hrel.1 i).2.elim .inr fun h => .inl ((flag_outputs x).mpr h)⟩
  · have h₀ : wordOf e (publicValues 2)[0] = x.balance := he 0
    rw [h₀]
    exact ends_of_balance _ _ hrel.2

/-! ## The reduction -/

/-- **Soundness of the value balance, for fewer than `2 ^ 63` actions.** Every witness that
satisfies the chip system on a statement's public input decodes to values that are zero unless
their kind is enabled, and whose spent values less their new values are the statement's
balance, over the integers. -/
theorem sound (n : Nat) (hn : n < 2 ^ 63) : (reduction n).Sound (Relation n) :=
  fun x W hsat => ⟨_, rfl, relation_of_holds n hn x _
    (Circuit.sound_public (circuit n) (circuit n).valid (encodePublic x) W hsat)
    (Circuit.sound (circuit n) (circuit n).valid (encodePublic x) W hsat)⟩

/-- **Completeness of the value balance.** The witness generated from values in the relation
with a statement satisfies the chip system on the statement's public input. -/
theorem complete (n : Nat) : (reduction n).Complete (Relation n) :=
  fun x w hrel => Circuit.complete_of_honest 2 (program n) (circuit n).valid (encodePublic x)
    (program_honest n x w hrel)

/-- An environment in which the handles hold the values decodes to them. -/
theorem extract_of (n : Nat) (e : Env) (w : Values n)
    (held : ∀ i : Fin n, wordOf e (handles n)[i].1 = w[i].1 ∧ wordOf e (handles n)[i].2 = w[i].2) :
    extract n e = w :=
  Vector.ext fun i hi => by
    have := held ⟨i, hi⟩
    simp only [Fin.getElem_fin] at this
    simp [extract, this.1, this.2]

/-- **The witness generated from values in the relation holds them:** it satisfies the chip
system on the statement's public input, and decodes to those values. -/
theorem holds (n : Nat) (x : Statement) (w : Values n) (hrel : Relation n x w) :
    ∃ W : R1CS.Witness (circuit n).compiled.toSystem.wordLog,
      (circuit n).compiled.toSystem.Satisfies (encodePublic x) W ∧
        extract n ((circuit n).env (circuit n).compiled W) = w := by
  have post := Circuit.post_of_honest 2 (program n) (circuit n).valid
    (encodePublic x) (program_honest n x w hrel)
  rw [← handles_eq] at post
  exact ⟨_, complete n x w hrel, extract_of n _ w post⟩

/-- No two actions' values are written as the same bits. -/
theorem valuesBits_distinct (n : Nat) (w w' : Values n)
    (h : ∀ i < valuesBitCount n, valuesBits w i = valuesBits w' i) : w = w' := by
  unfold valuesBitCount at h
  -- Bit `j` of action `a` is bit `k` of the values.
  have at' : ∀ (a j k : Nat), a < n → j < 128 → k = 128 * a + j →
      k < 128 * n ∧ k / 128 = a ∧ k % 128 = j := fun a j k ha hj hk => by
    have : 128 * (a + 1) ≤ 128 * n := Nat.mul_le_mul_left _ ha
    omega
  refine Vector.ext fun a ha => Prod.ext ?_ ?_
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, k = 128 * a + j := ⟨_, rfl⟩
    obtain ⟨below, action, within⟩ := at' a j k ha (by omega) hk
    have := h k below
    simp only [valuesBits, action, within, ha, hj, ↓reduceIte, ↓reduceDIte] at this
    exact this
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, k = 128 * a + (64 + j) := ⟨_, rfl⟩
    obtain ⟨below, action, within⟩ := at' a (64 + j) k ha (by omega) hk
    have := h k below
    have high : ¬ 64 + j < 64 := by omega
    have lane : 64 + j - 64 = j := by omega
    simp only [valuesBits, action, within, ha, high, lane, ↓reduceIte, ↓reduceDIte] at this
    exact this

/-- Each bit of the values a witness's environment holds is a bit of a handle. -/
theorem valuesBits_extract (n i : Nat) (hi : i < valuesBitCount n) :
    ∃ (t : Term) (j : Nat), ∀ env, valuesBits (extract n env) i = t.eval env j := by
  unfold valuesBitCount at hi
  have action : i / 128 < n := by omega
  by_cases spent : i % 128 < 64
  · refine ⟨((handles n)[i / 128]'action).1.term, i % 128, fun env => ?_⟩
    simp only [valuesBits, action, spent, ↓reduceIte, ↓reduceDIte]
    simp [extract, spent]
  · have lane : i % 128 - 64 < 64 := by omega
    refine ⟨((handles n)[i / 128]'action).2.term, i % 128 - 64, fun env => ?_⟩
    simp only [valuesBits, action, spent, ↓reduceIte, ↓reduceDIte]
    simp [extract, lane]

/-- No two statements have the same public words. -/
theorem encodePublic_distinct (x y : Statement) (h : encodePublic x = encodePublic y) :
    x = y := by
  obtain ⟨balance, spends, outputs⟩ := x
  obtain ⟨balance', spends', outputs'⟩ := y
  have first : balance = balance' := congrFun h ⟨0, by omega⟩
  have flags : BitVec.ofNat 64 (spends.toNat + 2 * outputs.toNat) =
      BitVec.ofNat 64 (spends'.toNat + 2 * outputs'.toNat) := congrFun h ⟨1, by omega⟩
  subst first
  cases spends <;> cases outputs <;> cases spends' <;> cases outputs' <;>
    first | rfl | exact absurd flags (by decide)

/-- **The value balance's system holds the values.** For at least one action and fewer than
`2 ^ 63`, it accepts every statement whose values balance; and whatever satisfies it holds, at
fixed places, values that are zero unless enabled and have the statement's balance. -/
theorem decodes (n : Nat) (h0 : 0 < n) (hn : n < 2 ^ 63) (forProver : Bool) :
    ((circuit n).exported forProver).Decodes encodePublic (valuesBitCount n) valuesBits
      (Relation n) := by
  refine Circuit.decodes (circuit n) forProver encodePublic (valuesBitCount n) valuesBits
    (Relation n) (extract n) rfl (holds n) encodePublic_distinct (valuesBits_distinct n)
    (valuesBits_extract n) ?_
  intro pub W hsat
  obtain ⟨x, rfl⟩ := public_encodes n h0 pub W hsat
  obtain ⟨w, hw, hrel⟩ := sound n hn x W hsat
  have held : extract n ((circuit n).env (circuit n).compiled W) = w := Option.some.inj hw
  exact ⟨x, rfl, held ▸ hrel⟩

end Examples.ValueBalance
