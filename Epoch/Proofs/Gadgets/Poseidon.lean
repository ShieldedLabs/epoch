import Epoch.Gadgets.Poseidon
import Epoch.Proofs.Gadgets.FullRound
import Epoch.Proofs.Gadgets.Square
import Epoch.Proofs.Gadgets.ChordAddition

/-!
# Poseidon's rounds in a circuit program, over numbers

What a call of each round chip, with the products around it, says of the numbers its values
hold. The permutation's statement against the specification is in the `curve` package.
-/

namespace Gadgets.Poseidon

open Arithmetization Gadgets.FieldProduct Gadgets.Chord _root_.Poseidon _root_.Poseidon.Plan

/-- The partial rounds' matrix's numbers are below the prime. -/
theorem mixRows_below : mixRows.Below prime :=
  ⟨(mix 1 1).isLt, (mix 1 2).isLt, (mix 0 0).isLt, (mix 0 1 - mix 0 0 * mix 1 1).isLt,
    (mix 0 2 - mix 0 0 * mix 1 2).isLt, (mix 2 0).isLt, (mix 2 1 - mix 2 0 * mix 1 1).isLt,
    (mix 2 2 - mix 2 0 * mix 1 2).isLt⟩

/-- A matrix of field elements has numbers below the prime. -/
theorem matrixOf_below (m : Nat → Nat → Pallas.Base) : (matrixOf m).Below prime :=
  ⟨(m 0 0).isLt, (m 0 1).isLt, (m 0 2).isLt, (m 1 0).isLt, (m 1 1).isLt, (m 1 2).isLt,
    (m 2 0).isLt, (m 2 1).isLt, (m 2 2).isLt⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **A partial round in the basis, in a circuit program.** For a state and constants below the
prime, the result is the round's three rows: its second element the row that starts with one. -/
theorem powerRound_spec (state constants : StateValue) :
    Spec (powerRound state constants) (fun r env =>
      state.e0.value env < prime → state.e1.value env < prime → state.e2.value env < prime →
      constants.e0.value env < prime → constants.e1.value env < prime →
      constants.e2.value env < prime →
        ∃ square fourth : Nat, PowerRound.RoundHolds mixRows prime
          ((state.e0.value env + constants.e0.value env) % prime)
          ((state.e1.value env + constants.e1.value env) % prime)
          ((state.e2.value env + constants.e2.value env) % prime) square fourth
          (r.e1.value env) (r.e0.value env) (r.e2.value env)) := by
  unfold powerRound
  refine Spec.seq (Spec.true _) fun square => ?_
  refine Spec.seq (Spec.true _) fun fourth => ?_
  refine Spec.seq (Spec.true _) fun fourthQ => ?_
  refine Spec.seq (Spec.true _) fun unit => ?_
  refine Spec.seq (Spec.true _) fun left => ?_
  refine Spec.seq (Spec.true _) fun right => ?_
  dsimp only
  refine Spec.seq (callTyped_spec (PowerRound.round "poseidon partial round" mixRows) _)
    fun _ => ?_
  refine Spec.pure fun env ⟨k, _, hholds, hinputs⟩ _ _ _ _ _ _ hW0 hW1 hW2 hK0 hK1 hK2 => ?_
  obtain ⟨hw0, hw0t, hw1, hw1t, hw2, hw2t, hk0, hk0t, hk1, hk1t, hk2, hk2t, hsq, hsqt, hf, hft,
    -, -, hu, hut, hl, hlt, hr, hrt, -⟩ := hinputs
  have hrelation := PowerRound.round_sound mixRows mixRows_below (fun id => env (.call k id))
    hholds
  rw [chipValue_of_values state.e0 hw0 hw0t, chipValue_of_values state.e1 hw1 hw1t,
    chipValue_of_values state.e2 hw2 hw2t, chipValue_of_values constants.e0 hk0 hk0t,
    chipValue_of_values constants.e1 hk1 hk1t, chipValue_of_values constants.e2 hk2 hk2t,
    chipValue_of_values square hsq hsqt, chipValue_of_values fourth hf hft,
    chipValue_of_values unit hu hut, chipValue_of_values left hl hlt,
    chipValue_of_values right hr hrt] at hrelation
  exact ⟨_, _, hrelation hW0 hW1 hW2 hK0 hK1 hK2⟩

/-- The outputs of a call of the full round chip, found by `id`: the three sums. -/
theorem sums_of_call (id : String → Nat) (env : Env) (k : Nat)
    (outs : Values (["x0", "x1", "x2"].flatMap (limbSegments id))) (h : outs = Values.of _ k) :
    match outs with
    | (x0Low, x0Top, x1Low, x1Top, x2Low, x2Top, ()) =>
      chipValue (fun i => env (.call k i)) id "x0" = FieldValue.value env ⟨x0Low, x0Top⟩ ∧
      chipValue (fun i => env (.call k i)) id "x1" = FieldValue.value env ⟨x1Low, x1Top⟩ ∧
      chipValue (fun i => env (.call k i)) id "x2" = FieldValue.value env ⟨x2Low, x2Top⟩ := by
  subst h
  have hout : ∀ name : String,
      chipValue (fun i => env (.call k i)) id name = FieldValue.value env
        ⟨Vector.ofFn fun i : Fin 3 => Value.whole 64 (.call k
            (#v[id (name ++ "0"), id (name ++ "1"), id (name ++ "2")])[i]),
          Vector.ofFn fun i : Fin 1 => Value.whole 63 (.call k (#v[id (name ++ "3")])[i])⟩ :=
    fun name => chipValue_of_values _
      (fun i row hrow => by
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        exact (Value.eval_whole env 64 _ hrow).symm)
      (fun i row hrow => by
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        exact (Value.eval_whole env 63 _ hrow).symm)
  exact ⟨hout "x0", hout "x1", hout "x2"⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **A call of the full round chip, in a circuit program.** For a state and constants below the
prime, the sums and the matrix's rows on the powers satisfy the chip's relation. -/
theorem matrixCall_spec (name : String) (matrix : FullRound.Matrix)
    (hmatrix : matrix.Below prime) (state constants powers : StateValue) :
    Spec (matrixCall name matrix state constants powers) (fun r env =>
      state.e0.value env < prime → state.e1.value env < prime → state.e2.value env < prime →
      constants.e0.value env < prime → constants.e1.value env < prime →
      constants.e2.value env < prime →
        FullRound.RoundRelation matrix prime (state.e0.value env) (state.e1.value env)
          (state.e2.value env) (constants.e0.value env) (constants.e1.value env)
          (constants.e2.value env) (powers.e0.value env) (powers.e1.value env)
          (powers.e2.value env) (r.2.e0.value env) (r.2.e1.value env) (r.2.e2.value env)
          (r.1.e0.value env) (r.1.e1.value env) (r.1.e2.value env)) := by
  unfold matrixCall
  refine Spec.seq (Spec.true _) fun row0 => ?_
  obtain ⟨q0, r0⟩ := row0
  refine Spec.seq (Spec.true _) fun row1 => ?_
  obtain ⟨q1, r1⟩ := row1
  refine Spec.seq (Spec.true _) fun row2 => ?_
  obtain ⟨q2, r2⟩ := row2
  dsimp only
  refine Spec.seq (Spec.true _) fun tops => ?_
  refine Spec.seq (callTyped_spec (FullRound.round name matrix) _) fun outs => ?_
  obtain ⟨x0Low, x0Top, x1Low, x1Top, x2Low, x2Top, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.pure fun env ⟨k, houts, hholds, hinputs⟩ _ _ _ _ hW0 hW1 hW2 hK0 hK1 hK2 => ?_
  obtain ⟨hw0, hw0t, hw1, hw1t, hw2, hw2t, hk0, hk0t, hk1, hk1t, hk2, hk2t, hs0, hs0t, hs1, hs1t,
    hs2, hs2t, -, -, hr0, hr0t, -, -, hr1, hr1t, -, -, hr2, hr2t, -⟩ :=
    inputsAre_join _ _ hinputs
  have hrelation := FullRound.round_sound matrix hmatrix (fun id => env (.call k id)) hholds
  obtain ⟨e0, e1, e2⟩ := sums_of_call (FullRound.roundChip matrix).output env k
    (x0Low, x0Top, x1Low, x1Top, x2Low, x2Top, ()) houts
  rw [chipValue_of_values state.e0 hw0 hw0t, chipValue_of_values state.e1 hw1 hw1t,
    chipValue_of_values state.e2 hw2 hw2t, chipValue_of_values constants.e0 hk0 hk0t,
    chipValue_of_values constants.e1 hk1 hk1t, chipValue_of_values constants.e2 hk2 hk2t,
    chipValue_of_values powers.e0 hs0 hs0t, chipValue_of_values powers.e1 hs1 hs1t,
    chipValue_of_values powers.e2 hs2 hs2t, chipValue_of_values r0 hr0 hr0t,
    chipValue_of_values r1 hr1 hr1t, chipValue_of_values r2 hr2 hr2t, e0, e1, e2] at hrelation
  exact hrelation hW0 hW1 hW2 hK0 hK1 hK2

/-- The fifth power modulo `p`, as two squares and a product. -/
def fifth (p x : Nat) : Nat := (x * x % p) * (x * x % p) % p * x % p

/-- **A fifth power, in a circuit program.** -/
theorem assertFifthPower_spec (x square fourth power : FieldValue) :
    Spec (assertFifthPower x square fourth power)
      (fun _ env => power.value env = fifth prime (x.value env)) := by
  unfold assertFifthPower
  refine Spec.seq (Square.assertSquare_spec x square) fun _ => ?_
  refine Spec.seq (Square.assertSquare_spec square fourth) fun _ => ?_
  refine (assertProduct_spec fourth x power).mono fun _ env hpower hfourth hsquare => ?_
  rw [hpower, hfourth, hsquare]
  rfl

end Gadgets.Poseidon
