import EpochCurve.ChordAddition
import EpochCurve.PoseidonPlan
import Epoch.Proofs.Gadgets.Poseidon

/-!
# The Poseidon circuit program computes Poseidon

`permutation_sound`: where the program's constraints hold on values that hold a state, its
result holds the specification's permutation of that state; and `hash_sound` for the hash of two
field elements. The rounds' statements over numbers modulo the prime (`powerRound_spec`,
`matrixCall_spec`) are read in the field, and the partial rounds' basis is undone by
`planned_eq_permute`.
-/

namespace Gadgets.Poseidon

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Pallas _root_.Poseidon
  _root_.Poseidon.Plan

/-- The values hold the state `s`. -/
def HoldsState (env : Env) (value : StateValue) (s : State) : Prop :=
  value.e0.value env = s[0].val ∧ value.e1.value env = s[1].val ∧ value.e2.value env = s[2].val

theorem val_lt (z : Base) : z.val < prime := z.isLt

/-- A field element of the specification, as one of the field. -/
def toF (z : Base) : F := z

theorem val_eq (z : Base) : z.val = @ZMod.val baseModulus z := rfl

/-- A field element's number, read in the field, is the element. -/
theorem cast_val (z : Base) : ((z.val : Nat) : F) = toF z := by
  rw [val_eq]; exact ZMod.natCast_zmod_val _

theorem val_lt_modulus (z : Base) : z.val < baseModulus := z.isLt

/-- A state of constants holds them. -/
theorem constantState_holds (env : Env) (s : State) : HoldsState env (constantState s) s := by
  have h : ∀ z : Base, (FieldValue.constant z.val).value env = z.val := fun z => by
    rw [FieldValue.constant_value]
    exact Nat.mod_eq_of_lt (Nat.lt_trans z.isLt (by decide))
  exact ⟨h s[0], h s[1], h s[2]⟩

/-- A row of numbers modulo the prime, read in the field. -/
theorem row_cast {c₀ c₁ c₂ P₀ P₁ P₂ R : Nat} {m₀ m₁ m₂ p₀ p₁ p₂ : F} (hc₀ : (c₀ : F) = m₀)
    (hc₁ : (c₁ : F) = m₁) (hc₂ : (c₂ : F) = m₂) (hP₀ : (P₀ : F) = p₀) (hP₁ : (P₁ : F) = p₁)
    (hP₂ : (P₂ : F) = p₂) (hR : R = (c₀ * P₀ + c₁ * P₁ + c₂ * P₂) % baseModulus) :
    R = (m₀ * p₀ + m₁ * p₁ + m₂ * p₂).val := by
  refine eq_val_of_cast (by rw [hR]; exact Nat.mod_lt _ (by decide)) ?_
  rw [hR, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, hc₀, hc₁, hc₂, hP₀, hP₁, hP₂]

/-- A sum modulo the prime, read in the field. -/
theorem sum_cast {W K : Nat} {w k : Base} (hW : W = w.val) (hK : K = k.val) :
    (((W + K) % baseModulus : Nat) : F) = toF w + toF k := by
  rw [ZMod.natCast_mod, Nat.cast_add, hW, hK, cast_val, cast_val]

/-- A fifth power modulo the prime, read in the field. -/
theorem fifth_cast {X P : Nat} {x : F} (hX : (X : F) = x) (hP : P = fifth baseModulus X) :
    (P : F) = x * x * x * x * x := by
  rw [hP]
  unfold fifth
  simp only [ZMod.natCast_mod, Nat.cast_mul, hX]
  ring

/-- **A full round** holds the specification's full round. -/
theorem fullRound_holds (r : Nat) (state : StateValue) :
    Spec (Gadgets.Poseidon.fullRound state (constantState (roundConstant r)))
      (fun out env => ∀ s : State, HoldsState env state s →
        HoldsState env out (_root_.Poseidon.fullRound r s)) := by
  unfold Gadgets.Poseidon.fullRound
  refine Spec.seq (Spec.true _) fun inputs0 => ?_
  obtain ⟨square0, fourth0, p0⟩ := inputs0
  refine Spec.seq (Spec.true _) fun inputs1 => ?_
  obtain ⟨square1, fourth1, p1⟩ := inputs1
  refine Spec.seq (Spec.true _) fun inputs2 => ?_
  obtain ⟨square2, fourth2, p2⟩ := inputs2
  dsimp only
  refine Spec.seq (matrixCall_spec "poseidon full round" (matrixOf entry) (matrixOf_below entry)
    state _ ⟨p0, p1, p2⟩) fun result => ?_
  obtain ⟨sums, result⟩ := result
  dsimp only
  refine Spec.seq (assertFifthPower_spec sums.e0 square0 fourth0 p0) fun _ => ?_
  refine Spec.seq (assertFifthPower_spec sums.e1 square1 fourth1 p1) fun _ => ?_
  refine Spec.seq (assertFifthPower_spec sums.e2 square2 fourth2 p2) fun _ => ?_
  refine Spec.pure fun env h2 h1 h0 hcall _ _ _ s ⟨hs0, hs1, hs2⟩ => ?_
  obtain ⟨hk0, hk1, hk2⟩ := constantState_holds env (roundConstant r)
  have hprime : prime = baseModulus := rfl
  obtain ⟨hx0, hx1, hx2, hmap⟩ := hcall (hs0 ▸ val_lt _) (hs1 ▸ val_lt _) (hs2 ▸ val_lt _)
    (hk0 ▸ val_lt _) (hk1 ▸ val_lt _) (hk2 ▸ val_lt _)
  rw [hprime] at hx0 hx1 hx2 h0 h1 h2 hmap
  have cx0 : ((sums.e0.value env : Nat) : F) = toF s[0] + toF (roundConstant r)[0] := by
    rw [hx0]; exact sum_cast hs0 hk0
  have cx1 : ((sums.e1.value env : Nat) : F) = toF s[1] + toF (roundConstant r)[1] := by
    rw [hx1]; exact sum_cast hs1 hk1
  have cx2 : ((sums.e2.value env : Nat) : F) = toF s[2] + toF (roundConstant r)[2] := by
    rw [hx2]; exact sum_cast hs2 hk2
  have c0 := fifth_cast cx0 h0
  have c1 := fifth_cast cx1 h1
  have c2 := fifth_cast cx2 h2
  have hpos : 0 < baseModulus := by decide
  obtain ⟨e0, e1, e2⟩ := hmap (by rw [h0]; exact Nat.mod_lt _ hpos)
    (by rw [h1]; exact Nat.mod_lt _ hpos) (by rw [h2]; exact Nat.mod_lt _ hpos)
  exact ⟨row_cast (cast_val (entry 0 0)) (cast_val (entry 0 1))
      (cast_val (entry 0 2)) c0 c1 c2 e0,
    row_cast (cast_val (entry 1 0)) (cast_val (entry 1 1))
      (cast_val (entry 1 2)) c0 c1 c2 e1,
    row_cast (cast_val (entry 2 0)) (cast_val (entry 2 1))
      (cast_val (entry 2 2)) c0 c1 c2 e2⟩

/-- **A matrix applied to a state** holds the matrix's product with the state. -/
theorem linearMap_holds (name : String) (m : Nat → Nat → Base) (state : StateValue) :
    Spec (linearMap name m state) (fun out env => ∀ s : State, HoldsState env state s →
      HoldsState env out (apply m s)) := by
  unfold linearMap
  dsimp only
  refine Spec.seq (matrixCall_spec name (matrixOf m) (matrixOf_below m) _ _ state)
    fun result => ?_
  obtain ⟨sums, result⟩ := result
  dsimp only
  refine Spec.pure fun env hcall s ⟨hs0, hs1, hs2⟩ => ?_
  obtain ⟨hz0, hz1, hz2⟩ := constantState_holds env #v[field 0, field 0, field 0]
  have hprime : prime = baseModulus := rfl
  obtain ⟨-, -, -, hmap⟩ := hcall (hz0 ▸ val_lt _) (hz1 ▸ val_lt _) (hz2 ▸ val_lt _)
    (hz0 ▸ val_lt _) (hz1 ▸ val_lt _) (hz2 ▸ val_lt _)
  rw [hprime] at hmap
  obtain ⟨e0, e1, e2⟩ := hmap (hs0 ▸ val_lt_modulus _) (hs1 ▸ val_lt_modulus _)
    (hs2 ▸ val_lt_modulus _)
  have c0 : ((state.e0.value env : Nat) : F) = s[0] := by rw [hs0]; exact cast_val _
  have c1 : ((state.e1.value env : Nat) : F) = s[1] := by rw [hs1]; exact cast_val _
  have c2 : ((state.e2.value env : Nat) : F) = s[2] := by rw [hs2]; exact cast_val _
  exact ⟨row_cast (cast_val (m 0 0)) (cast_val (m 0 1))
      (cast_val (m 0 2)) c0 c1 c2 e0,
    row_cast (cast_val (m 1 0)) (cast_val (m 1 1))
      (cast_val (m 1 2)) c0 c1 c2 e1,
    row_cast (cast_val (m 2 0)) (cast_val (m 2 1))
      (cast_val (m 2 2)) c0 c1 c2 e2⟩

/-! ## The partial rounds -/

theorem unit_row (x v₁ v₂ u₁ u₂ : F) :
    x * (x * x * (x * x)) + u₁ * v₁ + u₂ * v₂ = 1 * (x * x * x * x * x) + u₁ * v₁ + u₂ * v₂ := by
  ring

theorem other_row (n₀ n₁ n₂ u₁ u₂ p v₁ v₂ : F) :
    n₀ * (1 * p + u₁ * v₁ + u₂ * v₂) + (n₁ - n₀ * u₁) * v₁ + (n₂ - n₀ * u₂) * v₂ =
      n₀ * p + n₁ * v₁ + n₂ * v₂ := by
  ring

/-- The power round's numbers, read in the field: the three rows of the partial rounds' matrix
on `(x^5, v₁, v₂)`. -/
theorem powerRound_values {X V₁ V₂ SQ F4 U L R : Nat} {x v₁ v₂ : F} (hX : (X : F) = x)
    (hV₁ : (V₁ : F) = v₁) (hV₂ : (V₂ : F) = v₂)
    (h : PowerRound.RoundHolds mixRows baseModulus X V₁ V₂ SQ F4 U L R) :
    L = (toF (mix 0 0) * (x * x * x * x * x) + toF (mix 0 1) * v₁ + toF (mix 0 2) * v₂).val ∧
      U = (toF (mix 1 0) * (x * x * x * x * x) + toF (mix 1 1) * v₁ + toF (mix 1 2) * v₂).val ∧
      R = (toF (mix 2 0) * (x * x * x * x * x) + toF (mix 2 1) * v₁ + toF (mix 2 2) * v₂).val := by
  obtain ⟨hSQ, hF4, hU, hL, hR⟩ := h
  have one : toF (mix 1 0) = 1 := by decide
  have cSQ : (SQ : F) = x * x := by rw [hSQ, ZMod.natCast_mod, Nat.cast_mul, hX]
  have cF4 : (F4 : F) = x * x * (x * x) := by rw [hF4, ZMod.natCast_mod, Nat.cast_mul, cSQ]
  have eU := (row_cast hX (cast_val (mix 1 1)) (cast_val (mix 1 2)) cF4 hV₁ hV₂ hU).trans
    (congrArg ZMod.val (unit_row x v₁ v₂ (toF (mix 1 1)) (toF (mix 1 2))))
  have cU : (U : F) = 1 * (x * x * x * x * x) + toF (mix 1 1) * v₁ + toF (mix 1 2) * v₂ := by
    rw [eU]; exact ZMod.natCast_zmod_val _
  have eL := row_cast (cast_val (mix 0 0)) (cast_val (mix 0 1 - mix 0 0 * mix 1 1))
    (cast_val (mix 0 2 - mix 0 0 * mix 1 2)) cU hV₁ hV₂ hL
  have eR := row_cast (cast_val (mix 2 0)) (cast_val (mix 2 1 - mix 2 0 * mix 1 1))
    (cast_val (mix 2 2 - mix 2 0 * mix 1 2)) cU hV₁ hV₂ hR
  refine ⟨eL.trans (congrArg ZMod.val ?_), ?_, eR.trans (congrArg ZMod.val ?_)⟩
  · exact other_row (toF (mix 0 0)) (toF (mix 0 1)) (toF (mix 0 2)) _ _ _ _ _
  · rw [one]; exact eU
  · exact other_row (toF (mix 2 0)) (toF (mix 2 1)) (toF (mix 2 2)) _ _ _ _ _

/-- **A partial round in the basis** holds the planned round. -/
theorem powerRound_holds (r : Nat) (state : StateValue) :
    Spec (powerRound state (constantState (apply basis (roundConstant r))))
      (fun out env => ∀ w : State, HoldsState env state w →
        HoldsState env out (plannedRound r w)) :=
  (powerRound_spec state _).mono fun out env h w ⟨hw0, hw1, hw2⟩ => by
    obtain ⟨hk0, hk1, hk2⟩ := constantState_holds env (apply basis (roundConstant r))
    have hprime : prime = baseModulus := rfl
    obtain ⟨_, _, hround⟩ := h (hw0 ▸ val_lt _) (hw1 ▸ val_lt _) (hw2 ▸ val_lt _)
      (hk0 ▸ val_lt _) (hk1 ▸ val_lt _) (hk2 ▸ val_lt _)
    rw [hprime] at hround
    obtain ⟨eL, eU, eR⟩ := powerRound_values (sum_cast hw0 hk0) (sum_cast hw1 hk1)
      (sum_cast hw2 hk2) hround
    exact ⟨eL, eU, eR⟩

/-! ## The permutation -/

/-- **The full rounds** hold the specification's. -/
theorem fullRounds_holds : ∀ (n r : Nat) (state : StateValue),
    Spec (Gadgets.Poseidon.fullRounds n r state) (fun out env => ∀ s : State,
      HoldsState env state s → HoldsState env out (_root_.Poseidon.fullRounds n r s))
  | 0, _, _ => Spec.pure fun _ _ h => h
  | n + 1, r, state => by
    unfold Gadgets.Poseidon.fullRounds
    refine Spec.seq (fullRound_holds r state) fun next => ?_
    exact (fullRounds_holds n (r + 1) next).mono fun out env h hnext s hs => h _ (hnext s hs)

/-- **The partial rounds in the basis** hold the planned rounds. -/
theorem powerRounds_holds : ∀ (n r : Nat) (state : StateValue),
    Spec (powerRounds n r state) (fun out env => ∀ w : State,
      HoldsState env state w → HoldsState env out (plannedRounds n r w))
  | 0, _, _ => Spec.pure fun _ _ h => h
  | n + 1, r, state => by
    unfold powerRounds
    refine Spec.seq (powerRound_holds r state) fun next => ?_
    exact (powerRounds_holds n (r + 1) next).mono fun out env h hnext w hw => h _ (hnext w hw)

/-- **The permutation is sound.** Where its constraints hold on values that hold a state, its
result holds the specification's permutation of the state. -/
theorem permutation_sound (state : StateValue) :
    Spec (permutation state) (fun out env => ∀ s : State, HoldsState env state s →
      HoldsState env out (permute s)) := by
  unfold permutation
  refine composite_spec ?_
  refine Spec.seq (fullRounds_holds 4 0 state) fun s₁ => ?_
  refine Spec.seq (linearMap_holds "poseidon enter basis" basis s₁) fun s₂ => ?_
  refine Spec.seq (powerRounds_holds 56 4 s₂) fun s₃ => ?_
  refine Spec.seq (linearMap_holds "poseidon leave basis" unbasis s₃) fun s₄ => ?_
  refine (fullRounds_holds 4 60 s₄).mono fun out env h₅ h₄ h₃ h₂ h₁ s hs => ?_
  rw [← planned_eq_permute]
  exact h₅ _ (h₄ _ (h₃ _ (h₂ _ (h₁ s hs))))

/-- **The hash is sound.** Where its constraints hold on values that hold two field elements,
its result holds their Poseidon hash. -/
theorem hash_sound (a b : FieldValue) :
    Spec (Gadgets.Poseidon.hash a b) (fun out env => ∀ x y : Base, a.value env = x.val →
      b.value env = y.val → out.value env = (_root_.Poseidon.hash x y).val) := by
  unfold Gadgets.Poseidon.hash
  refine Spec.seq (permutation_sound _) fun out => ?_
  refine Spec.pure fun env h x y hx hy => ?_
  have hcapacity : (FieldValue.constant (2 ^ 65)).value env = (field (2 ^ 65)).val := by
    rw [FieldValue.constant_value]; decide
  exact (h #v[x, y, field (2 ^ 65)] ⟨hx, hy, hcapacity⟩).1

end Gadgets.Poseidon
