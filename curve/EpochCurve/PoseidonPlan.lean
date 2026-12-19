import EpochCurve.Pallas.Field
import Epoch.Gadgets.PoseidonPlan

/-!
# The permutation in the partial rounds' basis is the specification's

`planned_eq_permute`: Poseidon with its 56 partial rounds run in the basis `T`, with the one
matrix `N`, is the specification's permutation. It rests on identities of the matrices' entries
that the kernel checks: `N diag(γ^5, A) = T M`, `T` is block-diagonal, and its inverse is its
inverse.
-/

namespace Poseidon.Plan

open Pallas

/-- A row of the round in the basis is the row of `T M` on the round's values. -/
theorem row_identity {n₀ n₁ n₂ t₀ t₁ t₂ g z₀₁ z₀₂ z₁₀ z₂₀ a₁₁ a₁₂ a₂₁ a₂₂ m₀₀ m₀₁ m₀₂ m₁₀ m₁₁ m₁₂
    m₂₀ m₂₁ m₂₂ : F} (h₀₁ : z₀₁ = 0) (h₀₂ : z₀₂ = 0) (h₁₀ : z₁₀ = 0) (h₂₀ : z₂₀ = 0)
    (c₀ : n₀ * (g * g * g * g * g) = t₀ * m₀₀ + t₁ * m₁₀ + t₂ * m₂₀)
    (c₁ : n₁ * a₁₁ + n₂ * a₂₁ = t₀ * m₀₁ + t₁ * m₁₁ + t₂ * m₂₁)
    (c₂ : n₁ * a₁₂ + n₂ * a₂₂ = t₀ * m₀₂ + t₁ * m₁₂ + t₂ * m₂₂) (s₀ s₁ s₂ k₀ k₁ k₂ : F) :
    n₀ * ((g * s₀ + z₀₁ * s₁ + z₀₂ * s₂ + (g * k₀ + z₀₁ * k₁ + z₀₂ * k₂)) *
          (g * s₀ + z₀₁ * s₁ + z₀₂ * s₂ + (g * k₀ + z₀₁ * k₁ + z₀₂ * k₂)) *
          (g * s₀ + z₀₁ * s₁ + z₀₂ * s₂ + (g * k₀ + z₀₁ * k₁ + z₀₂ * k₂)) *
          (g * s₀ + z₀₁ * s₁ + z₀₂ * s₂ + (g * k₀ + z₀₁ * k₁ + z₀₂ * k₂)) *
          (g * s₀ + z₀₁ * s₁ + z₀₂ * s₂ + (g * k₀ + z₀₁ * k₁ + z₀₂ * k₂))) +
        n₁ * (z₁₀ * s₀ + a₁₁ * s₁ + a₁₂ * s₂ + (z₁₀ * k₀ + a₁₁ * k₁ + a₁₂ * k₂)) +
        n₂ * (z₂₀ * s₀ + a₂₁ * s₁ + a₂₂ * s₂ + (z₂₀ * k₀ + a₂₁ * k₁ + a₂₂ * k₂)) =
      t₀ * (m₀₀ * ((s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀)) +
          m₀₁ * (s₁ + k₁) + m₀₂ * (s₂ + k₂)) +
        t₁ * (m₁₀ * ((s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀)) +
          m₁₁ * (s₁ + k₁) + m₁₂ * (s₂ + k₂)) +
        t₂ * (m₂₀ * ((s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀)) +
          m₂₁ * (s₁ + k₁) + m₂₂ * (s₂ + k₂)) := by
  subst h₀₁ h₀₂ h₁₀ h₂₀
  linear_combination ((s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀) * (s₀ + k₀)) * c₀ +
    (s₁ + k₁) * c₁ + (s₂ + k₂) * c₂

/-- A row of the inverse of `T` on `T` of a state is the state's element. -/
theorem inverse_row {u₀ u₁ u₂ t₀₀ t₀₁ t₀₂ t₁₀ t₁₁ t₁₂ t₂₀ t₂₁ t₂₂ e₀ e₁ e₂ : F}
    (c₀ : u₀ * t₀₀ + u₁ * t₁₀ + u₂ * t₂₀ = e₀) (c₁ : u₀ * t₀₁ + u₁ * t₁₁ + u₂ * t₂₁ = e₁)
    (c₂ : u₀ * t₀₂ + u₁ * t₁₂ + u₂ * t₂₂ = e₂) (s₀ s₁ s₂ : F) :
    u₀ * (t₀₀ * s₀ + t₀₁ * s₁ + t₀₂ * s₂) + u₁ * (t₁₀ * s₀ + t₁₁ * s₁ + t₁₂ * s₂) +
        u₂ * (t₂₀ * s₀ + t₂₁ * s₁ + t₂₂ * s₂) = e₀ * s₀ + e₁ * s₁ + e₂ * s₂ := by
  linear_combination s₀ * c₀ + s₁ * c₁ + s₂ * c₂

/-- `T` is block-diagonal. -/
theorem basis_zeros : (basis 0 1 : F) = 0 ∧ (basis 0 2 : F) = 0 ∧ (basis 1 0 : F) = 0 ∧
    (basis 2 0 : F) = 0 := by decide

/-- `N diag(γ^5, A) = T M`, entry by entry. -/
theorem mix_identities : ∀ i : Fin 3,
    mix i 0 * (basis 0 0 * basis 0 0 * basis 0 0 * basis 0 0 * basis 0 0) =
        basis i 0 * entry 0 0 + basis i 1 * entry 1 0 + basis i 2 * entry 2 0 ∧
      mix i 1 * basis 1 1 + mix i 2 * basis 2 1 =
        basis i 0 * entry 0 1 + basis i 1 * entry 1 1 + basis i 2 * entry 2 1 ∧
      mix i 1 * basis 1 2 + mix i 2 * basis 2 2 =
        basis i 0 * entry 0 2 + basis i 1 * entry 1 2 + basis i 2 * entry 2 2 := by decide

/-- The inverse of `T` is its inverse, entry by entry. -/
theorem unbasis_identities : ∀ i j : Fin 3,
    unbasis i 0 * basis 0 j + unbasis i 1 * basis 1 j + unbasis i 2 * basis 2 j =
      field (if i = j then 1 else 0) := by decide

/-- The matrix of the partial rounds has a row that starts with one, as the power round chip
takes. -/
theorem mix_unit_row : mix 1 0 = field 1 ∧ mix 1 1 = field 0 ∧ mix 2 0 = field 0 ∧
    mix 2 1 = field 1 := by decide

theorem pick₀ (a b c : F) : 1 * a + 0 * b + 0 * c = a := by ring
theorem pick₁ (a b c : F) : 0 * a + 1 * b + 0 * c = b := by ring
theorem pick₂ (a b c : F) : 0 * a + 0 * b + 1 * c = c := by ring

/-- A state is its three elements. -/
theorem State.eta (s : State) : s = #v[s[0], s[1], s[2]] := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- **A round in the basis** is the specification's round, in the basis. -/
theorem plannedRound_basis (r : Nat) (s : State) :
    plannedRound r (apply basis s) = apply basis (partialRound r s) := by
  obtain ⟨z₀₁, z₀₂, z₁₀, z₂₀⟩ := basis_zeros
  have h₀ := mix_identities 0
  have h₁ := mix_identities 1
  have h₂ := mix_identities 2
  rw [State.eta (plannedRound r (apply basis s)), State.eta (apply basis (partialRound r s))]
  have e₀ : (plannedRound r (apply basis s))[0] = (apply basis (partialRound r s))[0] :=
    row_identity z₀₁ z₀₂ z₁₀ z₂₀ h₀.1 h₀.2.1 h₀.2.2 s[0] s[1] s[2] (roundConstant r)[0]
      (roundConstant r)[1] (roundConstant r)[2]
  have e₁ : (plannedRound r (apply basis s))[1] = (apply basis (partialRound r s))[1] :=
    row_identity z₀₁ z₀₂ z₁₀ z₂₀ h₁.1 h₁.2.1 h₁.2.2 s[0] s[1] s[2] (roundConstant r)[0]
      (roundConstant r)[1] (roundConstant r)[2]
  have e₂ : (plannedRound r (apply basis s))[2] = (apply basis (partialRound r s))[2] :=
    row_identity z₀₁ z₀₂ z₁₀ z₂₀ h₂.1 h₂.2.1 h₂.2.2 s[0] s[1] s[2] (roundConstant r)[0]
      (roundConstant r)[1] (roundConstant r)[2]
  rw [e₀, e₁, e₂]

/-- **The rounds in the basis** are the specification's rounds, in the basis. -/
theorem plannedRounds_basis : ∀ (n r : Nat) (s : State),
    plannedRounds n r (apply basis s) = apply basis (partialRounds n r s)
  | 0, _, _ => rfl
  | n + 1, r, s => by
    show plannedRounds n (r + 1) (plannedRound r (apply basis s)) =
      apply basis (partialRounds n (r + 1) (partialRound r s))
    rw [plannedRound_basis, plannedRounds_basis n (r + 1)]

/-- Leaving the basis undoes entering it. -/
theorem unbasis_basis (s : State) : apply unbasis (apply basis s) = s := by
  have h := unbasis_identities
  rw [State.eta (apply unbasis (apply basis s))]
  have one : ((field 1 : Base) : F) = 1 := by decide
  have zero : ((field 0 : Base) : F) = 0 := by decide
  have e₀ : (apply unbasis (apply basis s))[0] = s[0] :=
    (inverse_row (h 0 0) (h 0 1) (h 0 2) s[0] s[1] s[2]).trans (by
      show ((field 1 : Base) : F) * (s[0] : F) + ((field 0 : Base) : F) * (s[1] : F) +
        ((field 0 : Base) : F) * (s[2] : F) = (s[0] : F)
      rw [one, zero]; exact pick₀ _ _ _)
  have e₁ : (apply unbasis (apply basis s))[1] = s[1] :=
    (inverse_row (h 1 0) (h 1 1) (h 1 2) s[0] s[1] s[2]).trans (by
      show ((field 0 : Base) : F) * (s[0] : F) + ((field 1 : Base) : F) * (s[1] : F) +
        ((field 0 : Base) : F) * (s[2] : F) = (s[1] : F)
      rw [one, zero]; exact pick₁ _ _ _)
  have e₂ : (apply unbasis (apply basis s))[2] = s[2] :=
    (inverse_row (h 2 0) (h 2 1) (h 2 2) s[0] s[1] s[2]).trans (by
      show ((field 0 : Base) : F) * (s[0] : F) + ((field 0 : Base) : F) * (s[1] : F) +
        ((field 1 : Base) : F) * (s[2] : F) = (s[2] : F)
      rw [one, zero]; exact pick₂ _ _ _)
  rw [e₀, e₁, e₂]
  exact (State.eta s).symm

/-- **The permutation with its partial rounds in the basis is the specification's.** -/
theorem planned_eq_permute (s : State) : planned s = permute s := by
  unfold planned permute
  rw [plannedRounds_basis, unbasis_basis]

end Poseidon.Plan
