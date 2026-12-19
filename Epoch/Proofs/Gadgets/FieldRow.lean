import Epoch.Gadgets.FieldRow
import Epoch.Proofs.Gadgets.FieldSquare

/-!
# Congruences of a row of field values, proved

Where a row's chip holds, its equation holds modulo its modulus: `linearCongruence_spec` and
`rowCongruence_spec`.
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

/-- The sum of a row's terms, in `F` and `v`. -/
def rowSum (F : BuildState) (v : Nat → Bits) (terms : List Scaled) : Int :=
  (terms.map fun term => term.scale * (valueOf F v term.word : Int)).sum

theorem rowSum_scaled (F : BuildState) (v : Nat → Bits) (d : Int) : ∀ terms : List Scaled,
    (terms.map fun term => d * term.scale * valueOf F v term.word).sum = d * rowSum F v terms
  | [] => by simp [rowSum]
  | term :: terms => by
    have ih := rowSum_scaled F v d terms
    simp only [rowSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind

/-- **A linear congruence**: where the chip holds, the row's terms total zero modulo the
modulus. -/
theorem linearCongruence_spec (columns : Nat) (hk : 0 < columns) (hfuel : columns ≤ 298)
    (wrap : Wrap) (terms : List Scaled) :
    ChipSpec (linearCongruence columns wrap terms) (fun _ F v => ∃ wrapped : Int,
      rowSum F v terms = ({ wrap } : Summands columns).modulus * wrapped) := by
  unfold linearCongruence
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (foldlM_adds (f := fun s (term : Scaled) => s.scaled term.word term.scale)
    (added := fun term F v => term.scale * valueOf F v term.word)
    (fun s term => scaled_spec s hk hfuel term.word term.scale) terms _) wf trivial
    fun s₁ st wf _ h₁ => ?_
  refine ChipSpec.last (check_spec s₁ hk) wf fun _ F v hterms hcheck => ?_
  obtain ⟨w₁, e₁⟩ := hterms
  obtain ⟨w, e⟩ := hcheck
  rw [modulus_congr h₁] at e
  have hstart : ({ wrap } : Summands columns).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  rw [hstart] at e₁
  exact ⟨w - w₁, by unfold rowSum; grind⟩

/-- The end of `rowCongruence_spec` modulo an odd modulus, as algebra: twice the product at the
half place is the product. -/
theorem rowCongruence_algebra {A B S T M c total₁ total₂ w₁ w₂ w : Int} (hT : 2 * T = M * c + 1)
    (e₁ : total₁ = 0 + -(2 * A * B * T) + M * w₁) (e₂ : total₂ = total₁ + 1 * S + M * w₂)
    (e : total₂ = M * w) : A * B = S + M * (w₁ + w₂ - w - A * B * c) := by
  subst e₁ e₂
  have h : 2 * A * B * T = A * B * (M * c + 1) := by rw [← hT]; grind
  grind

/-- The end of `rowCongruence_spec` modulo a power of two, as algebra: the doubled row holds
modulo half the modulus. -/
theorem rowCongruence_halved {A B S H total₁ total₂ w₁ w₂ w : Int}
    (e₁ : total₁ = 0 + -(2 * A * B * 1) + 2 * H * w₁) (e₂ : total₂ = total₁ + 2 * S + 2 * H * w₂)
    (e : total₂ = 2 * H * w) : A * B = S + H * (w₁ + w₂ - w) := by
  subst e₁ e₂
  grind

/-- **A row's congruence**: where the chip holds, `a * b` is the row's terms' total modulo
`rowModulus wrap columns`. -/
theorem rowCongruence_spec (columns : Nat) (hk : 0 < columns) (hfuel : columns ≤ 298)
    (wrap : Wrap) {wa wb : Nat} (a : Vec wa) (b : Vec wb) (terms : List Scaled) :
    ChipSpec (rowCongruence columns wrap a b terms) (fun _ F v => ∃ wrapped : Int,
      (valueOf F v a : Int) * valueOf F v b =
        rowSum F v terms + rowModulus wrap columns * wrapped) := by
  unfold rowCongruence
  dsimp only
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (subtractTwiceProduct_spec _ hk hfuel a b _) wf trivial
    fun s₁ st wf _ h₁ => ?_
  refine Logic.step (foldlM_adds
    (f := fun s (term : Scaled) =>
      s.scaled term.word ((if wrap = .dropped then 2 else 1) * term.scale))
    (added := fun term F v =>
      (if wrap = .dropped then 2 else 1) * term.scale * valueOf F v term.word)
    (fun s term => scaled_spec s hk hfuel term.word _) terms s₁) wf trivial
    fun s₂ st wf _ h₂ => ?_
  refine ChipSpec.last (check_spec s₂ hk) wf fun _ F v hproduct hterms hcheck => ?_
  obtain ⟨w₁, e₁⟩ := hproduct
  obtain ⟨w₂, e₂⟩ := hterms
  obtain ⟨w, e⟩ := hcheck
  rw [modulus_congr h₁] at e₂
  rw [modulus_congr (h₂.trans h₁)] at e
  have hstart : ({ wrap } : Summands columns).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  rw [hstart] at e₁
  dsimp only at e₂
  rw [rowSum_scaled] at e₂
  obtain ⟨n, rfl⟩ : ∃ n, columns = n + 1 := ⟨columns - 1, by omega⟩
  cases wrap with
  | dropped =>
    simp only [↓reduceIte, halfShift, Int.pow_zero, Summands.modulus] at e₁ e₂ e
    rw [Int.pow_succ, Int.mul_comm _ 2] at e₁ e₂ e
    exact ⟨w₁ + w₂ - w, rowCongruence_halved e₁ e₂ e⟩
  | cyclic =>
    simp only [reduceCtorEq, ↓reduceIte, halfShift, Nat.add_sub_cancel, Summands.modulus]
      at e₁ e₂ e
    refine ⟨_, rowCongruence_algebra (c := 1) ?_ e₁ e₂ e⟩
    show (2 : Int) * 2 ^ n = (2 ^ (n + 1) - 1) * 1 + 1
    rw [Int.pow_succ]
    omega
  | negacyclic =>
    simp only [reduceCtorEq, ↓reduceIte, halfShift, Summands.modulus] at e₁ e₂ e
    refine ⟨_, rowCongruence_algebra (c := 2 ^ (n + 1) - 1) ?_ e₁ e₂ e⟩
    show (2 : Int) * 2 ^ (2 * (n + 1) - 1) = (2 ^ (n + 1) + 1) * (2 ^ (n + 1) - 1) + 1
    rw [show 2 * (n + 1) - 1 = (n + 1) + n by omega, Int.pow_add, Int.pow_succ]
    generalize (2 : Int) ^ n = Y
    grind

end Gadgets.FieldProduct
