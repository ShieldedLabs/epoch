import EpochCurve.FixedBase
import Epoch.Tests.FastMultiple

/-!
# Doubling and adding is the specification's multiple

`multiplyPoint_eq_multiple`: on a point of the curve, `Arithmetization.multiplyPoint`, which
doubles and adds from the scalar's top bit down, is the specification's `Point.multiple`, which
adds the point `k` times.

The rest carries this to the formulas the vector tests evaluate
(`Epoch/Tests/FastMultiple.lean`): `fastKeys_eq`, `openNote_eq` and `openInput_eq` say that
`keys`, `openNote` and `openInput` are those formulas, for parameters and notes whose points are
on the curve. The four fixed points of `Orchard.parameters` are on the curve, which Lean's
kernel checks, so for those parameters the equalities hold as they stand (`fastKeys_orchard`,
`openNote_orchard`, `openInput_orchard`).
-/

namespace RecoveryJoinSplit

open Arithmetization Pallas Pallas.Group Gadgets.FixedBase

/-- Doubling and adding over the bits of `k` from `i` up, `m` of them, gives `[k / 2 ^ i] P`
when `k` has no bit from `i + m` on. -/
private theorem doubleAndAdd {P : Point} (hP : P.onCurve) (k : Nat) : ∀ m i : Nat,
    k < 2 ^ (i + m) →
    (List.range' i m).foldr (fun i sum =>
      let doubled := sum.add sum
      if k.testBit i then doubled.add P else doubled) .identity = P.multiple (k / 2 ^ i)
  | 0, i, h => by
    rw [Nat.div_eq_of_lt (by simpa using h)]; rfl
  | m + 1, i, h => by
    have hbound : k < 2 ^ (i + 1 + m) := by rw [show i + 1 + m = i + (m + 1) by omega]; exact h
    rw [List.range'_succ, List.foldr_cons, doubleAndAdd hP k m (i + 1) hbound]
    have hsplit : k / 2 ^ i = 2 * (k / 2 ^ (i + 1)) + k / 2 ^ i % 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have hbit : k.testBit i = decide (k / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    simp only [multiple_add hP, hbit, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with h0 | h1
    · simp only [h0, Nat.zero_ne_one, ↓reduceIte]
      rw [hsplit, h0]; congr 1; omega
    · simp only [h1, ↓reduceIte]
      rw [hsplit, h1]
      show (P.multiple _).add P = (P.multiple _).add P
      congr 2; omega

/-- **Doubling and adding is the specification's multiple**, on a point of the curve given by
its coordinates, `(0, 0)` being the point at infinity. -/
theorem multiplyPoint_eq_multiple (x y k : Nat)
    (onCurve : (if x = 0 ∧ y = 0 then Point.identity
      else Point.affine (field x) (field y)).onCurve) :
    multiplyPoint x y k = (if x = 0 ∧ y = 0 then Point.identity
      else Point.affine (field x) (field y)).multiple k := by
  have hk : k < 2 ^ (0 + bitLength k) := by
    unfold bitLength
    split
    · omega
    · rw [Nat.zero_add]; exact Nat.lt_log2_self
  have h := doubleAndAdd onCurve k (bitLength k) 0 hk
  rw [Nat.pow_zero, Nat.div_one, ← List.range_eq_range'] at h
  exact h

/-- `fastMultiple` is the specification's multiple, on a point of the curve. -/
theorem fastMultiple_eq {P : Point} (hP : P.onCurve) (n : Nat) :
    fastMultiple P n = P.multiple n := by
  cases P with
  | identity => exact multiplyPoint_eq_multiple 0 0 n trivial
  | affine x y =>
    have hy : ¬(x.val = 0 ∧ y.val = 0) := fun h =>
      affine_y_ne_zero (x := x) (y := y) hP (Fin.ext h.2)
    have hx : field x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    have hy' : field y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
    have h := multiplyPoint_eq_multiple x.val y.val n
      (by simp only [hy, ↓reduceIte, hx, hy']; exact hP)
    simp only [hy, ↓reduceIte, hx, hy'] at h
    exact h

/-- `fastKeys` is `keys`, for a spend generator and a blinding generator on the curve. -/
theorem fastKeys_eq {p : Parameters} (spend : p.spendGenerator.onCurve)
    (blinder : p.ivkBlinder.onCurve) (sk : Vector Byte 32) : fastKeys p sk = keys p sk := by
  simp only [fastKeys, keys, fastMultiple_eq spend, fastMultiple_eq blinder]

/-- `openNote` is `commitmentWith` at the note's own randomness, with the note's `psi`. -/
theorem openNote_eq {p : Parameters} (blinder : p.noteBlinder.onCurve) (o : Opening)
    (pk : Point) (rho : Base) :
    openNote p o pk rho =
      (commitmentWith p o pk rho (noteRandomness o pk rho), notePsi o rho) := by
  simp only [openNote, commitmentWith, noteRandomness, fastMultiple_eq blinder]

/-- `openInput` is `commitmentWith` and `nullifierWith`: the note's transmission key is
`fastMultiple` of its `gd` by its viewing key, its commitment is at its own randomness, and
its nullifier is that of the commitment. -/
theorem openInput_eq {p : Parameters} (blinder : p.noteBlinder.onCurve)
    (nullifier : p.nullifierGenerator.onCurve) (k : Keys) (i : InputNote) (gd : i.gd.onCurve) :
    openInput p k i =
      let pk := fastMultiple i.gd (scalar (k.ivk i).val)
      let rcm := noteRandomness i.toOpening pk i.rho
      let commitment := commitmentWith p i.toOpening pk i.rho rcm
      ⟨extract commitment,
        nullifierWith p k.nk i.rho (notePsi i.toOpening i.rho) commitment⟩ := by
  simp only [openInput, openNote_eq blinder, nullifierWith, fastMultiple_eq gd,
    fastMultiple_eq nullifier]

/-! ## Orchard's parameters -/

namespace Orchard

theorem spendGenerator_onCurve : parameters.spendGenerator.onCurve := by
  show (_ : Base) * _ = _; decide +kernel

theorem nullifierGenerator_onCurve : parameters.nullifierGenerator.onCurve := by
  show (_ : Base) * _ = _; decide +kernel

theorem ivkBlinder_onCurve : parameters.ivkBlinder.onCurve := by
  show (_ : Base) * _ = _; decide +kernel

theorem noteBlinder_onCurve : parameters.noteBlinder.onCurve := by
  show (_ : Base) * _ = _; decide +kernel

/-- `fastKeys` is `keys`, for Orchard's parameters. -/
theorem fastKeys_orchard (sk : Vector Byte 32) : fastKeys parameters sk = keys parameters sk :=
  fastKeys_eq spendGenerator_onCurve ivkBlinder_onCurve sk

/-- `openNote` is `commitmentWith` at the note's own randomness, for Orchard's parameters. -/
theorem openNote_orchard (o : Opening) (pk : Point) (rho : Base) :
    openNote parameters o pk rho =
      (commitmentWith parameters o pk rho (noteRandomness o pk rho), notePsi o rho) :=
  openNote_eq noteBlinder_onCurve o pk rho

/-- `openInput` is `commitmentWith` and `nullifierWith`, for Orchard's parameters and a note
whose `gd` is on the curve. -/
theorem openInput_orchard (k : Keys) (i : InputNote) (gd : i.gd.onCurve) :
    openInput parameters k i =
      let pk := fastMultiple i.gd (scalar (k.ivk i).val)
      let rcm := noteRandomness i.toOpening pk i.rho
      let commitment := commitmentWith parameters i.toOpening pk i.rho rcm
      ⟨extract commitment,
        nullifierWith parameters k.nk i.rho (notePsi i.toOpening i.rho) commitment⟩ :=
  openInput_eq noteBlinder_onCurve nullifierGenerator_onCurve k i gd

end Orchard

end RecoveryJoinSplit
