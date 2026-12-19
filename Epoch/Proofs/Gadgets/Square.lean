import Epoch.Gadgets.Square
import Epoch.Proofs.Gadgets.Chord
import Epoch.Proofs.Gadgets.FieldValue

/-!
# The field square chip, proved

`assertSquare_spec`: the square is the value's square modulo the prime.
-/

namespace Gadgets.Square

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The field square chip's program.** Its inputs satisfy `a * a = p * q + r` and `r < p`. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ a q r : Limbs,
      a.Named "a" F v ∧ q.Named "q" F v ∧ r.Named "r" F v ∧
        a.value F v * a.value F v = prime * q.value F v + r.value F v ∧
        r.value F v < prime) := by
  unfold program inputs checks squareResidueInputs
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "a") wf fun a s wf => ?_
  refine ChipSpec.step (limbs_spec "q") wf fun q s wf => ?_
  refine ChipSpec.step (limbs_spec "r") wf fun r s wf => ?_
  refine Logic.step (squareInputs_spec "a" "q" "r" pairWidths) wf trivial
    fun residues s wf _ hwidths => ?_
  exact ChipSpec.last (checkSquare_spec a q r residues hwidths) wf
    fun _ F v ha hq hr _ hsquare => ⟨a, q, r, ha, hq, hr, hsquare⟩

theorem squareChip_sound : squareChip.Sound = true := square.sound.2.1

/-- **Soundness of the field square chip.** If its constraints hold on committed vectors `v`,
the values in its inputs satisfy `a * a = p * q + r` and `r < p`. -/
theorem square_sound (v : Nat → Bits) (h : squareChip.Holds v) :
    chipValue v squareChip.input "a" * chipValue v squareChip.input "a" =
        prime * chipValue v squareChip.input "q" + chipValue v squareChip.input "r" ∧
      chipValue v squareChip.input "r" < prime := by
  obtain ⟨-, F, hF, a, q, r, ha, hq, hr, hsquare⟩ :=
    program_spec.holds_declared squareChip_eq.symm squareChip_sound v h
  have hsound := squareChip_sound
  rw [ha.value hF hsound, hq.value hF hsound, hr.value hF hsound] at hsquare
  exact hsquare

/-- **The field square, in a circuit program.** `assertSquare a r` makes `r` the square of `a`
modulo the prime. -/
theorem assertSquare_spec (a r : FieldValue) :
    Spec (assertSquare a r) (fun _ env => r.value env = a.value env * a.value env % prime) := by
  unfold assertSquare
  refine Spec.seq (Spec.true _) fun q => ?_
  refine Spec.seq (Spec.true _) fun residues => ?_
  refine Spec.seq (callTyped_spec square _) fun _ => Spec.pure
    fun env ⟨k, _, hholds, hinputs⟩ _ _ => ?_
  obtain ⟨ha, hat, hq, hqt, hr, hrt, -⟩ := inputsAre_join _ _ hinputs
  obtain ⟨hsquare, hbelow⟩ := square_sound (fun id => env (.call k id)) hholds
  rw [chipValue_of_values a ha hat, chipValue_of_values q hq hqt,
    chipValue_of_values r hr hrt] at hsquare
  rw [chipValue_of_values r hr hrt] at hbelow
  exact remainder_eq hsquare hbelow

end Gadgets.Square
