import Epoch.Gadgets.MaskedPair
import Epoch.Proofs.Gadgets.TableAddition

/-!
# The masked pair chip, proved

`maskedPair_spec`: the result's coordinates are those the mask's two bits name, of the two
points, their sum, or zero.
-/

namespace Gadgets.MaskedPair

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord
  Gadgets.ChordAddition

/-- What two bits name, of two values, a third for both, and zero. -/
def picked (a c : Bool) (first second both : Nat) : Nat :=
  if c then (if a then both else second) else (if a then first else 0)

theorem pick_spec (a c : Vec 1) (first second both : Limbs) :
    ChipSpec (pick a c first second both) (fun r F v => r.value F v =
      picked (F.val v a.expr 0) (F.val v c.expr 0) (first.value F v) (second.value F v)
        (both.value F v)) := by
  unfold pick
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (select_spec a both second) wf fun pair s wf => ?_
  refine ChipSpec.step (keepWhere_spec a first) wf fun only s wf => ?_
  refine ChipSpec.last (select_spec c pair only) wf fun r F v hpair honly hr => ?_
  dsimp only at hpair honly hr
  rw [hr, hpair, honly]
  rfl

/-- **The masked pair chip's program.** What it gives out is what its two bits name. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ (a c : Vec 1) (fx fy sx sy bx b_y x y : Limbs),
      F.Input v "a" a ∧ F.Input v "c" c ∧ fx.Named "first_x" F v ∧ fy.Named "first_y" F v ∧
        sx.Named "second_x" F v ∧ sy.Named "second_y" F v ∧ bx.Named "both_x" F v ∧
        b_y.Named "both_y" F v ∧ x.NamedOutput "x" F v ∧ y.NamedOutput "y" F v ∧
        x.value F v = picked (F.val v a.expr 0) (F.val v c.expr 0) (fx.value F v)
          (sx.value F v) (bx.value F v) ∧
        y.value F v = picked (F.val v a.expr 0) (F.val v c.expr 0) (fy.value F v)
          (sy.value F v) (b_y.value F v)) := by
  unfold program inputs checks
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (input_spec "a" 1) wf fun a s wf => ?_
  refine ChipSpec.step (input_spec "c" 1) wf fun c s wf => ?_
  refine ChipSpec.step (limbs_spec "first_x") wf fun fx s wf => ?_
  refine ChipSpec.step (limbs_spec "first_y") wf fun fy s wf => ?_
  refine ChipSpec.step (limbs_spec "second_x") wf fun sx s wf => ?_
  refine ChipSpec.step (limbs_spec "second_y") wf fun sy s wf => ?_
  refine ChipSpec.step (limbs_spec "both_x") wf fun bx s wf => ?_
  refine ChipSpec.step (limbs_spec "both_y") wf fun b_y s wf => ?_
  refine ChipSpec.step (pick_spec a c fx sx bx) wf fun x s wf => ?_
  refine ChipSpec.step (pick_spec a c fy sy b_y) wf fun y s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "x" x) wf fun _ s wf => ?_
  refine ChipSpec.last (Limbs.output_spec "y" y) wf
    fun _ F v ha hc hfx hfy hsx hsy hbx hby hx hy ox oy => ?_
  exact ⟨a, c, fx, fy, sx, sy, bx, b_y, x, y, ha, hc, hfx, hfy, hsx, hsy, hbx, hby, ox, oy, hx,
    hy⟩

theorem pairChip_sound : pairChip.Sound = true := pair.sound.2.1

/-- **Soundness of the masked pair chip.** If its constraints hold on committed vectors `v`, what
it gives out is what its two bits name. -/
theorem pair_sound (v : Nat → Bits) (h : pairChip.Holds v) :
    chipValue v pairChip.output "x" =
        picked (v (pairChip.input "a") 0) (v (pairChip.input "c") 0)
          (chipValue v pairChip.input "first_x") (chipValue v pairChip.input "second_x")
          (chipValue v pairChip.input "both_x") ∧
      chipValue v pairChip.output "y" =
        picked (v (pairChip.input "a") 0) (v (pairChip.input "c") 0)
          (chipValue v pairChip.input "first_y") (chipValue v pairChip.input "second_y")
          (chipValue v pairChip.input "both_y") := by
  obtain ⟨-, F, hF, a, c, fx, fy, sx, sy, bx, b_y, x, y, ha, hc, hfx, hfy, hsx, hsy, hbx, hby, ox,
    oy, hx, hy⟩ := program_spec.holds_declared pairChip_eq.symm pairChip_sound v h
  have hsound := pairChip_sound
  rw [ha.val_eq (hF ▸ hsound), hc.val_eq (hF ▸ hsound), hF, hfx.value hF hsound, hsx.value hF hsound,
    hbx.value hF hsound, ox.value hF hsound] at hx
  rw [ha.val_eq (hF ▸ hsound), hc.val_eq (hF ▸ hsound), hF, hfy.value hF hsound, hsy.value hF hsound,
    hby.value hF hsound, oy.value hF hsound] at hy
  exact ⟨hx, hy⟩

/-- **The masked pair, in a circuit program.** The result's coordinates are what the two bits
name. -/
theorem maskedPair_spec (a c : Value 1) (first second both : PointValue) :
    Spec (maskedPair a c first second both) (fun r env =>
      r.x.value env = picked (a.term.eval env 0) (c.term.eval env 0) (first.x.value env)
          (second.x.value env) (both.x.value env) ∧
        r.y.value env = picked (a.term.eval env 0) (c.term.eval env 0)
          (first.y.value env) (second.y.value env) (both.y.value env)) := by
  unfold maskedPair
  dsimp only
  refine Spec.seq (callTyped_spec pair _) fun outs => ?_
  obtain ⟨xLow, xTop, yLow, yTop, ⟨⟩⟩ := outs
  dsimp only
  refine Spec.pure fun env ⟨k, houts, hholds, hinputs⟩ => ?_
  obtain ⟨ha, hc, hfx, hfxt, hfy, hfyt, hsx, hsxt, hsy, hsyt, hbx, hbxt, hby, hbyt, -⟩ := hinputs
  obtain ⟨hx, hy⟩ := pair_sound (fun id => env (.call k id)) hholds
  obtain ⟨ex, ey⟩ := TableAddition.pointOutputs_of_call pairChip.output env k
    (xLow, xTop, yLow, yTop, ()) houts
  rw [chipValue_of_values first.x hfx hfxt, chipValue_of_values second.x hsx hsxt,
    chipValue_of_values both.x hbx hbxt, ex] at hx
  rw [chipValue_of_values first.y hfy hfyt, chipValue_of_values second.y hsy hsyt,
    chipValue_of_values both.y hby hbyt, ey] at hy
  have h0 : env (.call k (pairChip.input "a")) 0 = a.term.eval env 0 := ha 0 0 (by decide)
  have h1 : env (.call k (pairChip.input "c")) 0 = c.term.eval env 0 := hc 0 0 (by decide)
  rw [h0, h1] at hx hy
  exact ⟨hx, hy⟩

end Gadgets.MaskedPair
