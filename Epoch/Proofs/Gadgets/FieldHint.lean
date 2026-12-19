import Epoch.Gadgets.FieldHint
import Epoch.Proofs.Gadgets.FieldProduct

/-!
# Hinted field values are free

The rows say nothing of a hinted vector, as of an input: each operation's specification is
`True`, and a residue pair's width is the run's.
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

theorem hintLimbs_spec (op : HintOp) (arguments : List Limbs) :
    ChipSpec (hintLimbs op arguments) (fun _ _ _ => True) := by
  unfold hintLimbs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (hint_spec _ _ _ _) wf fun limb0 s wf => ?_
  refine ChipSpec.step (hint_spec _ _ _ _) wf fun limb1 s wf => ?_
  refine ChipSpec.step (hint_spec _ _ _ _) wf fun limb2 s wf => ?_
  refine ChipSpec.step (hint_spec _ _ _ _) wf fun limb3 s wf => ?_
  exact ChipSpec.done wf fun _ _ _ _ _ _ => trivial

theorem residueHints_spec (x : Limbs) (j : Nat) :
    ChipSpec (residueHints x j) (fun _ _ _ => True) := by
  unfold residueHints
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (hint_spec _ _ _ _) wf fun fold s wf => ?_
  refine ChipSpec.step (hint_spec _ _ _ _) wf fun cyclic s wf => ?_
  refine ChipSpec.step (hint_spec _ _ _ _) wf fun negacyclic s wf => ?_
  exact ChipSpec.done wf fun _ _ _ _ _ => trivial

theorem squarePairHints_spec (a q r : Limbs) (j : Nat) :
    chipLogic.Spec (fun _ => True) (squarePairHints a q r j) (fun _ pair _ => pair.width = j)
      (fun _ _ _ => True) := by
  unfold squarePairHints
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (residueHints_spec a j) wf fun ra s wf => ?_
  refine ChipSpec.step (residueHints_spec q j) wf fun rq s wf => ?_
  refine ChipSpec.step (residueHints_spec r j) wf fun rr s wf => ?_
  exact Logic.done wf rfl fun _ _ _ _ _ _ _ => trivial

/-- A square's hinted residues of a list of widths are of those widths, in order. -/
theorem squareHints_spec (a q r : Limbs) : ∀ widths : List Nat,
    chipLogic.Spec (fun _ => True) (widths.mapM (squarePairHints a q r))
      (fun _ pairs _ => pairs.map (·.width) = widths) (fun _ _ _ => True)
  | [] => by
    rw [List.mapM_nil]
    exact Logic.Spec.intro fun s wf _ => Logic.done wf rfl fun _ _ _ _ => trivial
  | j :: widths => by
    rw [List.mapM_cons]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine Logic.step (squarePairHints_spec a q r j) wf trivial fun pair s wf _ hpair => ?_
    refine Logic.step (squareHints_spec a q r widths) wf trivial fun pairs s wf _ hpairs => ?_
    exact Logic.done wf (by rw [List.map_cons, hpair, hpairs]) fun _ _ _ _ _ _ => trivial

/-- The prime times `2^255` is one modulo the modulus of the hint of three top bits: what makes
the hint's remainder the top bits. -/
theorem topsModulus_spec : prime * 2 ^ 255 % topsModulus = 1 := by decide

theorem topsArgument_spec (factor : Nat ⊕ Limbs) :
    ChipSpec (topsArgument factor) (fun _ _ _ => True) := by
  cases factor with
  | inl n =>
    unfold topsArgument
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (constant_spec 64 n) wf fun limb s wf => ?_
    exact ChipSpec.done wf fun _ _ _ => trivial
  | inr x =>
    unfold topsArgument
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun _ _ => trivial

theorem topsArguments_spec : ∀ factors : List (Nat ⊕ Limbs),
    ChipSpec (factors.mapM topsArgument) (fun _ _ _ => True)
  | [] => by
    rw [List.mapM_nil]
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun _ _ => trivial
  | factor :: factors => by
    rw [List.mapM_cons]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (topsArgument_spec factor) wf fun argument s wf => ?_
    refine ChipSpec.step (topsArguments_spec factors) wf fun arguments s wf => ?_
    exact ChipSpec.done wf fun _ _ _ _ => trivial

theorem topsHint_spec (factors : List (Nat ⊕ Limbs)) :
    ChipSpec (topsHint factors) (fun _ _ _ => True) := by
  unfold topsHint
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (topsArguments_spec factors) wf fun arguments s wf => ?_
  exact ChipSpec.last (hint_spec _ _ _ _) wf fun _ _ _ _ _ => trivial

