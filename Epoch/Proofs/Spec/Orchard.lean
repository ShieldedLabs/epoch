import Epoch.Proofs.Spec.Orchard.Generators0
import Epoch.Proofs.Spec.Orchard.Generators256
import Epoch.Proofs.Spec.Orchard.Generators512
import Epoch.Proofs.Spec.Orchard.Generators768

/-!
# Orchard's parameters are points of the curve, and its Sinsemilla hashes are defined

The facts about Orchard's parameters that the Recovery JoinSplit's soundness needs, each checked
by the kernel's evaluation of the literal data, with no compiled code:

* the four fixed points and the two Sinsemilla start points are points of the curve
  (`points_onCurve`);
* every Sinsemilla generator is a point of the curve (`sinsemilla_onCurve`), and each of the
  1024 is not the point at infinity (`sinsemilla_finite`);
* from each of the two start points, the two additions of a first digit are defined, for each of
  the 1024 digits (`qIvk_firstDefined`, `qNote_firstDefined`).

Each statement is in the form its use takes, so that a use is the theorem's name alone. A goal
about `parameters.sinsemilla m` at a variable `m` is one to keep from Lean's elaborator: reducing
it counts the 1024 literal generators, which passes the recursion limit. The proofs here rewrite
the generator to an affine point, or make it a variable, before they use such a goal.
-/

namespace RecoveryJoinSplit.Orchard

open Pallas

/-- Orchard's four fixed points and two Sinsemilla start points are points of the curve. -/
theorem points_onCurve :
    parameters.spendGenerator.onCurve ∧ parameters.nullifierGenerator.onCurve ∧
    parameters.ivkBlinder.onCurve ∧ parameters.noteBlinder.onCurve ∧
    parameters.qIvk.onCurve ∧ parameters.qNote.onCurve := by
  decide +kernel

/-- Sinsemilla has 1024 generators. -/
theorem generators_size : generators.size = 1024 := by decide +kernel

/-- Each of Sinsemilla's generators passes `generatorDefined`. -/
theorem generatorDefined_of_mem {pair : Nat × Nat} (h : pair ∈ generators) :
    generatorDefined pair = true := by
  have h0 := generatorDefined_from0
  have h1 := generatorDefined_from128
  have h2 := generatorDefined_from256
  have h3 := generatorDefined_from384
  have h4 := generatorDefined_from512
  have h5 := generatorDefined_from640
  have h6 := generatorDefined_from768
  have h7 := generatorDefined_from896
  have all : generators.toList.all generatorDefined = true := by
    simp only [List.all_append, Bool.and_eq_true] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [generators, List.all_append, Bool.and_eq_true, h0, h1, h2, h3, h4, h5, h6, h7,
      and_self]
  exact List.all_eq_true.mp all pair (Array.mem_toList_iff.mpr h)

/-- Each of Sinsemilla's 1024 generators is an affine point that passes `generatorDefined`. -/
theorem sinsemilla_generator {m : Nat} (h : m < 1024) :
    ∃ pair, parameters.sinsemilla m = affine pair ∧ generatorDefined pair = true := by
  have hm : m < generators.size := generators_size ▸ h
  refine ⟨generators[m], ?_, generatorDefined_of_mem (Array.getElem_mem hm)⟩
  simp only [parameters, Array.getElem?_eq_getElem hm]

/-- From 1024 on, Sinsemilla's generator is the point at infinity. -/
theorem sinsemilla_identity {m : Nat} (h : 1024 ≤ m) : parameters.sinsemilla m = .identity := by
  have hm : generators.size ≤ m := generators_size ▸ h
  simp only [parameters, Array.getElem?_eq_none hm]

/-- **Each of Sinsemilla's 1024 generators is a point of the curve, and not the point at
infinity.** -/
theorem sinsemilla_finite :
    ∀ m < 1024, (parameters.sinsemilla m).onCurve ∧ parameters.sinsemilla m ≠ .identity := by
  intro m h
  obtain ⟨pair, point, defined⟩ := sinsemilla_generator h
  simp only [generatorDefined, Bool.and_eq_true, decide_eq_true_eq] at defined
  rw [point]
  exact ⟨defined.1.1.1.1, Point.noConfusion⟩

/-- **From the start point of the viewing key's hash, the two additions of a first digit are
defined**, for each of the 1024 digits. -/
theorem qIvk_firstDefined : ∀ m < 1024,
    Sequential.distinctX parameters.qIvk (parameters.sinsemilla m) = true ∧
    Sequential.distinctX (parameters.qIvk.add (parameters.sinsemilla m))
      parameters.qIvk = true := by
  intro m h
  obtain ⟨pair, point, defined⟩ := sinsemilla_generator h
  simp only [generatorDefined, Bool.and_eq_true, decide_eq_true_eq] at defined
  rw [point]
  exact ⟨defined.1.1.1.2, defined.1.1.2⟩

/-- **From the start point of a note commitment's hash, the two additions of a first digit are
defined**, for each of the 1024 digits. -/
theorem qNote_firstDefined : ∀ m < 1024,
    Sequential.distinctX parameters.qNote (parameters.sinsemilla m) = true ∧
    Sequential.distinctX (parameters.qNote.add (parameters.sinsemilla m))
      parameters.qNote = true := by
  intro m h
  obtain ⟨pair, point, defined⟩ := sinsemilla_generator h
  simp only [generatorDefined, Bool.and_eq_true, decide_eq_true_eq] at defined
  rw [point]
  exact ⟨defined.1.2, defined.2⟩

/-- **Every Sinsemilla generator is a point of the curve**: the point at infinity from 1024
on. -/
theorem sinsemilla_onCurve : ∀ m, (parameters.sinsemilla m).onCurve := by
  intro m
  have low := sinsemilla_finite m
  have high := @sinsemilla_identity m
  generalize parameters.sinsemilla m = S at low high ⊢
  rcases Nat.lt_or_ge m 1024 with h | h
  · exact (low h).1
  · rw [high h]
    trivial

end RecoveryJoinSplit.Orchard
