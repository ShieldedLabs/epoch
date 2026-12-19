import Epoch.Arithmetization.IR

/-!
# Typed chips

A chip a circuit program calls, with its interface: its inputs and outputs in segments of one
width. This module needs only the chip IR, so that a chip's kernel check (`ChipChecks`) is not
redone when the circuit builder or the log model changes.
-/

namespace Arithmetization

/-- The width of committed vector `id` of `chip`. -/
def Chip.committedWidth (chip : Chip) (id : Nat) : Nat := chip.committedWidths.getD id 0

/-! ## Interfaces

A chip's interface lists its inputs and outputs in segments of one width; a program's call
passes values of those widths, and gets values back. -/

/-- A run of a chip's inputs or outputs of one width: their committed vectors, in order. -/
structure Segment where
  width : Nat
  count : Nat
  ids   : Vector Nat count
  deriving DecidableEq

/-- A chip's interface: its inputs and its outputs, in declaration order, in segments. -/
structure Interface where
  inputs  : List Segment
  outputs : List Segment
  deriving DecidableEq

/-- The pairs of committed vector and width that segments list, in order. -/
def Segment.flatten (segments : List Segment) : List (Nat × Nat) :=
  segments.flatMap fun g => g.ids.toList.map (·, g.width)

/-- `I`'s inputs are `chip`'s, with their widths, in order: what a call binds, input by
input. -/
def Interface.InputsOf (I : Interface) (chip : Chip) : Prop :=
  chip.inputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.inputs

/-- `I` is `chip`'s interface: its inputs and outputs, with their widths, in order. -/
def Interface.Of (I : Interface) (chip : Chip) : Prop :=
  I.InputsOf chip ∧
  chip.outputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.outputs

instance (I : Interface) (chip : Chip) : Decidable (I.InputsOf chip) := by
  unfold Interface.InputsOf; infer_instance

instance (I : Interface) (chip : Chip) : Decidable (I.Of chip) := by
  unfold Interface.Of; infer_instance

/-- Every check of a chip with interface `I`, which evaluating the chip decides at once: `I` is
its interface, it is well formed, and every vector of it is at most 64 bits, which a copy
constraint can hold. Soundness rests on part of this (`TypedChip.sound`); completeness takes the
chip's well-formedness as a hypothesis. -/
def ChipChecks (I : Interface) (chip : Chip) : Prop :=
  I.Of chip ∧ chip.WellFormed = true ∧
    chip.committedWidths.all (· ≤ 64) ∧ chip.expressions.all (·.width ≤ 64)

instance (I : Interface) (chip : Chip) : Decidable (ChipChecks I chip) := by
  unfold ChipChecks; infer_instance

theorem ChipChecks.wellFormed {I : Interface} {chip : Chip} (h : ChipChecks I chip) :
    chip.WellFormed = true := h.2.1

/-- The checks soundness rests on, from all of them. -/
theorem ChipChecks.sound {I : Interface} {chip : Chip} (h : ChipChecks I chip) :
    I.InputsOf chip ∧ chip.Sound = true ∧ chip.committedWidths.all (· ≤ 64) = true :=
  ⟨h.1.1, Chip.WellFormed.sound h.2.1, h.2.2.1⟩

/-- A chip a program can call: the chip, its name, and its interface, with what soundness rests
on: the interface's inputs are the chip's, the chip is sound, and every committed vector of it is
at most 64 bits, which a copy constraint can hold. -/
structure TypedChip where
  name      : String
  chip      : Chip
  interface : Interface
  sound     : interface.InputsOf chip ∧ chip.Sound = true ∧
    chip.committedWidths.all (· ≤ 64) = true

end Arithmetization
