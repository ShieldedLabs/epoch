import Epoch.Arithmetization.IR

/-!
# Typed chips

A chip a circuit program calls, with its interface: its inputs and outputs in segments of one
width, checked once by the kernel. This module needs only the chip IR, so that a chip's kernel
check (`TypedChip.checks`) is not redone when the circuit builder or the log model changes.
-/

namespace Arithmetization

/-- The width of committed vector `id` of `chip`. -/
def Chip.committedWidth (chip : Chip) (id : Nat) : Nat := chip.committedWidths.getD id 0

/-! ## Interfaces

A chip's interface lists its inputs and outputs in segments of one width; a program's call
passes values of those widths, and gets values back. -/

/-- A run of a chip's inputs or outputs of one width: their committed vectors, in order. -/
structure Segment where
  /-- The width of every vector in the segment. -/
  width : Nat
  /-- The number of vectors in the segment. -/
  count : Nat
  /-- The committed vectors of the segment, in order. -/
  ids   : Vector Nat count
  deriving DecidableEq

/-- A chip's interface: its inputs and its outputs, in declaration order, in segments. -/
structure Interface where
  /-- The chip's inputs, in declaration order. -/
  inputs  : List Segment
  /-- The chip's outputs, in declaration order. -/
  outputs : List Segment
  deriving DecidableEq

/-- The pairs of committed vector and width that segments list, in order. -/
def Segment.flatten (segments : List Segment) : List (Nat × Nat) :=
  segments.flatMap fun g => g.ids.toList.map (·, g.width)

/-- `I` is `chip`'s interface: its inputs and outputs, with their widths, in order. A
`TypedChip` checks this once, in the kernel. -/
def Interface.Of (I : Interface) (chip : Chip) : Prop :=
  chip.inputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.inputs ∧
  chip.outputs.map (fun n => (n.id, chip.committedWidth n.id)) = Segment.flatten I.outputs

instance (I : Interface) (chip : Chip) : Decidable (I.Of chip) := by
  unfold Interface.Of; infer_instance

/-- A chip a program can call: the chip, its name, and its interface, with the kernel's check
that the interface is the chip's, that the chip is well formed, and that every vector of it is at
most 64 bits, which a copy constraint can hold. -/
structure TypedChip where
  /-- The chip's name, which labels its region. -/
  name      : String
  /-- The chip a call invokes. -/
  chip      : Chip
  /-- The chip's inputs and outputs, in segments. -/
  interface : Interface
  /-- The kernel's check that the interface is the chip's, that the chip is well formed, and that
  its vectors are at most 64 bits. -/
  checks    : interface.Of chip ∧ chip.WellFormed = true ∧
    chip.committedWidths.all (· ≤ 64) ∧ chip.expressions.all (·.width ≤ 64)

end Arithmetization
