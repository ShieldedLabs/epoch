import Epoch.Arithmetization.Builder

/-!
# Reading a table of points

A chip that gives entry `digit` of a public table of 1024 entries of 510 bits, for a ten-bit
`digit`: a point's two coordinates, in the limbs the field chips take. The table is in the
chip's constraints, not in its witness: the chip commits one bit for each entry, set for the
entry `digit` names, and each bit of the result is the XOR of those bits for the entries that
have it set (`linear`). So a table costs 1024 ANDs whatever it holds, and its entries appear
only as the masks of a linear map.

The bits that name an entry are made from two halves of the digit: the 32 bits for its low
five bits, the 32 for its high five, and one AND for each pair.
-/

namespace Gadgets.Lookup

open Arithmetization Arithmetization.Builder

/-- The number whose bit `i` is `p i`, for `i < n`. -/
def maskOf (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => maskOf p n + (if p n then 2 ^ n else 0)

/-- The indicators of bits `low` to `low + n - 1` of `digit`: `2^n` bits, bit `m` set exactly
when those bits hold `m`. From two bits on, each indicator is one committed bit. -/
def indicators {w : Nat} (digit : Vec w) (low : Nat) : (n : Nat) → BuilderM (Vec (2 ^ n))
  | 0 => constant 1 1
  | 1 => do
    let bit ← slice digit low 1
    xor (← place (← xor bit (← constant 1 1)) 0 2) (← place bit 1 2)
  | n + 2 => do
    let level ← indicators digit low (n + 1)
    let spread ← broadcast (← slice digit (low + n + 1) 1) (2 ^ (n + 1))
    let clear ← and level (← xor spread (← constant (2 ^ (n + 1)) (2 ^ 2 ^ (n + 1) - 1)))
    let set ← and level spread
    xor (← place clear 0 (2 ^ (n + 2))) (← place set (2 ^ (n + 1)) (2 ^ (n + 2)))

/-- The indicators of a ten-bit digit, 32 at a time: vector `h` has bit `l` set exactly when
the digit is `32 * h + l`. Each is one committed bit, the AND of an indicator of the digit's high
five bits and one of its low five. -/
def flags (digit : Vec 10) : BuilderM (Vector (Vec 32) 32) := do
  let low ← indicators digit 0 5
  let high ← indicators digit 5 5
  Vector.ofFnM fun h : Fin 32 => do and (← broadcast (← slice high h.val 1) 32) low

/-- The masks that read bits `offset` onward of the entries `32 * h` to `32 * h + 31` from
their flags: mask `i` has bit `l` set when entry `32 * h + l` has bit `offset + i` set. -/
def masks (entry : Nat → Nat) (h offset width : Nat) : List Nat :=
  (List.range width).map fun i => maskOf (fun l => (entry (32 * h + l)).testBit (offset + i)) 32

/-- Bits `offset` to `offset + width - 1` of the entry the first `32 * n` flags name, or zero
if they name none: for each vector of flags, the XOR of its flags for the entries that have the
bit set. -/
def entryFrom (entry : Nat → Nat) (flags : Vector (Vec 32) 32) (offset width : Nat) :
    (n : Nat) → n ≤ 32 → BuilderM (Vec width)
  | 0, _ => constant width 0
  | n + 1, h => do
    let word ← entryFrom entry flags offset width n (Nat.le_of_succ_le h)
    xor word (← linear flags[n] (masks entry n offset width) width)

/-- Bits `offset` to `offset + width - 1` of the entry the flags name. -/
def entryBits (entry : Nat → Nat) (flags : Vector (Vec 32) 32) (offset width : Nat) :
    BuilderM (Vec width) :=
  entryFrom entry flags offset width 32 (Nat.le_refl 32)

/-- The limbs of a coordinate, as (name, offset in a coordinate, width). -/
def limbPlaces : List (String × Nat × Nat) :=
  [("0", 0, 64), ("1", 64, 64), ("2", 128, 64), ("3", 192, 63)]

/-- The chip's input: the ten-bit digit. -/
def inputs : BuilderM (Vec 10) := input "digit" 10

/-- The entry `digit` names, as outputs: `x0` to `x3`, its low 255 bits, and `y0` to `y3`, the
next 255. -/
def outputs (entry : Nat → Nat) (digit : Vec 10) : BuilderM Unit := do
  let flags ← flags digit
  [("x", 0), ("y", 255)].forM fun (coordinate, start) =>
    limbPlaces.forM fun (limb, offset, width) => do
      output (coordinate ++ limb) (← entryBits entry flags (start + offset) width)

/-- The chip that reads the table `entry`. It is irreducible, so that elaboration never
evaluates it; `tableChip_eq` unfolds it. -/
@[irreducible] def tableChip (entry : Nat → Nat) : Chip := build inputs (outputs entry)

theorem tableChip_eq (entry : Nat → Nat) : tableChip entry = build inputs (outputs entry) := by
  unfold tableChip; rfl

/-- What the declaration of the input alone builds. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The segments of a coordinate's four limbs, `name0` to `name3`, with `id` finding each. -/
def limbSegments (id : String → Nat) (name : String) : List Segment :=
  [⟨64, 3, #v[id (name ++ "0"), id (name ++ "1"), id (name ++ "2")]⟩, ⟨63, 1, #v[id (name ++ "3")]⟩]

/-- The chip's interface, with `input` and `output` finding its vectors by name: the digit; and
the entry's two coordinates, each in three limbs of 64 bits and one of 63. -/
def interface (input output : String → Nat) : Interface where
  inputs := [⟨10, 1, #v[input "digit"]⟩]
  outputs := limbSegments output "x" ++ limbSegments output "y"

/-- What soundness rests on, of what the declaration of the input alone builds. The kernel runs
the declaration, of one input, and no table. -/
theorem declaredSoundChecks :
    (interface declaredChip.input fun _ => 0).InputsOf declaredChip ∧
      declaredChip.Sound = true ∧ declaredChip.committedWidths.all (· ≤ 64) = true := by
  decide +kernel

/-- What soundness rests on, of the chip of any table: from the declaration's (`build_sound`). -/
theorem soundChecks (entry : Nat → Nat) :
    (interface (tableChip entry).input (tableChip entry).output).InputsOf (tableChip entry) ∧
      (tableChip entry).Sound = true ∧
      (tableChip entry).committedWidths.all (· ≤ 64) = true := by
  have h := build_sound (I := interface declaredChip.input fun _ => 0) (body := outputs entry)
    declaredSoundChecks
  have hinput : (tableChip entry).input = declaredChip.input := by
    rw [tableChip_eq]; exact build_input inputs (outputs entry)
  rw [← tableChip_eq] at h
  refine ⟨?_, h.2⟩
  have hsame : (interface (tableChip entry).input (tableChip entry).output).inputs =
      (interface declaredChip.input fun _ => 0).inputs := by
    show [(⟨10, 1, #v[(tableChip entry).input "digit"]⟩ : Segment)] = _
    rw [hinput]; rfl
  unfold Interface.InputsOf
  rw [hsame]
  exact h.1

/-- The chip that reads the table `entry`, with its interface. -/
def table (name : String) (entry : Nat → Nat) : TypedChip where
  name := name
  chip := tableChip entry
  interface := interface (tableChip entry).input (tableChip entry).output
  sound := soundChecks entry

end Gadgets.Lookup
