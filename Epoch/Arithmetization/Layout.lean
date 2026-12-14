import Epoch.Arithmetization.IR

/-!
# Layout

Where one invocation of a chip puts its committed vectors and its AND constraints, as Rust's
`ChipLayout` (`crates/arithmetization/src/layout.rs`) computes it. Each block goes at the next
multiple of its width, in order; the invocation has the least power of two of columns, and of
rows, that holds them, and at least one 64-bit word of each.
-/

namespace Arithmetization

/-- The least `k` with `n ≤ 2 ^ k`: the size Rust gives `n` items, as
`n.next_power_of_two().trailing_zeros()`. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · rename_i h; exact Nat.le_trans h Nat.one_le_two_pow
  · have := @Nat.lt_log2_self (n - 1); omega

/-- The first multiple of `w` at or after `cursor`: where a block of width `w` goes. Rust rejects
width 0; such a block goes at the cursor. -/
def nextMultiple (cursor w : Nat) : Nat := if w = 0 then cursor else (cursor + w - 1) / w * w

/-- The first column of each block of widths `widths`, placed in order from `cursor`, each at
the next multiple of its width. -/
def placeBlocks : Nat → List Nat → List Nat
  | _, [] => []
  | cursor, w :: ws =>
    let column := nextMultiple cursor w
    column :: placeBlocks (column + w) ws

/-- An AND constraint with its first row: bit `i` is at row `row + i`. -/
structure PlacedConstraint extends AndConstraint where
  row : Nat

/-- The constraints placed in order from row `cursor`, each at the next multiple of its width. -/
def placeConstraints : Nat → List AndConstraint → List PlacedConstraint
  | _, [] => []
  | cursor, c :: cs =>
    let row := nextMultiple cursor c.width
    { c with row } :: placeConstraints (row + c.width) cs

/-- The first column of each committed vector of `chip`. -/
def Chip.columns (chip : Chip) : List Nat := placeBlocks 0 chip.committedWidths

/-- The AND constraints of `chip`, placed. -/
def Chip.placedConstraints (chip : Chip) : List PlacedConstraint :=
  placeConstraints 0 chip.andConstraints

/-- The constraints' rows come in order from `cursor`, without overlapping, and end by
`bound`. -/
def rowsFitFrom (bound : Nat) : Nat → List PlacedConstraint → Bool
  | _, [] => true
  | cursor, c :: cs =>
    cursor ≤ c.row && c.row + c.width ≤ bound && rowsFitFrom bound (c.row + c.width) cs

/-- Where the last of the blocks of widths `widths` ends, placed in order from `cursor`. -/
def blocksEnd : Nat → List Nat → Nat
  | cursor, [] => cursor
  | cursor, w :: ws => blocksEnd (nextMultiple cursor w + w) ws

/-- log2 of the size of an invocation whose blocks end at `cursor`: the least power of two at
or above it, and at least one word, as Rust's `place` returns. -/
def layoutBits (cursor : Nat) : Nat := max 6 (ceilLog2 cursor)

/-- log2 of the columns of one invocation of `chip`. -/
def Chip.columnBits (chip : Chip) : Nat := layoutBits (blocksEnd 0 chip.committedWidths)

/-- log2 of the rows of one invocation of `chip`. -/
def Chip.rowBits (chip : Chip) : Nat :=
  layoutBits (blocksEnd 0 (chip.andConstraints.map (·.width)))

/-- The AND constraints of `chip` fit its rows, in order and without overlapping. Layout makes it
so; the kernel checks it once per chip, in one linear pass, rather than a proof showing it. -/
def Chip.RowsFit (chip : Chip) : Bool :=
  rowsFitFrom (2 ^ chip.rowBits) 0 chip.placedConstraints

end Arithmetization
