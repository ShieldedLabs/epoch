//! Linear expressions over committed bits: the DAG a subcircuit's constraints read.

use crate::to_index;

/// A position in a subcircuit's list of expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExpressionId(pub(crate) u32);

impl ExpressionId {
    /// The expression at list index `index`.
    pub(crate) fn from_index(index: usize) -> Self {
        Self(u32::try_from(index).expect("an expression index fits in u32"))
    }

    /// This position as a list index.
    pub(crate) fn index(self) -> usize {
        to_index(self.0)
    }
}

/// A position in a subcircuit's list of committed vectors.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CommittedId(pub(crate) u32);

impl CommittedId {
    /// The committed vector at list index `index`.
    pub(crate) fn from_index(index: usize) -> Self {
        Self(u32::try_from(index).expect("a committed index fits in u32"))
    }

    /// This position as a list index: the committed vector's place in
    /// [`GateList::committed_widths`](super::GateList::committed_widths) and
    /// [`SlotWitness::values`](crate::witness::SlotWitness::values).
    pub fn index(self) -> usize {
        to_index(self.0)
    }
}

/// A vector of bits, each a GF(2)-linear function of the committed bits.
///
/// An expression only refers to earlier expressions, so one pass in order evaluates them
/// all. Bit 0 is the least significant bit when a vector is read as an integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expression {
    /// The bits of a committed vector.
    Committed(CommittedId),
    /// A constant.
    Constant(u64),
    /// The bitwise XOR of two expressions of the same width.
    Xor(ExpressionId, ExpressionId),
    /// Bit `i` is bit `(i + amount) mod width` of the input. The amount is below the width.
    RotateRight {
        /// The expression rotated.
        input: ExpressionId,
        /// The rotation.
        amount: u32,
    },
    /// Bit `i` is bit `i - amount` of the input, or zero when `i < amount`. The amount is
    /// below the width.
    ShiftLeft {
        /// The expression shifted.
        input: ExpressionId,
        /// The shift.
        amount: u32,
    },
    /// Every bit is the input's only bit. The input has width 1.
    Broadcast(ExpressionId),
    /// Bit `i` is bit `low + i` of the input. The range `low` to `low + width - 1` is inside
    /// the input.
    Slice {
        /// The expression read.
        input: ExpressionId,
        /// The first bit read.
        low: u32,
    },
}
