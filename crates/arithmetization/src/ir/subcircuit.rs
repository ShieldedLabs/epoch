//! Gate lists and subcircuits: the unit that a chiplet stamps into its slots.

use super::expression::{CommittedId, Expression, ExpressionId};

/// The constraints of one slot, at word level: committed vectors, linear expressions over
/// them, and the rows that tie them together.
///
/// [`SubcircuitBuilder`](super::SubcircuitBuilder) builds only gate lists where:
///
/// - The `k`-th [`Expression::Committed`] reads committed vector `k`, and every committed
///   vector is read that way.
/// - Every expression only refers to earlier expressions.
/// - Widths are valid, and agree where they must: the operands of an XOR, the input of a
///   rotation or shift, and the three sides of an AND constraint. A broadcast reads a
///   width-1 expression. Rotation and shift amounts are below the width, constants fit
///   it, and a slice lies inside its input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GateList {
    pub(crate) expressions: Vec<ExpressionEntry>,
    pub(crate) committed_widths: Vec<u32>,
    pub(crate) and_constraints: Vec<AndConstraint>,
}

/// An expression with its width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ExpressionEntry {
    pub(crate) expression: Expression,
    pub(crate) width: u32,
}

/// R1CS rows over GF(2): for each bit position `i`, `a[i] * b[i] = c[i]`.
///
/// The three sides have the same width, which is the number of rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AndConstraint {
    /// The A side.
    pub a: ExpressionId,
    /// The B side.
    pub b: ExpressionId,
    /// The C side.
    pub c: ExpressionId,
}

/// The size of one slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubcircuitCost {
    /// Committed bits, including the inputs.
    pub committed_bits: u64,
    /// R1CS rows, one per bit of each AND constraint.
    pub and_rows: u64,
}

impl GateList {
    /// The width of the committed vector at `id`.
    ///
    /// # Panics
    ///
    /// Panics if `id` is not a committed vector of this gate list.
    pub fn committed_width(&self, id: CommittedId) -> u32 {
        self.committed_widths[id.index()]
    }

    /// Every expression with its width, in evaluation order.
    pub(crate) fn expressions(&self) -> impl Iterator<Item = (Expression, u32)> + '_ {
        self.expressions
            .iter()
            .map(|entry| (entry.expression, entry.width))
    }

    /// The width of every committed vector, in order.
    pub fn committed_widths(&self) -> &[u32] {
        &self.committed_widths
    }

    /// The AND constraints, in program order.
    pub fn and_constraints(&self) -> &[AndConstraint] {
        &self.and_constraints
    }

    /// The size of one slot.
    pub fn cost(&self) -> SubcircuitCost {
        let width = |id: ExpressionId| u64::from(self.expressions[id.index()].width);
        SubcircuitCost {
            committed_bits: self.committed_widths.iter().copied().map(u64::from).sum(),
            and_rows: self
                .and_constraints
                .iter()
                .map(|constraint| width(constraint.a))
                .sum(),
        }
    }
}

/// How witness generation computes a committed vector.
///
/// This is not a constraint. The constraints are the AND constraints alone, and a committed
/// vector is only as constrained as they make it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WitnessSource {
    /// Supplied from outside the subcircuit, by a copy constraint or the caller.
    Input,
    /// The bitwise AND of two expressions. See
    /// [`SubcircuitBuilder::and`](super::SubcircuitBuilder::and).
    And {
        /// The first operand.
        x: ExpressionId,
        /// The second operand.
        y: ExpressionId,
    },
    /// The carry out of the top bit position when adding two expressions as integers, with a
    /// carry in: one bit. See
    /// [`SubcircuitBuilder::wrapping_add_limbs`](super::SubcircuitBuilder::wrapping_add_limbs).
    CarryOut {
        /// The first summand.
        x: ExpressionId,
        /// The second summand.
        y: ExpressionId,
        /// A one-bit expression, the carry into position 0, which is otherwise 0.
        carry_in: Option<ExpressionId>,
    },
    /// The value of an expression, stored so that a copy constraint can read it.
    Expression(ExpressionId),
    /// The sum of two expressions as integers, plus a carry in, modulo `2^width`, XORed
    /// with a mask if there is one. See
    /// [`SubcircuitBuilder::wrapping_add`](super::SubcircuitBuilder::wrapping_add),
    /// [`SubcircuitBuilder::wrapping_add_xor`](super::SubcircuitBuilder::wrapping_add_xor)
    /// and [`SubcircuitBuilder::wrapping_add_limbs`](super::SubcircuitBuilder::wrapping_add_limbs).
    Sum {
        /// The first summand.
        x: ExpressionId,
        /// The second summand.
        y: ExpressionId,
        /// The mask.
        mask: Option<ExpressionId>,
        /// A one-bit expression, the carry into position 0, which is otherwise 0.
        carry_in: Option<ExpressionId>,
    },
}

/// A committed vector with a name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedVector {
    /// The name, distinct among the subcircuit's inputs and outputs.
    pub name: String,
    /// The vector.
    pub committed: CommittedId,
}

/// A gate list, with what the prover and the circuit writer need besides.
///
/// Built by [`SubcircuitBuilder`](super::SubcircuitBuilder). Each witness source only refers
/// to expressions before its committed vector's own, so evaluating the expressions in order
/// can compute each committed vector when it is reached. Input and output names are
/// distinct.
#[derive(Clone, Debug)]
pub struct Subcircuit {
    pub(crate) gates: GateList,
    pub(crate) witness_sources: Vec<WitnessSource>,
    pub(crate) inputs: Vec<NamedVector>,
    pub(crate) outputs: Vec<NamedVector>,
}

impl Subcircuit {
    /// The gate list.
    pub fn gates(&self) -> &GateList {
        &self.gates
    }

    /// The inputs, in declaration order.
    pub fn inputs(&self) -> &[NamedVector] {
        &self.inputs
    }

    /// The outputs, in declaration order.
    pub fn outputs(&self) -> &[NamedVector] {
        &self.outputs
    }

    /// The size of one slot.
    pub fn cost(&self) -> SubcircuitCost {
        self.gates.cost()
    }

    /// Whether an input or output is named `name`.
    pub(crate) fn has_name(&self, name: &str) -> bool {
        self.inputs
            .iter()
            .chain(&self.outputs)
            .any(|named| named.name == name)
    }
}
