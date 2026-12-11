//! Records a chip as a straight-line program over vectors of bits.

use crate::builder_id::BuilderId;

use super::chip::{AndConstraint, Chip, ExpressionEntry, GateList, NamedVector, WitnessSource};
use super::expression::{CommittedId, Expression, ExpressionId};

/// The widest vector the IR allows: one machine word, and one packed element of the
/// witness.
pub const MAX_WIDTH: u32 = 64;

/// The name of element `index` of an array of inputs or outputs named `name`: `name_index`.
/// Declaring a chip's array ports and binding them in a call both use it, so the two agree.
pub(crate) fn indexed_name(name: &str, index: usize) -> String {
    format!("{name}_{index}")
}

/// Whether a vector can have `width` bits: a power of two, at most [`MAX_WIDTH`].
///
/// Layout aligns each vector to its width, so a vector fills a whole aligned block and never
/// crosses a 64-bit word.
pub fn is_valid_width(width: u32) -> bool {
    width.is_power_of_two() && width <= MAX_WIDTH
}

/// Whether `value` fits in `width` bits.
pub(crate) fn fits_width(value: u64, width: u32) -> bool {
    width >= 64 || value >> width == 0
}

/// A vector of bits in a chip under construction.
///
/// A `Vector` is a handle and holds no value. It is only valid with the builder that made
/// it. Its width is fixed when it is made.
#[derive(Clone, Copy, Debug)]
pub struct Vector {
    builder: BuilderId,
    expression: ExpressionId,
    width: u32,
}

impl Vector {
    /// The number of bits.
    pub fn width(self) -> u32 {
        self.width
    }
}

/// Records a [`Chip`] without seeing any values.
///
/// XOR, constants, rotations, broadcasts and slices build expressions and cost nothing.
/// Only [`and`](Self::and), [`assert_and_zero`](Self::assert_and_zero) and the additions
/// add R1CS rows. Only [`and`](Self::and), the additions and [`output`](Self::output) add
/// committed bits beyond the inputs.
///
/// Each operation appends a fixed sequence of expressions, committed vectors and constraints,
/// which depends only on its operands' widths and its constant arguments. Its documentation
/// states the rows and committed bits it adds, and its code the exact sequence. The builder
/// never rewrites what it has recorded: no folding of constants, no sharing of equal
/// expressions. So a gate list can be rebuilt from its operations alone.
///
/// Misuse, such as mixing widths or passing a vector from another builder, panics with a
/// message saying what went wrong.
#[derive(Debug)]
pub struct ChipBuilder {
    id: BuilderId,
    chip: Chip,
}

impl Default for ChipBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ChipBuilder {
    /// Starts an empty chip.
    pub fn new() -> Self {
        Self {
            id: BuilderId::fresh(),
            chip: Chip {
                gates: GateList {
                    expressions: Vec::new(),
                    committed_widths: Vec::new(),
                    and_constraints: Vec::new(),
                },
                witness_sources: Vec::new(),
                inputs: Vec::new(),
                outputs: Vec::new(),
            },
        }
    }

    /// Declares an input of `width` bits. Costs `width` committed bits.
    ///
    /// # Panics
    ///
    /// Panics if `width` is not valid (see [`is_valid_width`]), or an input or output named
    /// `name` exists.
    pub fn input(&mut self, name: &str, width: u32) -> Vector {
        check_width(width);
        let (committed, vector) = self.add_committed(width, WitnessSource::Input);
        let named = self.named(name, committed);
        self.chip.inputs.push(named);
        vector
    }

    /// Declares `N` inputs of `width` bits, named `name_0` to `name_{N-1}`: see
    /// [`input`](Self::input).
    ///
    /// # Panics
    ///
    /// Panics as [`input`](Self::input) does.
    pub fn inputs<const N: usize>(&mut self, name: &str, width: u32) -> [Vector; N] {
        core::array::from_fn(|index| self.input(&indexed_name(name, index), width))
    }

    /// Declares `value` as an output, so that a statement's copy constraints can read it.
    ///
    /// A committed vector, such as an input or an AND result, is its own output and costs
    /// nothing. Any other value costs one committed bit and one R1CS row per bit of width:
    /// the value is stored, and [`assert_zero`](Self::assert_zero) says the stored bits
    /// equal it.
    ///
    /// # Panics
    ///
    /// Panics if `value` is from another builder or an input or output named `name` exists.
    pub fn output(&mut self, name: &str, value: Vector) {
        self.check(value);
        let committed = match self.chip.gates.expressions[value.expression.index()].expression {
            Expression::Committed(committed) => committed,
            _ => {
                let (committed, stored) =
                    self.add_committed(value.width, WitnessSource::Expression(value.expression));
                let difference = self.xor(stored, value);
                self.assert_zero(difference);
                committed
            }
        };
        let named = self.named(name, committed);
        self.chip.outputs.push(named);
    }

    /// Declares `values` as outputs named `name_0`, `name_1` and so on: see
    /// [`output`](Self::output).
    ///
    /// # Panics
    ///
    /// Panics as [`output`](Self::output) does.
    pub fn outputs(&mut self, name: &str, values: &[Vector]) {
        for (index, &value) in values.iter().enumerate() {
            self.output(&indexed_name(name, index), value);
        }
    }

    /// Constrains every bit of `value` to zero. Costs one R1CS row per bit of width and no
    /// committed bits: the rows are `value & 1 = 0`, with the constant 1 on the B side.
    ///
    /// So a chip is all R1CS rows, as a chip of the Lean specification is all gates, and
    /// relates to the rest of the statement only through copy constraints.
    ///
    /// Asserting a non-zero constant gives a row that no invocation satisfies.
    ///
    /// # Panics
    ///
    /// Panics if `value` is from another builder.
    pub fn assert_zero(&mut self, value: Vector) {
        self.check(value);
        let ones = self.constant(value.width, u64::MAX >> (64 - value.width));
        self.assert_and_zero(value, ones);
    }

    /// The constant `value`, of `width` bits. Costs nothing.
    ///
    /// # Panics
    ///
    /// Panics if `width` is not valid (see [`is_valid_width`]), or `value` has a bit set at
    /// or above `width`.
    pub fn constant(&mut self, width: u32, value: u64) -> Vector {
        check_width(width);
        assert!(
            fits_width(value, width),
            "the constant does not fit in the width"
        );
        self.add_expression(Expression::Constant(value), width)
    }

    /// Returns `a ^ b`. Costs nothing.
    ///
    /// # Panics
    ///
    /// Panics if the widths differ or either vector is from another builder.
    pub fn xor(&mut self, a: Vector, b: Vector) -> Vector {
        self.check_same_width(a, b);
        self.add_expression(Expression::Xor(a.expression, b.expression), a.width)
    }

    /// Rotates `a` towards bit 0 by `amount`. Costs nothing.
    ///
    /// # Panics
    ///
    /// Panics if `amount` is not below the width, or `a` is from another builder.
    pub fn rotate_right(&mut self, a: Vector, amount: u32) -> Vector {
        self.check(a);
        assert!(amount < a.width, "the rotation must be below the width");
        let input = a.expression;
        self.add_expression(Expression::RotateRight { input, amount }, a.width)
    }

    /// Returns `bit` repeated `width` times. Costs nothing.
    ///
    /// # Panics
    ///
    /// Panics if `bit` is not 1 bit wide, `width` is not valid (see [`is_valid_width`]), or
    /// `bit` is from another builder.
    pub fn broadcast(&mut self, bit: Vector, width: u32) -> Vector {
        self.check(bit);
        assert_eq!(bit.width, 1, "only a single bit can be broadcast");
        check_width(width);
        self.add_expression(Expression::Broadcast(bit.expression), width)
    }

    /// Returns bits `low` to `low + width - 1` of `a`, as a vector of `width` bits. Costs
    /// nothing.
    ///
    /// # Panics
    ///
    /// Panics if `width` is not valid (see [`is_valid_width`]), the range does not fit in
    /// `a`, or `a` is from another builder.
    pub fn slice(&mut self, a: Vector, low: u32, width: u32) -> Vector {
        self.check(a);
        check_width(width);
        assert!(
            low.checked_add(width).is_some_and(|end| end <= a.width),
            "the slice does not fit in the vector"
        );
        let input = a.expression;
        self.add_expression(Expression::Slice { input, low }, width)
    }

    /// Returns `x & y`. Costs one R1CS row and one committed bit per bit of width: it
    /// commits the result `c`, with the rows `x & y = c`.
    ///
    /// # Panics
    ///
    /// Panics if the widths differ or either vector is from another builder.
    pub fn and(&mut self, x: Vector, y: Vector) -> Vector {
        self.check_same_width(x, y);
        let source = WitnessSource::And {
            x: x.expression,
            y: y.expression,
        };
        let (_, product) = self.add_committed(x.width, source);
        self.chip.gates.and_constraints.push(AndConstraint {
            a: x.expression,
            b: y.expression,
            c: product.expression,
        });
        product
    }

    /// Constrains `x & y` to be zero: no bit position is set in both. Costs one R1CS row per
    /// bit of width and no committed bits: the rows are `x & y = 0`.
    ///
    /// # Panics
    ///
    /// Panics if the widths differ or either vector is from another builder.
    pub fn assert_and_zero(&mut self, x: Vector, y: Vector) {
        self.check_same_width(x, y);
        let zero = self.constant(x.width, 0);
        self.chip.gates.and_constraints.push(AndConstraint {
            a: x.expression,
            b: y.expression,
            c: zero.expression,
        });
    }

    /// Constrains `x = y` where `guard` is 1, and nothing where it is 0. Costs one R1CS row
    /// per bit of width and no committed bits: the rows are `broadcast(guard) & (x ^ y) = 0`.
    ///
    /// # Panics
    ///
    /// Panics if `guard` is not 1 bit wide, the widths of `x` and `y` differ, or a vector is
    /// from another builder.
    pub fn assert_equal_where(&mut self, guard: Vector, x: Vector, y: Vector) {
        self.check_same_width(x, y);
        let guard = if x.width == 1 {
            self.check(guard);
            assert_eq!(guard.width, 1, "the guard is a single bit");
            guard
        } else {
            self.broadcast(guard, x.width)
        };
        let difference = self.xor(x, y);
        self.assert_and_zero(guard, difference);
    }

    /// Returns `x + y` modulo `2^width`, as integers with bit 0 least significant.
    ///
    /// Costs one R1CS row and one committed bit per bit of width. It commits the sum `s`,
    /// so the carry into each position is the free expression `carry = x ^ y ^ s`, and the
    /// rows are
    ///
    /// ```text
    /// (x ^ y) & (y ^ s) = carry[i + 1] ^ x[i]        for i < width - 1
    /// ```
    ///
    /// Since `y ^ s = x ^ carry`, each says `carry[i + 1]` is
    /// `x[i] ^ (x[i] ^ y[i]) & (x[i] ^ carry[i])`, the majority of `x[i]`, `y[i]` and
    /// `carry[i]`. The row for the top bit would need the carry out of it, which nothing
    /// reads, so that row instead says `carry[0] = 0`: its B side is 0 and its C side is
    /// `carry[0]`.
    ///
    /// The point of committing the sum is that it reads as one committed vector wherever it
    /// is used. Committing the carries instead would make the sum an XOR of carries and
    /// inputs, which grows with every addition it passes through, and makes the rows of a
    /// chain of additions dense.
    ///
    /// # Panics
    ///
    /// Panics if the widths differ or are 1, or either vector is from another builder.
    pub fn wrapping_add(&mut self, x: Vector, y: Vector) -> Vector {
        self.check_same_width(x, y);
        let source = WitnessSource::Sum {
            x: x.expression,
            y: y.expression,
            mask: None,
            carry_in: None,
        };
        let (_, sum) = self.add_committed(x.width, source);
        self.push_addition_rows(x, y, sum, None);
        sum
    }

    /// Returns `x + y` modulo `2^width` and `(x + y) ^ mask`, in that order.
    ///
    /// Costs what [`wrapping_add`](Self::wrapping_add) does, but commits `(x + y) ^ mask`
    /// instead of the sum, so the sum is the free expression `committed ^ mask`. The rows are
    /// those of `wrapping_add` with that expression as `s`.
    ///
    /// Use it where the sum is XORed with `mask` afterwards, as in BLAKE3's
    /// `d = rotr(d ^ a, 16)` after `a = a + b + m`. Then that XOR is one committed vector
    /// wherever it is read, and so is everything rotated from it, where XORing the
    /// committed sum would give a two-term expression that grows through later additions.
    ///
    /// # Panics
    ///
    /// Panics if the widths differ or are 1, or a vector is from another builder.
    pub fn wrapping_add_xor(&mut self, x: Vector, y: Vector, mask: Vector) -> (Vector, Vector) {
        self.check_same_width(x, y);
        self.check_same_width(x, mask);
        let source = WitnessSource::Sum {
            x: x.expression,
            y: y.expression,
            mask: Some(mask.expression),
            carry_in: None,
        };
        let (_, sum_xor_mask) = self.add_committed(x.width, source);
        let sum = self.xor(sum_xor_mask, mask);
        self.push_addition_rows(x, y, sum, None);
        (sum, sum_xor_mask)
    }

    /// Returns `x + y`, plus 1 if `carry_in`, modulo `2^(width * limbs)`. `x`, `y` and the
    /// result are integers held as limbs of one width, least significant limb first, with
    /// bit 0 of a limb least significant.
    ///
    /// Each limb is a [`wrapping_add`](Self::wrapping_add) with a carry into position 0:
    /// it commits the limb of the sum, and its top row says `carry[0]` is that carry rather
    /// than 0. The carry into the first limb is the constant `carry_in`. Every limb but the
    /// last also commits its carry out `k`, one bit, with one more row of the same form at
    /// its top position:
    ///
    /// ```text
    /// (x ^ y)[top] & (y ^ s)[top] = k ^ x[top]
    /// ```
    ///
    /// and `k` is the carry into the next limb. So an addition of `n` limbs costs one R1CS
    /// row and one committed bit per bit of the summands, plus `n - 1` of each.
    ///
    /// # Panics
    ///
    /// Panics if there are no limbs, `x` and `y` differ in their number of limbs, the limbs
    /// are not all of one width, that width is 1, or a vector is from another builder.
    pub fn wrapping_add_limbs(
        &mut self,
        x: &[Vector],
        y: &[Vector],
        carry_in: bool,
    ) -> Vec<Vector> {
        assert!(!x.is_empty(), "an addition needs at least one limb");
        assert_eq!(
            x.len(),
            y.len(),
            "the summands differ in their number of limbs"
        );
        let width = x[0].width;
        let mut carry_into_limb = carry_in.then(|| self.constant(1, 1));
        let mut sum = Vec::with_capacity(x.len());
        for (index, (&x_limb, &y_limb)) in x.iter().zip(y).enumerate() {
            self.check_same_width(x_limb, y_limb);
            assert_eq!(x_limb.width, width, "the limbs have different widths");
            let carry_in = carry_into_limb.map(|carry| carry.expression);
            let source = WitnessSource::Sum {
                x: x_limb.expression,
                y: y_limb.expression,
                mask: None,
                carry_in,
            };
            let (_, limb) = self.add_committed(width, source);
            let (x_y, y_sum) = self.push_addition_rows(x_limb, y_limb, limb, carry_into_limb);
            sum.push(limb);
            if index + 1 < x.len() {
                let source = WitnessSource::CarryOut {
                    x: x_limb.expression,
                    y: y_limb.expression,
                    carry_in,
                };
                let (_, carry_out) = self.add_committed(1, source);
                let a = self.slice(x_y, width - 1, 1);
                let b = self.slice(y_sum, width - 1, 1);
                let x_top = self.slice(x_limb, width - 1, 1);
                let c = self.xor(carry_out, x_top);
                self.chip.gates.and_constraints.push(AndConstraint {
                    a: a.expression,
                    b: b.expression,
                    c: c.expression,
                });
                carry_into_limb = Some(carry_out);
            }
        }
        sum
    }

    /// The rows saying `sum = x + y + carry_in` modulo `2^width`, given as expressions, with
    /// `carry_in` one bit or 0: see [`wrapping_add`](Self::wrapping_add). Returns `x ^ y` and
    /// `y ^ sum`, the A side and the B side before its top bit is cleared.
    fn push_addition_rows(
        &mut self,
        x: Vector,
        y: Vector,
        sum: Vector,
        carry_in: Option<Vector>,
    ) -> (Vector, Vector) {
        assert!(x.width >= 2, "an addition needs at least two bits");
        let x_y = self.xor(x, y);
        let carry = self.xor(x_y, sum);
        let y_sum = self.xor(y, sum);
        let b_side = self.clear_top_bit(y_sum);
        // `carry[i + 1] ^ x[i]` below the top, and `carry[0] ^ carry_in` at the top.
        let next = self.rotate_right(carry, 1);
        let x_below_top = self.clear_top_bit(x);
        let mut c_side = self.xor(next, x_below_top);
        if let Some(carry_in) = carry_in {
            let spread = self.broadcast(carry_in, x.width);
            let at_top = self.shift_left(spread, x.width - 1);
            c_side = self.xor(c_side, at_top);
        }
        self.chip.gates.and_constraints.push(AndConstraint {
            a: x_y.expression,
            b: b_side.expression,
            c: c_side.expression,
        });
        (x_y, y_sum)
    }

    /// `v` with its top bit 0: shifted up one place, then rotated back.
    fn clear_top_bit(&mut self, v: Vector) -> Vector {
        let shifted = self.shift_left(v, 1);
        self.rotate_right(shifted, 1)
    }

    /// `v` shifted towards its top bit by `amount`, below the width.
    fn shift_left(&mut self, v: Vector, amount: u32) -> Vector {
        self.add_expression(
            Expression::ShiftLeft {
                input: v.expression,
                amount,
            },
            v.width,
        )
    }

    /// Finishes the chip.
    pub fn finish(self) -> Chip {
        self.chip
    }

    fn add_committed(&mut self, width: u32, source: WitnessSource) -> (CommittedId, Vector) {
        let committed = CommittedId::from_index(self.chip.gates.committed_widths.len());
        let vector = self.add_expression(Expression::Committed(committed), width);
        self.chip.gates.committed_widths.push(width);
        self.chip.witness_sources.push(source);
        (committed, vector)
    }

    fn add_expression(&mut self, expression: Expression, width: u32) -> Vector {
        let id = ExpressionId::from_index(self.chip.gates.expressions.len());
        self.chip
            .gates
            .expressions
            .push(ExpressionEntry { expression, width });
        Vector {
            builder: self.id,
            expression: id,
            width,
        }
    }

    fn named(&self, name: &str, committed: CommittedId) -> NamedVector {
        assert!(
            !self.chip.has_name(name),
            "an input or output with this name already exists"
        );
        NamedVector {
            name: name.to_owned(),
            committed,
        }
    }

    fn check(&self, vector: Vector) {
        assert_eq!(
            vector.builder, self.id,
            "the vector belongs to another builder"
        );
    }

    fn check_same_width(&self, a: Vector, b: Vector) {
        self.check(a);
        self.check(b);
        assert_eq!(a.width, b.width, "the vectors have different widths");
    }
}

fn check_width(width: u32) {
    assert!(
        is_valid_width(width),
        "a vector's width is a power of two, at most 64"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "the vector belongs to another builder")]
    fn rejects_foreign_vectors() {
        let mut first = ChipBuilder::new();
        let mut second = ChipBuilder::new();
        let a = first.input("a", 1);
        let b = second.input("b", 1);
        let _ = second.xor(a, b);
    }
}
