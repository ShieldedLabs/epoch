//! Witness generation: for one slot of a subcircuit, and for a whole statement.
//!
//! The witness contains secrets, so the types here do not implement `Debug` or `Display`,
//! and they zero their buffers on drop. Every buffer of secrets has its final length from the
//! start and is written in place, so it cannot reallocate and leave a copy behind.
//!
//! Generation evaluates the expressions with native word operations. It shares nothing with
//! the chips' rows, so checking a generated witness against them tests one against the
//! other.

use zeroize::{Zeroize, Zeroizing};

use crate::builder_id::BuilderId;
use crate::description::{PublicId, PublicValues, SlotVector, range_mask};
use crate::ir::{CommittedId, Expression, GateList, Subcircuit, WitnessSource, fits_width};
use crate::layout::ChipletLayout;
use crate::statement::{
    InputSource, InputWord, LinearExpression, Origin, PrivateId, Statement, Value,
};

/// The values of a slot's committed vectors.
pub struct SlotWitness {
    committed: Vec<u64>,
}

impl Drop for SlotWitness {
    fn drop(&mut self) {
        self.committed.zeroize();
    }
}

/// Why a statement's witness could not be generated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// A public input has no value.
    MissingPublicInput(PublicId),
    /// A private input has no value.
    MissingPrivateInput(PrivateId),
}

impl core::fmt::Display for WitnessError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::MissingPublicInput(id) => write!(formatter, "public input {id:?} has no value"),
            Self::MissingPrivateInput(id) => {
                write!(formatter, "private input {id:?} has no value")
            }
        }
    }
}

impl core::error::Error for WitnessError {}

impl SlotWitness {
    /// Computes every committed vector of a slot.
    ///
    /// `inputs` holds one value per input of `subcircuit`, in declaration order.
    ///
    /// # Panics
    ///
    /// Panics if the number of values differs from the number of inputs, or a value does not
    /// fit in its input's width.
    pub fn generate(subcircuit: &Subcircuit, inputs: &[u64]) -> Self {
        let gates = subcircuit.gates();
        assert_eq!(
            inputs.len(),
            subcircuit.inputs().len(),
            "one value per input"
        );
        for (named, &value) in subcircuit.inputs().iter().zip(inputs) {
            assert!(
                fits_width(value, gates.committed_width(named.committed)),
                "the input `{}` does not fit in its width",
                named.name
            );
        }

        // Inputs are committed in declaration order, so the k-th committed input is
        // `inputs[k]`.
        let mut next_input = inputs.iter();
        let mut witness = Self {
            committed: vec![0; gates.committed_widths().len()],
        };
        let mut values = Zeroizing::new(vec![0_u64; gates.expressions().count()]);
        for (index, (expression, width)) in gates.expressions().enumerate() {
            let value = match expression {
                Expression::Committed(id) => {
                    let value = match subcircuit.witness_sources[id.index()] {
                        WitnessSource::Input => *next_input
                            .next()
                            .expect("the input count was checked above"),
                        WitnessSource::And { x, y } => values[x.index()] & values[y.index()],
                        WitnessSource::CarryOut { x, y, carry_in } => {
                            let carry_in = carry_in.map_or(0, |id| values[id.index()] & 1);
                            let summand_width = gates.expressions[x.index()].width;
                            let carries = carry_out(
                                values[x.index()],
                                values[y.index()],
                                carry_in,
                                summand_width,
                            );
                            carries >> (summand_width - 1)
                        }
                        WitnessSource::Expression(source) => values[source.index()],
                        WitnessSource::Sum {
                            x,
                            y,
                            mask,
                            carry_in,
                        } => {
                            let carry_in = carry_in.map_or(0, |id| values[id.index()] & 1);
                            let sum = values[x.index()]
                                .wrapping_add(values[y.index()])
                                .wrapping_add(carry_in);
                            let mask = mask.map_or(0, |id| values[id.index()]);
                            (sum ^ mask) & range_mask(0, width)
                        }
                    };
                    witness.committed[id.index()] = value;
                    value
                }
                Expression::Constant(value) => value,
                Expression::Xor(a, b) => values[a.index()] ^ values[b.index()],
                Expression::RotateRight { input, amount } => {
                    rotate_right(values[input.index()], amount, width)
                }
                Expression::ShiftLeft { input, amount } => {
                    (values[input.index()] << amount) & range_mask(0, width)
                }
                Expression::Broadcast(input) => {
                    (values[input.index()] & 1).wrapping_neg() & range_mask(0, width)
                }
                Expression::Slice { input, low } => {
                    (values[input.index()] >> low) & range_mask(0, width)
                }
            };
            values[index] = value;
        }
        witness
    }

    /// The value of one committed vector, bit 0 least significant.
    ///
    /// # Panics
    ///
    /// Panics if `committed` is not a committed vector of the slot's subcircuit.
    pub fn value(&self, committed: CommittedId) -> u64 {
        self.committed[committed.index()]
    }

    /// Every committed vector's value, in order: what
    /// [`slot_words`](crate::chip_system::slot_words) places.
    pub fn values(&self) -> &[u64] {
        &self.committed
    }
}

/// Values the prover supplies: every public and private input.
pub struct StatementInputs {
    builder: BuilderId,
    public: Vec<Option<u64>>,
    private: Vec<Option<u64>>,
}

impl Drop for StatementInputs {
    fn drop(&mut self) {
        self.private.zeroize();
    }
}

impl StatementInputs {
    /// No values yet.
    pub fn new(statement: &Statement) -> Self {
        Self {
            builder: statement.builder(),
            public: vec![None; statement.public_widths().len()],
            private: vec![None; statement.private_count()],
        }
    }

    /// Sets a word of a public or private input.
    ///
    /// # Panics
    ///
    /// Panics if `input` is not a word of a public or private input of this statement, or
    /// `word` does not fit in its width.
    pub fn set(&mut self, input: Value, word: u64) {
        assert_eq!(
            input.builder(),
            self.builder,
            "the input belongs to another statement"
        );
        assert!(
            fits_width(word, input.width()),
            "the word does not fit in the input's width"
        );
        match input.input_word() {
            Some(InputWord::Public(id)) => self.public[id.index()] = Some(word),
            Some(InputWord::Private(id)) => self.private[id.index()] = Some(word),
            None => panic!("only a public or private input can be set"),
        }
    }
}

/// A statement's committed bits, packed 64 to a word: column `j` is bit `j % 64` of word
/// `j / 64`. These are the words of the chip system's witness.
pub struct StatementWitness {
    words: Vec<u64>,
}

impl Drop for StatementWitness {
    fn drop(&mut self) {
        self.words.zeroize();
    }
}

impl StatementWitness {
    /// Generates every slot, in call order, and packs them.
    /// An input that reads a private input takes it from `inputs`, so the call it lives in
    /// may come later.
    ///
    /// Returns the witness and the public values: those the caller set, and those that
    /// equal an output.
    ///
    /// # Panics
    ///
    /// Panics if `inputs` were made for another statement.
    pub fn generate(
        statement: &Statement,
        inputs: &StatementInputs,
    ) -> Result<(Self, PublicValues), WitnessError> {
        assert_eq!(
            inputs.builder,
            statement.builder(),
            "the inputs belong to another statement"
        );
        let layout = statement.layout();
        let columns = 1_u64 << layout.column_bits();
        let mut witness = Self {
            words: vec![
                0;
                usize::try_from(columns.div_ceil(64)).expect("the witness fits in memory")
            ],
        };
        for &(id, slot) in statement.slot_order() {
            let chiplet = statement.chiplet(id);
            let subcircuit = &chiplet.subcircuit;
            let mut values = Zeroizing::new(vec![0_u64; subcircuit.inputs().len()]);
            for (input, value) in values.iter_mut().enumerate() {
                *value = match chiplet.input_source(slot, input) {
                    InputSource::Expression(expression) => {
                        witness.evaluate(statement, inputs, expression)?
                    }
                    InputSource::Private(private) => inputs.private[private.index()]
                        .ok_or(WitnessError::MissingPrivateInput(*private))?,
                };
            }
            let generated = SlotWitness::generate(subcircuit, &values);
            witness.place(layout.chiplet(id), subcircuit.gates(), slot, &generated);
        }

        let mut public = inputs.public.clone();
        for (id, expression) in statement.public_outputs() {
            public[id.index()] = Some(witness.evaluate(statement, inputs, expression)?);
        }
        let public = public
            .into_iter()
            .enumerate()
            .map(|(index, value)| {
                value.ok_or(WitnessError::MissingPublicInput(PublicId::from_index(
                    index,
                )))
            })
            .collect::<Result<Vec<u64>, WitnessError>>()?;
        // Inputs were checked when set, and an expression is no wider than its width.
        Ok((witness, PublicValues::from_fitting(public)))
    }

    /// The packed words: the witness of the [`ChipSystem`](crate::chip_system::ChipSystem).
    pub(crate) fn words(&self) -> &[u64] {
        &self.words
    }

    /// The value of one slot vector, read through the layout.
    fn read(&self, statement: &Statement, vector: SlotVector) -> u64 {
        let column = statement
            .layout()
            .chiplet(vector.chiplet)
            .column(vector.slot, vector.committed);
        let width = statement
            .chiplet(vector.chiplet)
            .subcircuit
            .gates()
            .committed_width(vector.committed);
        let (word, shift) = word_and_shift(column);
        (self.words[word] >> shift) & range_mask(0, width)
    }

    /// The value of `expression`, reading slot vectors from the slots generated so far and
    /// private inputs from `inputs`.
    fn evaluate(
        &self,
        statement: &Statement,
        inputs: &StatementInputs,
        expression: &LinearExpression,
    ) -> Result<u64, WitnessError> {
        let mut value = expression.constant;
        for placement in &expression.terms {
            let source = match placement.source {
                Origin::Slot(vector) => self.read(statement, vector),
                Origin::Public(id) => {
                    inputs.public[id.index()].ok_or(WitnessError::MissingPublicInput(id))?
                }
                Origin::Private(id) => {
                    inputs.private[id.index()].ok_or(WitnessError::MissingPrivateInput(id))?
                }
            };
            value ^= placement.apply(source);
        }
        Ok(value)
    }

    /// Writes one slot's committed vectors at their columns.
    fn place(
        &mut self,
        chiplet: &ChipletLayout,
        gates: &GateList,
        slot: u32,
        witness: &SlotWitness,
    ) {
        for (index, &width) in gates.committed_widths().iter().enumerate() {
            let id = CommittedId::from_index(index);
            let (word, shift) = word_and_shift(chiplet.column(slot, id));
            let field = range_mask(0, width) << shift;
            self.words[word] = (self.words[word] & !field) | (witness.value(id) << shift);
        }
    }
}

/// The word holding `column`, and the column's position in it.
fn word_and_shift(column: u64) -> (usize, u32) {
    let word = usize::try_from(column / 64).expect("a word index fits in usize");
    let shift = u32::try_from(column % 64).expect("below 64");
    (word, shift)
}

/// The carry out of each position when adding `x`, `y` and the bit `carry_in` as
/// `width`-bit integers.
///
/// The carry into position `i` is bit `i` of `x ^ y ^ (x + y + carry_in)`, computed
/// without truncation. The carry out of position `i` is the carry into `i + 1`.
fn carry_out(x: u64, y: u64, carry_in: u64, width: u32) -> u64 {
    let sum = u128::from(x) + u128::from(y) + u128::from(carry_in);
    let carry_in = u128::from(x ^ y) ^ sum;
    let carry_out = u64::try_from(carry_in >> 1).expect("a carry of 64-bit summands fits in u64");
    carry_out & range_mask(0, width)
}

fn rotate_right(value: u64, amount: u32, width: u32) -> u64 {
    if amount == 0 {
        value
    } else {
        ((value >> amount) | (value << (width - amount))) & range_mask(0, width)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::SubcircuitBuilder;
    use crate::statement::{CallInputs, StatementBuilder};

    /// A public input that only an assertion reads must still be set: defaulting it to 0
    /// would prove a statement about a value nobody chose.
    #[test]
    fn a_public_input_read_only_by_an_assertion_must_be_set() {
        let mut subcircuit = SubcircuitBuilder::new();
        subcircuit.input("value", 32);
        let mut builder = StatementBuilder::new();
        let chiplet = builder.add_chiplet("test", subcircuit.finish());
        let [private] = builder.private_input(32);
        let [public] = builder.public_input(32);
        builder.call(chiplet, CallInputs::new().input("value", private));
        builder.assert_equal(private, public);
        let statement = builder.finish();
        let mut inputs = StatementInputs::new(&statement);
        inputs.set(private, 0);
        assert!(matches!(
            StatementWitness::generate(&statement, &inputs),
            Err(WitnessError::MissingPublicInput(_))
        ));
    }

    #[test]
    fn carries_of_a_full_width_addition() {
        assert_eq!(carry_out(u64::MAX, 1, 0, 64), u64::MAX);
        assert_eq!(carry_out(u64::MAX, 0, 1, 64), u64::MAX);
        assert_eq!(carry_out(0b0110, 0b0011, 0, 4), 0b0110);
    }
}
