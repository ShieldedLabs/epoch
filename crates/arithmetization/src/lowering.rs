//! Lowering: a statement, or one chip, as the 64-bit chip R1CS of the Lean specification.
//!
//! [`StatementBuilder::finish`](crate::statement::StatementBuilder::finish) lowers its
//! statement here. Its chips, regions and invocations become the specification's chips,
//! regions and invocations, one for one, and each copy constraint becomes an I/O check.
//!
//! - A chip's words are an invocation's columns, 64 to a word, and its gates are the chip's
//!   R1CS rows, 64 to a gate: row `64 g + k` is lane `k` of gate `g`.
//! - A port reads a range of one committed vector, at the lanes of the copy constraint rows
//!   it lands on. A copy constraint's committed placements are its ports, and its public
//!   placements and constant are its public operand.
//! - Public value `j` is public word `j`, and the witness is the statement's packed columns.

use std::collections::BTreeMap;

use crate::chip_system::{self, BitRef, ChipIoRef, ChipSystem, IoCheck, Operand};
use crate::description::{CopyConstraint, RegionId};
use crate::ir::{self, CommittedId, Expression, GateList, MAX_WIDTH, fits_width};
use crate::layout::{ChipLayout, StatementLayout, WORD_BITS};
use crate::statement;
use crate::to_index;

/// The bit at `column` of a word array whose words hold 64 columns each.
fn bit_at(column: u32) -> BitRef {
    BitRef {
        word: column >> WORD_BITS,
        bit: column % 64,
    }
}

/// One invocation of `chip` as the specification's chip, without ports.
///
/// # Panics
///
/// Panics if `name` is not a valid chip name (see [`chip_system::Chip::new`]).
pub fn lower_chip(name: &str, chip: &ir::Chip) -> chip_system::Chip {
    let gates = chip.gates();
    let layout = ChipLayout::new(gates);
    let (word_log, gate_log, sides) = gate_sides(gates, &layout);
    chip_system::Chip::new(name.to_owned(), word_log, gate_log, sides, Vec::new())
        .expect("a lowered chip is well formed")
}

/// Lowers a statement's regions, laid out by `layout`, its copy constraints, and the widths of
/// its public values.
///
/// # Panics
///
/// Panics if the result is malformed, which a statement rules out.
pub(crate) fn lower_statement(
    regions: &[statement::Region],
    layout: &StatementLayout,
    copy_constraints: &[CopyConstraint],
    public_widths: &[u32],
) -> ChipSystem {
    // Each region's ports, by committed vector, first source bit, first lane and length.
    let mut ports: Vec<BTreeMap<(CommittedId, u32, u32, u32), u32>> =
        vec![BTreeMap::new(); regions.len()];
    let mut io: Vec<Vec<Operand>> = vec![Vec::new(); regions.len()];
    let mut io_checks: Vec<IoCheck> = copy_constraints
        .iter()
        .map(|constraint| {
            let chip_ports = constraint
                .committed
                .iter()
                .map(|placement| {
                    let source = placement.source;
                    let index = source.region.index();
                    let key = (
                        source.committed,
                        placement.source_low,
                        placement.destination_low,
                        placement.length,
                    );
                    let region_io = &mut io[index];
                    let port = *ports[index].entry(key).or_insert_with(|| {
                        let start = layout.region(source.region).chip.column(source.committed)
                            + placement.source_low;
                        let mut operand = Operand::zero();
                        for t in 0..placement.length {
                            operand.lanes[to_index(placement.destination_low + t)]
                                .push(bit_at(start + t));
                        }
                        region_io.push(operand);
                        u32::try_from(region_io.len() - 1).expect("a chip's ports fit in u32")
                    });
                    ChipIoRef {
                        region: source.region.0,
                        invocation: source.invocation,
                        port,
                    }
                })
                .collect();
            let mut public = Operand::zero();
            public.constant = constraint.constant;
            for placement in &constraint.public {
                for t in 0..placement.length {
                    public.lanes[to_index(placement.destination_low + t)].push(BitRef {
                        word: placement.source.0,
                        bit: placement.source_low + t,
                    });
                }
            }
            IoCheck { chip_ports, public }
        })
        .collect();
    // The bits of each public word above its value's width are zero, so that a public input
    // has one encoding: a check of no ports, whose public operand is those bits.
    for (word, &width) in (0..).zip(public_widths) {
        if width < MAX_WIDTH {
            let mut public = Operand::zero();
            for bit in width..MAX_WIDTH {
                public.lanes[to_index(bit)].push(BitRef { word, bit });
            }
            io_checks.push(IoCheck {
                chip_ports: Vec::new(),
                public,
            });
        }
    }

    let lowered_regions = regions
        .iter()
        .zip(io)
        .enumerate()
        .map(|(index, (region, io))| {
            let placed = layout.region(RegionId::from_index(index));
            let (word_log, gate_log, sides) = gate_sides(region.chip.gates(), &placed.chip);
            chip_system::Region {
                chip: chip_system::Chip::new(region.name.clone(), word_log, gate_log, sides, io)
                    .expect("a lowered chip is well formed"),
                invocations: region.invocations,
                word_base: placed.column_offset >> WORD_BITS,
                gate_base: placed.and_offset >> WORD_BITS,
            }
        })
        .collect();
    ChipSystem::new(
        u32::try_from(public_widths.len()).expect("the public values fit in u32"),
        layout.column_bits() - WORD_BITS,
        layout.and_row_bits() - WORD_BITS,
        io_checks.len().next_power_of_two().trailing_zeros(),
        lowered_regions,
        io_checks,
    )
    .expect("a lowered statement is well formed")
}

/// One invocation's gates: each AND row at its gate and lane, reading the words of the
/// invocation's columns. Returns log2 of the words and of the gates, and the A, B and C sides.
fn gate_sides(gates: &GateList, layout: &ChipLayout) -> (u32, u32, [Vec<Operand>; 3]) {
    let forms = expression_forms(gates, layout);
    let gate_count = 1 << (layout.and_row_bits - WORD_BITS);
    let mut sides = [
        vec![Operand::zero(); gate_count],
        vec![Operand::zero(); gate_count],
        vec![Operand::zero(); gate_count],
    ];
    for (constraint, &start) in gates.and_constraints().iter().zip(&layout.and_rows) {
        let width = gates.expressions[constraint.a.index()].width;
        for bit in 0..width {
            let row = start + bit;
            let (gate, lane) = (to_index(row >> WORD_BITS), to_index(row % 64));
            for (side, expression) in
                sides
                    .iter_mut()
                    .zip([constraint.a, constraint.b, constraint.c])
            {
                let form = &forms[expression.index()][to_index(bit)];
                let operand = &mut side[gate];
                operand.lanes[lane] = form.columns.iter().map(|&column| bit_at(column)).collect();
                operand.constant |= u64::from(form.constant) << lane;
            }
        }
    }
    (
        layout.column_bits() - WORD_BITS,
        layout.and_row_bits - WORD_BITS,
        sides,
    )
}

/// A GF(2)-affine form over an invocation's columns: the XOR of some of them and a constant bit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct AffineForm {
    /// The columns, sorted and distinct.
    columns: Vec<u32>,
    constant: bool,
}

impl AffineForm {
    /// The sum of two forms: the columns in exactly one of them, and the XOR of the
    /// constants.
    fn add(&self, other: &Self) -> Self {
        let (mut left, mut right) = (
            self.columns.iter().peekable(),
            other.columns.iter().peekable(),
        );
        let mut columns = Vec::with_capacity(self.columns.len() + other.columns.len());
        loop {
            match (left.peek(), right.peek()) {
                (Some(&&l), Some(&&r)) if l == r => {
                    left.next();
                    right.next();
                }
                (Some(&&l), Some(&&r)) if l < r => {
                    columns.push(l);
                    left.next();
                }
                (_, Some(&&r)) => {
                    columns.push(r);
                    right.next();
                }
                (Some(&&l), None) => {
                    columns.push(l);
                    left.next();
                }
                (None, None) => break,
            }
        }
        Self {
            columns,
            constant: self.constant ^ other.constant,
        }
    }
}

/// Every bit of every expression of `gates` as an affine form over the invocation's columns.
fn expression_forms(gates: &GateList, layout: &ChipLayout) -> Vec<Vec<AffineForm>> {
    let mut forms: Vec<Vec<AffineForm>> = Vec::with_capacity(gates.expressions.len());
    for (expression, width) in gates.expressions() {
        let bits = (0..width)
            .map(|i| match expression {
                Expression::Committed(committed) => AffineForm {
                    columns: vec![layout.column(committed) + i],
                    constant: false,
                },
                Expression::Constant(value) => AffineForm {
                    columns: Vec::new(),
                    constant: (value >> i) & 1 == 1,
                },
                Expression::Xor(a, b) => {
                    forms[a.index()][to_index(i)].add(&forms[b.index()][to_index(i)])
                }
                Expression::RotateRight { input, amount } => {
                    forms[input.index()][to_index((i + amount) % width)].clone()
                }
                Expression::ShiftLeft { input, amount } => match i.checked_sub(amount) {
                    Some(source) => forms[input.index()][to_index(source)].clone(),
                    None => AffineForm::default(),
                },
                Expression::Broadcast(input) => forms[input.index()][0].clone(),
                Expression::Slice { input, low } => forms[input.index()][to_index(low + i)].clone(),
            })
            .collect();
        forms.push(bits);
    }
    forms
}

/// The words of one invocation of `gates` whose committed vectors hold `values`, in order: what
/// [`chip_system::Chip::check`] reads.
///
/// # Panics
///
/// Panics if there is not one value per committed vector, or a value does not fit its width.
pub fn invocation_words(gates: &GateList, values: &[u64]) -> Vec<u64> {
    let layout = ChipLayout::new(gates);
    assert_eq!(
        values.len(),
        gates.committed_widths().len(),
        "one value per committed vector"
    );
    let mut words = vec![0; 1 << (layout.column_bits() - WORD_BITS)];
    for (index, (&width, &value)) in gates.committed_widths().iter().zip(values).enumerate() {
        assert!(fits_width(value, width), "a value does not fit its width");
        let column = layout.column(CommittedId::from_index(index));
        words[to_index(column >> WORD_BITS)] |= value << (column % 64);
    }
    words
}

#[cfg(test)]
mod tests {
    use crate::ir::ChipBuilder;
    use crate::statement::{CallInputs, StatementBuilder};
    use crate::witness::{StatementInputs, StatementWitness};

    /// The JSON of a lowered statement parses, with the specification's field names and the
    /// system's values.
    #[test]
    fn the_json_has_the_specification_s_fields_and_values() {
        let mut chip = ChipBuilder::new();
        let x = chip.input("x", 32);
        let y = chip.input("y", 32);
        let sum = chip.wrapping_add(x, y);
        chip.output("sum", sum);
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("test", chip.finish());
        let [x, y] = builder.private_input(32);
        let first = builder.call(region, CallInputs::new().input("x", x).input("y", y));
        let second = builder.call(
            region,
            CallInputs::new()
                .input("x", first.output("sum"))
                .input("y", x),
        );
        builder.public_output(&[second.output("sum")]);
        let statement = builder.finish();
        let mut inputs = StatementInputs::new(&statement);
        inputs.set(x, 5);
        inputs.set(y, 9);
        let (witness, public) = StatementWitness::generate(&statement, &inputs).unwrap();
        let system = statement.chip_system();
        system.check(public.words(), witness.words()).unwrap();

        let json: serde_json::Value = serde_json::from_str(&system.to_json()).unwrap();
        assert_eq!(json["publicWords"], system.public_words());
        assert_eq!(json["wordLog"], system.word_log());
        assert_eq!(json["gateLog"], system.gate_log());
        assert_eq!(json["copyLog"], system.copy_log());
        let region = &json["regions"][0];
        let lowered = &system.regions()[0];
        assert_eq!(region["chip"]["name"], "test");
        assert_eq!(region["chip"]["numIO"], lowered.chip.io().len());
        assert_eq!(region["invocations"], lowered.invocations);
        let a = lowered.chip.sides()[0];
        let lane = a[0].lanes.iter().position(|lane| !lane.is_empty()).unwrap();
        let reference = a[0].lanes[lane][0];
        let json_reference = &region["chip"]["a"][0]["lanes"][lane][0];
        assert_eq!(json_reference["word"], reference.word);
        assert_eq!(json_reference["bit"], reference.bit);
        assert_eq!(
            json["ioChecks"].as_array().map(Vec::len),
            Some(system.io_checks().len())
        );
        assert_eq!(
            json["ioChecks"][0]["chipPorts"][0]["inv"],
            system.io_checks()[0].chip_ports[0].invocation
        );
    }
}
