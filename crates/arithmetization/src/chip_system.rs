//! The statement as the 64-bit chip R1CS of the Lean specification (`Epoch/R1CS.lean`).
//!
//! A statement lowers itself into the specification's `ChipSystem`
//! ([`Statement::chip_system`](crate::statement::Statement::chip_system)). Its chips, regions
//! and invocations become the specification's [`Chip`]s, [`Region`]s and invocations, one for
//! one, and each copy constraint becomes an [`IoCheck`]. Its meaning is the specification's
//! `ChipSystem.Satisfies`, which `ChipSystem.satisfies_iff` there splits into what
//! [`ChipSystem::check`] tests: the gates of every invocation, and every I/O check.
//!
//! - A chip's words are an invocation's columns, 64 to a word, and its gates are the chip's
//!   R1CS rows, 64 to a gate: row `64 g + k` is lane `k` of gate `g`.
//! - A port reads a range of one committed vector, at the lanes of the copy constraint rows
//!   it lands on. A copy constraint's committed placements are its ports, and its public
//!   placements and constant are its public operand.
//! - Public value `j` is public word `j`, and the witness is the statement's packed columns.
//!
//! [`ChipSystem::to_json`] writes it as JSON, in the field names of the specification's
//! structures.
//!
//! # The chip system as the verifying key
//!
//! A proof about a Lean `ChipSystem` says something about a deployed circuit only if the
//! verifier checks exactly that system. Nothing in this crate establishes that yet, because
//! there is no prover or verifier here. A proof system built on this crate must provide
//! three things:
//!
//! 1. The verifier reads the chip system itself. The values it needs, the multilinear
//!    extensions of the gate and copy-check matrices at random points, are computed from the
//!    system's chips, region bases and I/O checks, or from commitments to those matrices
//!    built from the system. Nothing re-derived from the IR may stand in for it.
//! 2. A Lean theorem that this structured evaluation equals the multilinear extension of the
//!    matrices of `ChipSystem.toSystem`, so that the protocol's soundness (acceptance implies
//!    a witness satisfying `toSystem`) holds for the verifier as implemented.
//! 3. A canonical encoding of the system, whose hash names the circuit: it binds proofs to
//!    the circuit through the Fiat–Shamir transcript, and Lean and Rust compare it. The JSON
//!    of [`ChipSystem::to_json`] is not canonical.
//!
//! With these, a proof accepted under a hash shows that a witness satisfies the system with
//! that hash, and a Lean proof about that system carries over to the circuit.

use std::collections::BTreeMap;

use crate::description::{CopyConstraint, PublicValues, RegionId};
use crate::ir::{CommittedId, Expression, GateList, fits_width};
use crate::layout::{ChipLayout, StatementLayout, WORD_BITS};
use crate::statement;
use crate::to_index;
use crate::witness::StatementWitness;

/// A bit of a word array: one invocation's words, or the public input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BitRef {
    /// The word.
    pub word: u32,
    /// The bit, below 64.
    pub bit: u32,
}

impl BitRef {
    /// The bit at `column` of a word array whose words hold 64 columns each.
    fn column(column: u32) -> Self {
        Self {
            word: column >> WORD_BITS,
            bit: column % 64,
        }
    }
}

/// A 64-bit affine operand, the specification's `LocalOperand`: lane `k` is the XOR of the
/// bits in `lanes[k]` and bit `k` of `constant`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operand {
    /// The bits of each of the 64 lanes.
    pub lanes: Vec<Vec<BitRef>>,
    /// The constant.
    pub constant: u64,
}

impl Operand {
    /// The operand that is 0 on every lane.
    fn zero() -> Self {
        Self {
            lanes: vec![Vec::new(); 64],
            constant: 0,
        }
    }

    /// The operand's value on `words`.
    ///
    /// # Panics
    ///
    /// Panics if a bit is outside `words`.
    fn evaluate(&self, words: &[u64]) -> u64 {
        self.lanes
            .iter()
            .enumerate()
            .fold(self.constant, |value, (lane, bits)| {
                let bit = bits.iter().fold(0, |sum, reference| {
                    sum ^ (words[to_index(reference.word)] >> reference.bit) & 1
                });
                value ^ (bit << lane)
            })
    }

    /// Whether there are 64 lanes and every bit is in a word array of `words` words.
    fn fits(&self, words: u64) -> bool {
        self.lanes.len() == 64
            && self
                .lanes
                .iter()
                .flatten()
                .all(|reference| u64::from(reference.word) < words && reference.bit < 64)
    }
}

/// A chip as the specification represents it: `2^word_log` words and `2^gate_log` gates per
/// invocation, and the ports that I/O checks read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chip {
    /// A name for reading the system.
    pub name: String,
    /// log2 of the words of one invocation.
    pub word_log: u32,
    /// log2 of the gates of one invocation.
    pub gate_log: u32,
    /// The A side of each gate.
    pub a: Vec<Operand>,
    /// The B side of each gate.
    pub b: Vec<Operand>,
    /// The C side of each gate.
    pub c: Vec<Operand>,
    /// The ports.
    pub io: Vec<Operand>,
}

impl Chip {
    /// One invocation of `gates` as a chip, without ports.
    pub fn new(name: &str, gates: &GateList) -> Self {
        chip(name.to_owned(), gates, &ChipLayout::new(gates))
    }

    /// Checks every gate on one invocation's words: the specification's `Chip.GatesHold`.
    /// Returns the first gate that fails.
    ///
    /// # Panics
    ///
    /// Panics if a bit an operand reads is outside `words`.
    pub fn check(&self, words: &[u64]) -> Result<(), usize> {
        let mut gates = self.a.iter().zip(&self.b).zip(&self.c);
        match gates
            .position(|((a, b), c)| a.evaluate(words) & b.evaluate(words) != c.evaluate(words))
        {
            Some(gate) => Err(gate),
            None => Ok(()),
        }
    }
}

/// `invocations` instances of a chip, placed one after another from `word_base` in the
/// witness and from `gate_base` in the gates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    /// The chip.
    pub chip: Chip,
    /// The number of invocations.
    pub invocations: u32,
    /// The first word.
    pub word_base: u64,
    /// The first gate.
    pub gate_base: u64,
}

impl Region {
    /// The words of invocation `invocation`.
    fn words<'a>(&self, witness: &'a [u64], invocation: u32) -> &'a [u64] {
        let words = 1_usize << self.chip.word_log;
        let base = usize::try_from(self.word_base).expect("the witness fits in memory");
        let start = base + to_index(invocation) * words;
        &witness[start..start + words]
    }
}

/// A port of one invocation: the specification's `ChipIORef`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChipIoRef {
    /// The region, by position.
    pub region: u32,
    /// The invocation in the region.
    pub invocation: u32,
    /// The port of the region's chip.
    pub port: u32,
}

/// The ports and the public operand XOR to zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IoCheck {
    /// The ports.
    pub chip_ports: Vec<ChipIoRef>,
    /// An operand over the public input.
    pub public: Operand,
}

/// A statement as the specification's `ChipSystem`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChipSystem {
    /// The number of public words.
    pub public_words: u32,
    /// log2 of the witness words.
    pub word_log: u32,
    /// log2 of the gates.
    pub gate_log: u32,
    /// log2 of the copy checks: `2^copy_log` is at least the number of I/O checks.
    pub copy_log: u32,
    /// The regions, one per region of the statement.
    pub regions: Vec<Region>,
    /// The I/O checks, one per copy constraint.
    pub io_checks: Vec<IoCheck>,
}

/// The first part of the system that a witness fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// A gate of one invocation.
    Gate {
        /// The region.
        region: usize,
        /// The invocation.
        invocation: u32,
        /// The gate.
        gate: usize,
    },
    /// An I/O check, by position.
    IoCheck(usize),
}

impl core::fmt::Display for Violation {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Gate {
                region,
                invocation,
                gate,
            } => write!(
                formatter,
                "region {region}, invocation {invocation}: gate {gate} fails"
            ),
            Self::IoCheck(index) => write!(formatter, "I/O check {index} fails"),
        }
    }
}

impl core::error::Error for Violation {}

impl ChipSystem {
    /// Lowers a statement's regions, laid out by `layout`, and its copy constraints.
    pub(crate) fn new(
        regions: &[statement::Region],
        layout: &StatementLayout,
        copy_constraints: &[CopyConstraint],
        public_count: usize,
    ) -> Self {
        let mut regions: Vec<Region> = regions
            .iter()
            .enumerate()
            .map(|(index, region)| {
                let placed = layout.region(RegionId::from_index(index));
                Region {
                    chip: chip(region.name.clone(), region.chip.gates(), &placed.chip),
                    invocations: region.invocations,
                    word_base: placed.column_offset >> WORD_BITS,
                    gate_base: placed.and_offset >> WORD_BITS,
                }
            })
            .collect();

        // Each chip's ports, by committed vector, first source bit, first lane and length.
        let mut ports: Vec<BTreeMap<(CommittedId, u32, u32, u32), u32>> =
            vec![BTreeMap::new(); regions.len()];
        let io_checks = copy_constraints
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
                        let io = &mut regions[index].chip.io;
                        let port = *ports[index].entry(key).or_insert_with(|| {
                            let start = layout.region(source.region).chip.column(source.committed)
                                + placement.source_low;
                            let mut operand = Operand::zero();
                            for t in 0..placement.length {
                                operand.lanes[to_index(placement.destination_low + t)]
                                    .push(BitRef::column(start + t));
                            }
                            io.push(operand);
                            u32::try_from(io.len() - 1).expect("a chip's ports fit in u32")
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
            .collect::<Vec<_>>();

        Self {
            public_words: u32::try_from(public_count).expect("the public values fit in u32"),
            word_log: layout.column_bits() - WORD_BITS,
            gate_log: layout.and_row_bits() - WORD_BITS,
            copy_log: io_checks.len().next_power_of_two().trailing_zeros(),
            regions,
            io_checks,
        }
    }

    /// Checks `witness` on `public` against every gate of every invocation, then every I/O
    /// check. The system must be well formed, as a statement's is.
    ///
    /// The public words are [`PublicValues`], so each fits its value's width. The
    /// specification's `PublicInput` is any words, and the I/O checks read only the low bits
    /// of each, so whoever encodes public inputs for a proof system must bind the rest.
    ///
    /// # Panics
    ///
    /// Panics if `public` does not have `public_words` values or `witness` does not have
    /// `2^word_log` words.
    pub fn check(
        &self,
        public: &PublicValues,
        witness: &StatementWitness,
    ) -> Result<(), Violation> {
        let (public, witness) = (public.words(), witness.words());
        assert_eq!(
            public.len(),
            to_index(self.public_words),
            "one word per public word"
        );
        assert_eq!(
            witness.len(),
            1 << self.word_log,
            "2^word_log witness words"
        );
        for (index, region) in self.regions.iter().enumerate() {
            let chip = &region.chip;
            for invocation in 0..region.invocations {
                chip.check(region.words(witness, invocation))
                    .map_err(|gate| Violation::Gate {
                        region: index,
                        invocation,
                        gate,
                    })?;
            }
        }
        for (index, check) in self.io_checks.iter().enumerate() {
            let value = check
                .chip_ports
                .iter()
                .fold(check.public.evaluate(public), |sum, port| {
                    let region = &self.regions[to_index(port.region)];
                    sum ^ region.chip.io[to_index(port.port)]
                        .evaluate(region.words(witness, port.invocation))
                });
            if value != 0 {
                return Err(Violation::IoCheck(index));
            }
        }
        Ok(())
    }

    /// Whether the system meets the conditions the specification's `ChipSystem` carries:
    ///
    /// - every chip has `2^gate_log` gates, and every operand 64 lanes whose bits are in its
    ///   word array;
    /// - every region is aligned to its chip's words and gates, fits the witness and the
    ///   gates, and overlaps no other region in either;
    /// - every port names an existing region, invocation and port;
    /// - there are at most `2^copy_log` I/O checks.
    pub fn is_well_formed(&self) -> bool {
        let chips_fit = self.regions.iter().all(|region| {
            let chip = &region.chip;
            let words = 1_u64 << chip.word_log;
            [&chip.a, &chip.b, &chip.c]
                .iter()
                .all(|side| side.len() == 1 << chip.gate_log)
                && [&chip.a, &chip.b, &chip.c, &chip.io]
                    .iter()
                    .all(|operands| operands.iter().all(|operand| operand.fits(words)))
        });
        let spans: Vec<[(u64, u64); 2]> = self
            .regions
            .iter()
            .map(|region| {
                let count = u64::from(region.invocations);
                [
                    (
                        region.word_base,
                        region.word_base + (count << region.chip.word_log),
                    ),
                    (
                        region.gate_base,
                        region.gate_base + (count << region.chip.gate_log),
                    ),
                ]
            })
            .collect();
        let regions_placed = self
            .regions
            .iter()
            .zip(&spans)
            .all(|(region, [words, gates])| {
                region.word_base.is_multiple_of(1 << region.chip.word_log)
                    && region.gate_base.is_multiple_of(1 << region.chip.gate_log)
                    && words.1 <= 1 << self.word_log
                    && gates.1 <= 1 << self.gate_log
            });
        let apart = |(a, b): (u64, u64), (c, d): (u64, u64)| b <= c || d <= a;
        let regions_apart = spans.iter().enumerate().all(|(index, first)| {
            spans[index + 1..]
                .iter()
                .all(|second| apart(first[0], second[0]) && apart(first[1], second[1]))
        });
        let ports_exist = self.io_checks.iter().all(|check| {
            check.public.fits(u64::from(self.public_words))
                && check.chip_ports.iter().all(|port| {
                    self.regions
                        .get(to_index(port.region))
                        .is_some_and(|region| {
                            port.invocation < region.invocations
                                && to_index(port.port) < region.chip.io.len()
                        })
                })
        });
        chips_fit
            && regions_placed
            && regions_apart
            && ports_exist
            && self.io_checks.len() <= 1 << self.copy_log
    }

    /// The system as JSON, in the field names of the specification's structures. A bit
    /// reference is `{"word": w, "bit": b}`. An operand's constant is an integer up to
    /// 2^64 − 1: exact for readers with arbitrary-precision numbers, as Lean's are, but not
    /// for readers that use doubles.
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "{{\"publicWords\":{},\"wordLog\":{},\"gateLog\":{},\"copyLog\":{},\"regions\":[",
            self.public_words, self.word_log, self.gate_log, self.copy_log
        ));
        for (index, region) in self.regions.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            let chip = &region.chip;
            out.push_str(&format!(
                "{{\"chip\":{{\"name\":\"{}\",\"wordLog\":{},\"gateLog\":{},\"numIO\":{}",
                chip.name,
                chip.word_log,
                chip.gate_log,
                chip.io.len()
            ));
            for (name, operands) in [
                ("a", &chip.a),
                ("b", &chip.b),
                ("c", &chip.c),
                ("io", &chip.io),
            ] {
                out.push_str(&format!(",\"{name}\":"));
                push_operands(&mut out, operands);
            }
            out.push_str(&format!(
                "}},\"invocations\":{},\"wordBase\":{},\"gateBase\":{}}}",
                region.invocations, region.word_base, region.gate_base
            ));
        }
        out.push_str("],\"ioChecks\":[");
        for (index, check) in self.io_checks.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            out.push_str("{\"chipPorts\":[");
            for (position, port) in check.chip_ports.iter().enumerate() {
                if position > 0 {
                    out.push(',');
                }
                out.push_str(&format!(
                    "{{\"region\":{},\"inv\":{},\"port\":{}}}",
                    port.region, port.invocation, port.port
                ));
            }
            out.push_str("],\"pub\":");
            push_operand(&mut out, &check.public);
            out.push('}');
        }
        out.push_str("]}");
        out
    }
}

fn push_operands(out: &mut String, operands: &[Operand]) {
    out.push('[');
    for (index, operand) in operands.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        push_operand(out, operand);
    }
    out.push(']');
}

/// `{"lanes":[[{"word":w,"bit":b},…],…],"const":constant}`.
fn push_operand(out: &mut String, operand: &Operand) {
    out.push_str("{\"lanes\":[");
    for (lane, bits) in operand.lanes.iter().enumerate() {
        if lane > 0 {
            out.push(',');
        }
        out.push('[');
        for (index, reference) in bits.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            out.push_str(&format!(
                "{{\"word\":{},\"bit\":{}}}",
                reference.word, reference.bit
            ));
        }
        out.push(']');
    }
    out.push_str(&format!("],\"const\":{}}}", operand.constant));
}

/// One region's invocation as a chip without ports: each AND row at its gate and lane, reading
/// the words of the invocation's columns.
fn chip(name: String, gates: &GateList, layout: &ChipLayout) -> Chip {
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
                operand.lanes[lane] = form
                    .columns
                    .iter()
                    .map(|&column| BitRef::column(column))
                    .collect();
                operand.constant |= u64::from(form.constant) << lane;
            }
        }
    }
    let [a, b, c] = sides;
    Chip {
        name,
        word_log: layout.column_bits() - WORD_BITS,
        gate_log: layout.and_row_bits - WORD_BITS,
        a,
        b,
        c,
        io: Vec::new(),
    }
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
/// [`Chip::check`] reads.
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
    use super::*;
    use crate::ir::ChipBuilder;
    use crate::statement::{CallInputs, Statement, StatementBuilder};
    use crate::witness::StatementInputs;

    /// Two invocations of a chip with an addition, a constant, a rotation, a broadcast and
    /// an AND, so its rows have constants and every kind of expression.
    fn two_invocations() -> (Statement, PublicValues, StatementWitness) {
        let mut chip = ChipBuilder::new();
        let x = chip.input("x", 32);
        let y = chip.input("y", 32);
        let bit = chip.input("bit", 1);
        let key = chip.constant(32, 0x9e37_79b9);
        let sum = chip.wrapping_add(x, y);
        let mixed = chip.xor(sum, key);
        let mixed = chip.rotate_right(mixed, 7);
        let mask = chip.broadcast(bit, 32);
        let masked = chip.and(mixed, mask);
        chip.output("masked", masked);
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("test", chip.finish());
        let [x, y] = builder.private_input(32);
        let [bit] = builder.private_input(1);
        let first = builder.call(
            region,
            CallInputs::new()
                .input("x", x)
                .input("y", y)
                .input("bit", bit),
        );
        let second = builder.call(
            region,
            CallInputs::new()
                .input("x", first.output("masked"))
                .input("y", x)
                .input("bit", bit),
        );
        builder.public_output(&[second.output("masked")]);
        let statement = builder.finish();
        let mut inputs = StatementInputs::new(&statement);
        inputs.set(x, 0x0123_4567);
        inputs.set(y, 0x89ab_cdef);
        inputs.set(bit, 1);
        let (witness, public) = StatementWitness::generate(&statement, &inputs).unwrap();
        (statement, public, witness)
    }

    /// The JSON parses, has the specification's field names and the system's values, and
    /// keeps a constant of 64 set bits exactly.
    #[test]
    fn the_json_has_the_specification_s_fields_and_values() {
        let (statement, _, _) = two_invocations();
        let system = statement.chip_system();
        let json: serde_json::Value = serde_json::from_str(&system.to_json()).unwrap();
        assert_eq!(json["publicWords"], system.public_words);
        assert_eq!(json["wordLog"], system.word_log);
        assert_eq!(json["gateLog"], system.gate_log);
        assert_eq!(json["copyLog"], system.copy_log);
        let region = &json["regions"][0];
        let chip = &system.regions[0].chip;
        assert_eq!(region["chip"]["name"], "test");
        assert_eq!(region["chip"]["numIO"], chip.io.len());
        assert_eq!(region["invocations"], system.regions[0].invocations);
        let gate = (0..chip.a.len())
            .find(|&gate| chip.a[gate].lanes.iter().any(|lane| !lane.is_empty()))
            .unwrap();
        let lane = chip.a[gate]
            .lanes
            .iter()
            .position(|lane| !lane.is_empty())
            .unwrap();
        let reference = chip.a[gate].lanes[lane][0];
        let json_reference = &region["chip"]["a"][gate]["lanes"][lane][0];
        assert_eq!(json_reference["word"], reference.word);
        assert_eq!(json_reference["bit"], reference.bit);
        let check = &json["ioChecks"][0];
        assert_eq!(
            json["ioChecks"].as_array().unwrap().len(),
            system.io_checks.len()
        );
        assert_eq!(
            check["chipPorts"][0]["inv"],
            system.io_checks[0].chip_ports[0].invocation
        );
        assert!(check["pub"]["const"].is_u64());

        let mut constant = Operand::zero();
        constant.constant = u64::MAX;
        let mut out = String::new();
        push_operand(&mut out, &constant);
        let parsed: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(parsed["const"].as_u64(), Some(u64::MAX));
    }

    /// The conditions `is_well_formed` checks are the ones the specification proves
    /// satisfaction under, so a system that breaks one must not pass.
    #[test]
    fn overlapping_invocations_are_not_well_formed() {
        let (statement, _, _) = two_invocations();
        let mut system = statement.chip_system().clone();
        system.regions.push(system.regions[0].clone());
        assert!(!system.is_well_formed());
    }
}
