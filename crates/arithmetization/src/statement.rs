//! A statement, written as calls to regions and linear expressions over their values.
//!
//! A region is one chip stamped into invocations, one per call. Each
//! [`call`](StatementBuilder::call) takes the next invocation of a region, passes it [`Value`]s
//! for its inputs, and returns values for its outputs.
//!
//! A value is a GF(2)-linear expression: an XOR of bit ranges of call outputs, public
//! inputs and private inputs, placed at offsets, plus a constant. The builder's operations
//! ([`xor`](StatementBuilder::xor), [`slice`](StatementBuilder::slice) and
//! [`concat`](StatementBuilder::concat)) only build expressions; no operation adds a
//! constraint. Each input of a call becomes one copy constraint, and so one I/O check of the
//! [`ChipSystem`]: the input vector XOR the expression is zero.
//! [`assert_zero`](StatementBuilder::assert_zero) and
//! [`public_output`](StatementBuilder::public_output) add copy constraints without a call.
//!
//! A private input has no column of its own. It lives in the first call input, in call
//! order, that receives exactly the whole private value, and that use adds no copy
//! constraint. Every other use reads it there, whether it comes before or after that call.
//! So a private input has a valid vector width, a power of two at most 64, and some call
//! takes it whole; a field of another size is a wider private input with its unused bits
//! asserted zero.
//!
//! A statement is flat: there are no calls within calls, and invocations relate only through
//! copy constraints. So every value that passes from one invocation to another, or from the
//! statement's inputs to an invocation, is in some copy constraint, apart from a private
//! input in the invocation it lives in. A check of the statement can follow every value by
//! reading the copy constraints.

use crate::builder_id::BuilderId;
use crate::chip_system::ChipSystem;
use crate::description::{
    CopyConstraint, InvocationVector, Placement, RegionId, places_every_public_bit, range_mask,
};
pub use crate::description::{PublicId, PublicValues, PublicValuesError};
use crate::ir::{Chip, CommittedId, MAX_WIDTH, NamedVector, fits_width, is_valid_width};
use crate::layout::StatementLayout;
use crate::to_index;

/// A position in a statement's list of private inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PrivateId(u32);

impl PrivateId {
    /// This position as a list index.
    pub(crate) fn index(self) -> usize {
        to_index(self.0)
    }
}

/// Where the bits of an expression come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Origin {
    /// A committed vector of an invocation.
    Invocation(InvocationVector),
    /// A public value.
    Public(PublicId),
    /// A private input. Copy constraints read it in the invocation vector it lives in, which
    /// [`StatementBuilder::finish`] substitutes; witness generation reads the prover's value.
    Private(PrivateId),
}

/// A value the prover sets: a whole public or private input word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InputWord {
    Public(PublicId),
    Private(PrivateId),
}

/// A value of up to 64 bits: a handle to a linear expression held by the builder.
///
/// A `Value` holds no data. Operations on [`StatementBuilder`] combine values into new ones.
/// It is only valid with the builder that made it, and with that builder's statement.
#[derive(Clone, Copy, Debug)]
pub struct Value {
    builder: BuilderId,
    width: u32,
    expression: u32,
    input: Option<InputWord>,
}

impl Value {
    /// The number of bits.
    pub fn width(self) -> u32 {
        self.width
    }

    /// The public or private input word this value is, if it is one.
    pub(crate) fn input_word(self) -> Option<InputWord> {
        self.input
    }

    /// The builder that made this value.
    pub(crate) fn builder(self) -> BuilderId {
        self.builder
    }
}

/// A region of a statement under construction, to pass to
/// [`call`](StatementBuilder::call).
///
/// It is only valid with the builder that made it.
#[derive(Clone, Copy, Debug)]
pub struct RegionHandle {
    builder: BuilderId,
    id: RegionId,
}

/// The inputs of one [`call`](StatementBuilder::call), by name.
///
/// A call binds every input of the region's chip exactly once, in any order.
#[derive(Clone, Debug, Default)]
pub struct CallInputs {
    bound: Vec<(String, Value)>,
}

impl CallInputs {
    /// Binds nothing yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// Binds the input `name` to `value`.
    #[must_use]
    pub fn input(mut self, name: &str, value: Value) -> Self {
        self.bound.push((name.to_owned(), value));
        self
    }

    /// Binds the inputs `name_0`, `name_1` and so on to `values`, as
    /// [`ChipBuilder::inputs`](crate::ir::ChipBuilder::inputs) names them.
    #[must_use]
    pub fn inputs(mut self, name: &str, values: &[Value]) -> Self {
        self.bound.extend(
            values
                .iter()
                .enumerate()
                .map(|(index, &value)| (format!("{name}_{index}"), value)),
        );
        self
    }
}

/// The outputs of one [`call`](StatementBuilder::call), by name.
#[derive(Clone, Debug)]
pub struct CallOutputs {
    outputs: Vec<(String, Value)>,
}

impl CallOutputs {
    /// The output `name`.
    ///
    /// # Panics
    ///
    /// Panics if the chip has no output `name`.
    pub fn output(&self, name: &str) -> Value {
        self.outputs
            .iter()
            .find(|(output, _)| output == name)
            .unwrap_or_else(|| panic!("the chip has no output `{name}`"))
            .1
    }

    /// The outputs `name_0` to `name_{N-1}`, as
    /// [`ChipBuilder::outputs`](crate::ir::ChipBuilder::outputs) names them.
    ///
    /// # Panics
    ///
    /// Panics if one of them is missing, or `name_N` exists too.
    pub fn outputs<const N: usize>(&self, name: &str) -> [Value; N] {
        assert!(
            !self
                .outputs
                .iter()
                .any(|(output, _)| *output == format!("{name}_{N}")),
            "the chip has more than {N} outputs `{name}_*`"
        );
        core::array::from_fn(|index| self.output(&format!("{name}_{index}")))
    }
}

/// A linear expression: the XOR of its placements and its constant.
///
/// No source bit is placed twice on one row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LinearExpression {
    pub(crate) width: u32,
    pub(crate) terms: Vec<Placement<Origin>>,
    pub(crate) constant: u64,
}

impl LinearExpression {
    fn constant(width: u32, constant: u64) -> Self {
        Self {
            width,
            terms: Vec::new(),
            constant,
        }
    }

    fn whole(width: u32, origin: Origin) -> Self {
        Self {
            width,
            terms: vec![Placement::whole(origin, width)],
            constant: 0,
        }
    }

    /// Whether every bit has a committed part.
    fn is_wholly_committed(&self) -> bool {
        self.rows_by_kind().0 == range_mask(0, self.width)
    }

    /// The whole private input this expression is, if it is exactly one.
    fn as_whole_private(&self) -> Option<PrivateId> {
        match self.terms.as_slice() {
            [
                Placement {
                    source: Origin::Private(id),
                    source_low: 0,
                    destination_low: 0,
                    length,
                },
            ] if *length == self.width && self.constant == 0 => Some(*id),
            _ => None,
        }
    }

    /// The rows some term touches, by kind of origin: (committed, public). A private input
    /// is committed, in the invocation vector it lives in.
    fn rows_by_kind(&self) -> (u64, u64) {
        self.terms
            .iter()
            .fold((0, 0), |(committed, public), placement| {
                match placement.source {
                    Origin::Invocation(_) | Origin::Private(_) => {
                        (committed | placement.destination_mask(), public)
                    }
                    Origin::Public(_) => (committed, public | placement.destination_mask()),
                }
            })
    }

    /// Whether every bit is zero whatever the sources hold.
    fn is_zero(&self) -> bool {
        self.terms.is_empty() && self.constant == 0
    }

    /// Whether every row with a constant or public bit also has a committed bit, as a copy
    /// constraint needs.
    fn constrains_only_committed_rows(&self) -> bool {
        let (committed_rows, public_rows) = self.rows_by_kind();
        (self.constant | public_rows) & !committed_rows == 0
    }
}

/// XORs away bits placed twice on one row, merges runs of the same source and offset, so each
/// becomes one port of the chip system, and sorts.
fn normalize(terms: Vec<Placement<Origin>>) -> Vec<Placement<Origin>> {
    // One entry per placed bit: (origin, offset, row), with offset = source bit − row.
    let mut bits: Vec<(Origin, i64, u32)> = terms
        .iter()
        .flat_map(|placement| {
            let offset = i64::from(placement.source_low) - i64::from(placement.destination_low);
            (placement.destination_low..placement.destination_low + placement.length)
                .map(move |row| (placement.source, offset, row))
        })
        .collect();
    bits.sort_unstable();
    let mut kept: Vec<(Origin, i64, u32)> = Vec::with_capacity(bits.len());
    for bit in bits {
        if kept.last() == Some(&bit) {
            kept.pop();
        } else {
            kept.push(bit);
        }
    }
    let mut placements: Vec<Placement<Origin>> = Vec::new();
    for (origin, offset, row) in kept {
        let source_low = u32::try_from(i64::from(row) + offset).expect("a source bit is in range");
        match placements.last_mut() {
            Some(last)
                if last.source == origin
                    && last.destination_low + last.length == row
                    && last.source_low + last.length == source_low =>
            {
                last.length += 1;
            }
            _ => placements.push(Placement {
                source: origin,
                source_low,
                destination_low: row,
                length: 1,
            }),
        }
    }
    placements.sort_unstable();
    placements
}

/// Keeps the part of each placement on rows `low..low + width`, moved down by `low`.
fn window(terms: &[Placement<Origin>], low: u32, width: u32) -> Vec<Placement<Origin>> {
    terms
        .iter()
        .filter_map(|placement| {
            let start = placement.destination_low.max(low);
            let end = (placement.destination_low + placement.length).min(low + width);
            (start < end).then(|| Placement {
                source: placement.source,
                source_low: placement.source_low + (start - placement.destination_low),
                destination_low: start - low,
                length: end - start,
            })
        })
        .collect()
}

/// Moves each placement up by `amount` rows.
fn move_up(terms: &[Placement<Origin>], amount: u32) -> impl Iterator<Item = Placement<Origin>> {
    terms.iter().map(move |placement| Placement {
        destination_low: placement.destination_low + amount,
        ..*placement
    })
}

/// Where one input of one invocation gets its value.
#[derive(Clone, Debug)]
pub(crate) enum InputSource {
    /// The private input that lives in this input: the prover's value, with no copy
    /// constraint.
    Private(PrivateId),
    /// An expression, which a copy constraint equates the input with.
    Expression(LinearExpression),
}

/// One chip, with the sources of its invocations' inputs.
#[derive(Clone, Debug)]
pub(crate) struct Region {
    /// The name its chip has in the chip system.
    pub(crate) name: String,
    pub(crate) chip: Chip,
    pub(crate) invocations: u32,
    /// The source of input `i` of invocation `s`, at `s * input_count + i`.
    input_sources: Vec<InputSource>,
}

impl Region {
    /// The source of input `input` of invocation `invocation`.
    pub(crate) fn input_source(&self, invocation: u32, input: usize) -> &InputSource {
        &self.input_sources[to_index(invocation) * self.chip.inputs().len() + input]
    }
}

/// A statement: its [`ChipSystem`], and what the prover needs to generate a witness.
#[derive(Clone, Debug)]
pub struct Statement {
    builder: BuilderId,
    chip_system: ChipSystem,
    /// The width of each public value, by [`PublicId`] position.
    public_widths: Vec<u32>,
    layout: StatementLayout,
    regions: Vec<Region>,
    private_count: usize,
    public_outputs: Vec<(PublicId, LinearExpression)>,
    invocation_order: Vec<(RegionId, u32)>,
}

impl Statement {
    /// The statement as the Lean specification's `ChipSystem`.
    pub fn chip_system(&self) -> &ChipSystem {
        &self.chip_system
    }

    /// The width of each public value, by [`PublicId`] position.
    pub(crate) fn public_widths(&self) -> &[u32] {
        &self.public_widths
    }

    /// The layout of the statement, which witness generation writes through.
    pub(crate) fn layout(&self) -> &StatementLayout {
        &self.layout
    }

    /// The builder that made this statement, whose values its inputs take.
    pub(crate) fn builder(&self) -> BuilderId {
        self.builder
    }

    pub(crate) fn region(&self, id: RegionId) -> &Region {
        &self.regions[id.index()]
    }

    pub(crate) fn private_count(&self) -> usize {
        self.private_count
    }

    pub(crate) fn public_outputs(&self) -> &[(PublicId, LinearExpression)] {
        &self.public_outputs
    }

    /// Every invocation, in call order, which puts each after the invocations whose outputs it
    /// reads.
    pub(crate) fn invocation_order(&self) -> &[(RegionId, u32)] {
        &self.invocation_order
    }
}

/// Builds a [`Statement`] from calls.
///
/// Misuse, such as binding an input the chip lacks, a value of the wrong width, or a
/// handle from another builder, panics with a message saying what went wrong.
#[derive(Debug)]
pub struct StatementBuilder {
    id: BuilderId,
    regions: Vec<Region>,
    expressions: Vec<LinearExpression>,
    /// The width of each public value.
    public_widths: Vec<u32>,
    public_outputs: Vec<(PublicId, LinearExpression)>,
    assertions: Vec<LinearExpression>,
    /// For each private input, its width and the call input it lives in, once some call
    /// has taken it whole.
    private_inputs: Vec<(u32, Option<InvocationVector>)>,
    invocation_order: Vec<(RegionId, u32)>,
}

impl Default for StatementBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl StatementBuilder {
    /// A statement with no regions.
    pub fn new() -> Self {
        Self {
            id: BuilderId::fresh(),
            regions: Vec::new(),
            expressions: Vec::new(),
            public_widths: Vec::new(),
            public_outputs: Vec::new(),
            assertions: Vec::new(),
            private_inputs: Vec::new(),
            invocation_order: Vec::new(),
        }
    }

    /// Adds a region of `chip`, with no invocations until it is called. `name` names its chip
    /// in the chip system.
    ///
    /// # Panics
    ///
    /// Panics if `name` is empty or has a character other than an ASCII letter, digit, space,
    /// `_` or `-`.
    pub fn add_region(&mut self, name: &str, chip: Chip) -> RegionHandle {
        assert!(
            !name.is_empty()
                && name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, ' ' | '_' | '-')),
            "a region's name is ASCII letters, digits, spaces, `_` and `-`"
        );
        let id = RegionId::from_index(self.regions.len());
        self.regions.push(Region {
            name: name.to_owned(),
            chip,
            invocations: 0,
            input_sources: Vec::new(),
        });
        RegionHandle {
            builder: self.id,
            id,
        }
    }

    /// A public input of `N` words of `width` bits.
    ///
    /// # Panics
    ///
    /// Panics if `width` is not a valid vector width.
    pub fn public_input<const N: usize>(&mut self, width: u32) -> [Value; N] {
        check_vector_width(width);
        core::array::from_fn(|_| {
            let id = self.add_public(width);
            self.value(
                LinearExpression::whole(width, Origin::Public(id)),
                Some(InputWord::Public(id)),
            )
        })
    }

    /// A private input of `N` words of `width` bits, which the prover fills.
    ///
    /// # Panics
    ///
    /// Panics if `width` is not a valid vector width.
    pub fn private_input<const N: usize>(&mut self, width: u32) -> [Value; N] {
        check_vector_width(width);
        core::array::from_fn(|_| {
            let id = PrivateId(
                u32::try_from(self.private_inputs.len()).expect("too many private inputs"),
            );
            self.private_inputs.push((width, None));
            self.value(
                LinearExpression::whole(width, Origin::Private(id)),
                Some(InputWord::Private(id)),
            )
        })
    }

    /// The constant `value`, of `width` bits.
    ///
    /// # Panics
    ///
    /// Panics if `width` is 0 or above 64, or `value` does not fit in it.
    pub fn constant(&mut self, width: u32, value: u64) -> Value {
        check_value_width(width);
        assert!(
            fits_width(value, width),
            "the constant does not fit in the width"
        );
        self.value(LinearExpression::constant(width, value), None)
    }

    /// `a ⊕ b`.
    ///
    /// # Panics
    ///
    /// Panics if the widths differ.
    pub fn xor(&mut self, a: Value, b: Value) -> Value {
        assert_eq!(a.width, b.width, "XOR needs equal widths");
        let (a, b) = (self.expression(a), self.expression(b));
        let mut terms = a.terms.clone();
        terms.extend(b.terms.iter().copied());
        let expression = LinearExpression {
            width: a.width,
            terms: normalize(terms),
            constant: a.constant ^ b.constant,
        };
        self.value(expression, None)
    }

    /// Bits `low` to `low + width - 1` of `a`, as a value of `width` bits.
    ///
    /// # Panics
    ///
    /// Panics if the range is empty or does not fit in `a`.
    pub fn slice(&mut self, a: Value, low: u32, width: u32) -> Value {
        assert!(
            width >= 1 && low.checked_add(width).is_some_and(|end| end <= a.width),
            "the slice does not fit in the value"
        );
        let a = self.expression(a);
        let expression = LinearExpression {
            width,
            terms: window(&a.terms, low, width),
            constant: (a.constant >> low) & range_mask(0, width),
        };
        self.value(expression, None)
    }

    /// A value of `width` bits holding each part at its offset, and zero elsewhere.
    ///
    /// The parts' ranges must be disjoint, so the result is also their sum as integers. Use
    /// this, not [`xor`](Self::xor), for fields that an integer sum combines.
    ///
    /// # Panics
    ///
    /// Panics if `width` is 0 or above 64, a part does not fit, or two parts overlap.
    pub fn concat(&mut self, width: u32, parts: &[(Value, u32)]) -> Value {
        check_value_width(width);
        let mut occupied = 0_u64;
        let mut terms = Vec::new();
        let mut constant = 0;
        for &(part, at) in parts {
            assert!(
                at.checked_add(part.width).is_some_and(|end| end <= width),
                "a part does not fit in the width"
            );
            let range = range_mask(at, part.width);
            assert!(occupied & range == 0, "two parts overlap");
            occupied |= range;
            let part = self.expression(part);
            terms.extend(move_up(&part.terms, at));
            constant |= part.constant << at;
        }
        let expression = LinearExpression {
            width,
            terms: normalize(terms),
            constant,
        };
        self.value(expression, None)
    }

    /// A value of `width` bits, each a copy of `bit`.
    ///
    /// # Panics
    ///
    /// Panics if `bit` is not 1 bit wide, or `width` is 0 or above 64.
    pub fn broadcast(&mut self, bit: Value, width: u32) -> Value {
        assert_eq!(bit.width, 1, "only a single bit can be broadcast");
        let copies: Vec<(Value, u32)> = (0..width).map(|at| (bit, at)).collect();
        self.concat(width, &copies)
    }

    /// Constrains every bit of `value` to zero. A value that is identically zero needs no
    /// copy constraint, so asserting it adds none.
    ///
    /// # Panics
    ///
    /// Panics if a bit has a constant or public part but no committed part, so it would
    /// constrain constants or public values alone.
    pub fn assert_zero(&mut self, value: Value) {
        let expression = self.expression(value);
        if expression.is_zero() {
            return;
        }
        assert!(
            expression.constrains_only_committed_rows(),
            "{UNCOMMITTED_ASSERTION}"
        );
        let expression = expression.clone();
        self.assertions.push(expression);
    }

    /// Constrains `a` and `b` to be equal.
    ///
    /// # Panics
    ///
    /// Panics as [`xor`](Self::xor) and [`assert_zero`](Self::assert_zero) do.
    pub fn assert_equal(&mut self, a: Value, b: Value) {
        let difference = self.xor(a, b);
        self.assert_zero(difference);
    }

    /// Takes the next invocation of `region`, relates its inputs to `inputs`, and returns its
    /// outputs.
    ///
    /// Each input becomes one copy constraint of its width, in the chip's declaration
    /// order, except the first to receive a whole private input, which is free: the private
    /// input lives there.
    ///
    /// # Panics
    ///
    /// Panics if `inputs` does not bind every input exactly once, or binds a name the
    /// chip does not have, or a width does not match. Also panics if one call reads its
    /// own invocation (an input reads a private input that lives in another input of the same
    /// call).
    pub fn call(&mut self, region: RegionHandle, inputs: CallInputs) -> CallOutputs {
        assert_eq!(
            region.builder, self.id,
            "the region belongs to another builder"
        );
        let chip = &self.regions[region.id.index()].chip;
        for (index, (name, _)) in inputs.bound.iter().enumerate() {
            assert!(
                chip.inputs().iter().any(|named| named.name == *name),
                "the chip has no input `{name}`"
            );
            assert!(
                inputs.bound[..index].iter().all(|(other, _)| other != name),
                "the call binds the input `{name}` twice"
            );
        }
        let ordered: Vec<Value> = chip
            .inputs()
            .iter()
            .map(|named| {
                inputs
                    .bound
                    .iter()
                    .find(|(name, _)| *name == named.name)
                    .unwrap_or_else(|| panic!("the call does not bind the input `{}`", named.name))
                    .1
            })
            .collect();
        let names: Vec<String> = chip
            .outputs()
            .iter()
            .map(|named| named.name.clone())
            .collect();
        let values = self.call_in_order(region.id, &ordered);
        CallOutputs {
            outputs: names.into_iter().zip(values).collect(),
        }
    }

    /// [`call`](Self::call), after it has checked the region's builder and bound one value
    /// per input: `inputs` and the result in declaration order.
    fn call_in_order(&mut self, region: RegionId, inputs: &[Value]) -> Vec<Value> {
        let chip = &self.regions[region.index()].chip;
        for (value, named) in inputs.iter().zip(chip.inputs()) {
            assert_eq!(
                value.width,
                gates_width(chip, named.committed),
                "the input `{}` has the wrong width",
                named.name
            );
        }
        let invocation = self.regions[region.index()].invocations;
        let invocation_vector = |committed| InvocationVector {
            region,
            invocation,
            committed,
        };
        let named_vectors = |list: &[NamedVector]| -> Vec<(InvocationVector, u32)> {
            list.iter()
                .map(|named| {
                    let width = gates_width(chip, named.committed);
                    (invocation_vector(named.committed), width)
                })
                .collect()
        };
        let targets = named_vectors(chip.inputs());
        let outputs = named_vectors(chip.outputs());

        let mut sources = Vec::with_capacity(inputs.len());
        for (&value, &(target, _)) in inputs.iter().zip(&targets) {
            let expression = self.expression(value);
            let first_whole_use = expression.as_whole_private().filter(|id| {
                let (private_width, home) = self.private_inputs[id.index()];
                private_width == value.width && home.is_none()
            });
            let source = match first_whole_use {
                Some(id) => {
                    self.private_inputs[id.index()].1 = Some(target);
                    InputSource::Private(id)
                }
                None => InputSource::Expression(expression.clone()),
            };
            sources.push(source);
        }
        // Outputs of this invocation do not exist yet, so only a private input can live in it.
        // Every one that does has its home by now.
        let lives_in_this_invocation = |origin| match origin {
            Origin::Private(id) => self.private_inputs[id.index()]
                .1
                .is_some_and(|home| (home.region, home.invocation) == (region, invocation)),
            Origin::Invocation(_) | Origin::Public(_) => false,
        };
        for source in &sources {
            if let InputSource::Expression(expression) = source {
                assert!(
                    !expression
                        .terms
                        .iter()
                        .any(|placement| lives_in_this_invocation(placement.source)),
                    "a call reads its own invocation: an input reads a private input that lives in \
                     another input of the same call"
                );
            }
        }
        let entry = &mut self.regions[region.index()];
        entry.input_sources.extend(sources);
        entry.invocations = invocation.checked_add(1).expect("too many invocations");
        self.invocation_order.push((region, invocation));
        outputs
            .into_iter()
            .map(|(vector, width)| {
                self.value(
                    LinearExpression::whole(width, Origin::Invocation(vector)),
                    None,
                )
            })
            .collect()
    }

    /// Makes each value public. Returns their positions in the public values.
    ///
    /// # Panics
    ///
    /// Panics if a value's width is not a valid vector width, or a value has a bit that no
    /// committed bit determines.
    pub fn public_output(&mut self, values: &[Value]) -> Vec<PublicId> {
        values
            .iter()
            .map(|&value| {
                check_vector_width(value.width);
                let expression = self.expression(value).clone();
                assert!(
                    expression.is_wholly_committed(),
                    "{UNCOMMITTED_PUBLIC_OUTPUT}"
                );
                let id = self.add_public(value.width);
                self.public_outputs.push((id, expression));
                id
            })
            .collect()
    }

    /// Finishes the statement.
    ///
    /// # Panics
    ///
    /// Panics if a region is never called, no call takes some private input whole, or a bit
    /// of a public input is placed in no copy constraint. Panics as
    /// [`assert_zero`](Self::assert_zero) and [`public_output`](Self::public_output) do if
    /// their condition fails once each private input is read where it lives, which can
    /// cancel it against an output of the same invocation.
    pub fn finish(self) -> Statement {
        assert!(
            self.regions.iter().all(|region| region.invocations > 0),
            "a region is never called"
        );
        assert!(
            self.private_inputs.iter().all(|(_, home)| home.is_some()),
            "a private input is never passed whole to a call"
        );
        let mut copy_constraints = Vec::new();
        for &(id, invocation) in &self.invocation_order {
            let region = &self.regions[id.index()];
            let target = |committed| InvocationVector {
                region: id,
                invocation,
                committed,
            };
            // Every bit of every input is constrained: the input a private input lives in is
            // the prover's value, and any other input's copy constraint places the whole
            // input, which nothing cancels because no expression reads the invocation being called.
            for (input, named) in region.chip.inputs().iter().enumerate() {
                if let InputSource::Expression(expression) = region.input_source(invocation, input)
                {
                    let width = gates_width(&region.chip, named.committed);
                    let expression = self.resolve(expression);
                    let mut terms = expression.terms;
                    terms.push(Placement::whole(
                        Origin::Invocation(target(named.committed)),
                        width,
                    ));
                    copy_constraints.push(copy_constraint(normalize(terms), expression.constant));
                }
            }
        }
        for (public, expression) in &self.public_outputs {
            let expression = self.resolve(expression);
            assert!(
                expression.is_wholly_committed(),
                "{UNCOMMITTED_PUBLIC_OUTPUT}"
            );
            let mut terms = expression.terms;
            terms.push(Placement::whole(Origin::Public(*public), expression.width));
            copy_constraints.push(copy_constraint(normalize(terms), expression.constant));
        }
        for expression in &self.assertions {
            let expression = self.resolve(expression);
            if expression.is_zero() {
                continue;
            }
            assert!(
                expression.constrains_only_committed_rows(),
                "{UNCOMMITTED_ASSERTION}"
            );
            copy_constraints.push(copy_constraint(expression.terms, expression.constant));
        }

        assert!(
            places_every_public_bit(&copy_constraints, &self.public_widths),
            "a bit of a public input is placed in no copy constraint"
        );
        let layout = StatementLayout::new(&self.regions);
        let chip_system = ChipSystem::new(
            &self.regions,
            &layout,
            &copy_constraints,
            self.public_widths.len(),
        );
        assert!(
            chip_system.is_well_formed(),
            "the builder made a malformed chip system"
        );
        Statement {
            builder: self.id,
            chip_system,
            public_widths: self.public_widths,
            layout,
            regions: self.regions,
            private_count: self.private_inputs.len(),
            public_outputs: self.public_outputs,
            invocation_order: self.invocation_order,
        }
    }

    fn add_public(&mut self, width: u32) -> PublicId {
        let id = PublicId::from_index(self.public_widths.len());
        self.public_widths.push(width);
        id
    }

    fn value(&mut self, expression: LinearExpression, input: Option<InputWord>) -> Value {
        let width = expression.width;
        let index = u32::try_from(self.expressions.len()).expect("too many values");
        self.expressions.push(expression);
        Value {
            builder: self.id,
            width,
            expression: index,
            input,
        }
    }

    fn expression(&self, value: Value) -> &LinearExpression {
        assert_eq!(
            value.builder, self.id,
            "the value belongs to another builder"
        );
        &self.expressions[to_index(value.expression)]
    }

    /// `expression` with every private input replaced by the invocation vector it lives in.
    ///
    /// # Panics
    ///
    /// Panics if a private input has no home yet.
    fn resolve(&self, expression: &LinearExpression) -> LinearExpression {
        let terms = expression
            .terms
            .iter()
            .map(|placement| {
                let source = match placement.source {
                    Origin::Private(id) => Origin::Invocation(
                        self.private_inputs[id.index()]
                            .1
                            .expect("finish checks that every private input has a home"),
                    ),
                    origin => origin,
                };
                placement.with_source(source)
            })
            .collect();
        LinearExpression {
            width: expression.width,
            terms: normalize(terms),
            constant: expression.constant,
        }
    }
}

const UNCOMMITTED_ASSERTION: &str = "a bit of the asserted value has no committed part";
const UNCOMMITTED_PUBLIC_OUTPUT: &str =
    "every bit of a public output must depend on a committed bit";

/// A copy constraint from normalized `terms`, split into its committed and public placements.
fn copy_constraint(terms: Vec<Placement<Origin>>, constant: u64) -> CopyConstraint {
    let mut committed = Vec::new();
    let mut public = Vec::new();
    for placement in terms {
        match placement.source {
            Origin::Invocation(vector) => committed.push(placement.with_source(vector)),
            Origin::Public(id) => public.push(placement.with_source(id)),
            Origin::Private(_) => {
                unreachable!("copy constraints are built from resolved expressions")
            }
        }
    }
    CopyConstraint {
        committed,
        public,
        constant,
    }
}

fn gates_width(chip: &Chip, committed: CommittedId) -> u32 {
    chip.gates().committed_width(committed)
}

fn check_vector_width(width: u32) {
    assert!(
        is_valid_width(width),
        "a public or private value's width is a power of two, at most 64"
    );
}

fn check_value_width(width: u32) {
    assert!(
        (1..=MAX_WIDTH).contains(&width),
        "a value's width is 1 to 64"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::ChipBuilder;

    /// A chip with one input of `width` bits and no constraints.
    fn identity_chip(width: u32) -> Chip {
        let mut builder = ChipBuilder::new();
        builder.input("value", width);
        builder.finish()
    }

    /// A slice that starts at bit 0 looks like the whole value; it must not become its home.
    #[test]
    #[should_panic(expected = "a private input is never passed whole to a call")]
    fn rejects_a_private_input_that_no_call_takes_whole() {
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("identity", identity_chip(8));
        let [word] = builder.private_input(16);
        let low = builder.slice(word, 0, 8);
        builder.call(region, CallInputs::new().input("value", low));
        let high = builder.slice(word, 8, 8);
        builder.call(region, CallInputs::new().input("value", high));
        builder.finish();
    }

    /// The input that reads the private input comes before the one it lives in.
    #[test]
    #[should_panic(expected = "a call reads its own invocation")]
    fn rejects_a_call_that_reads_a_private_input_living_in_its_own_invocation() {
        let mut chip = ChipBuilder::new();
        chip.input("first", 8);
        chip.input("second", 8);
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("test", chip.finish());
        let [byte] = builder.private_input(8);
        let one = builder.constant(8, 1);
        let flipped = builder.xor(byte, one);
        builder.call(
            region,
            CallInputs::new()
                .input("first", flipped)
                .input("second", byte),
        );
    }

    #[test]
    #[should_panic(expected = "the value belongs to another builder")]
    fn rejects_a_value_from_another_builder() {
        let mut first = StatementBuilder::new();
        let mut second = StatementBuilder::new();
        let region = second.add_region("identity", identity_chip(8));
        let [byte] = first.private_input(8);
        second.call(region, CallInputs::new().input("value", byte));
    }

    #[test]
    #[should_panic(expected = "a bit of a public input is placed in no copy constraint")]
    fn rejects_a_public_input_that_nothing_consumes() {
        let mut builder = StatementBuilder::new();
        let _: [Value; 1] = builder.public_input(32);
        builder.finish();
    }

    #[test]
    #[should_panic(expected = "a bit of a public input is placed in no copy constraint")]
    fn rejects_a_public_input_of_which_only_a_slice_is_used() {
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("identity", identity_chip(8));
        let [word] = builder.public_input(16);
        let low = builder.slice(word, 0, 8);
        builder.call(region, CallInputs::new().input("value", low));
        builder.finish();
    }

    /// A public value of another width would not fit one public word.
    #[test]
    #[should_panic(expected = "a public or private value's width is a power of two, at most 64")]
    fn rejects_a_public_output_of_an_invalid_width() {
        let mut chip = ChipBuilder::new();
        let x = chip.input("x", 16);
        chip.output("x_out", x);
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("test", chip.finish());
        let [x] = builder.private_input(16);
        let output = builder
            .call(region, CallInputs::new().input("x", x))
            .output("x_out");
        let field = builder.slice(output, 0, 13);
        builder.public_output(&[field]);
    }

    #[test]
    #[should_panic(expected = "a bit of the asserted value has no committed part")]
    fn rejects_an_assertion_on_constants_alone() {
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("identity", identity_chip(8));
        let [byte] = builder.private_input(8);
        builder.call(region, CallInputs::new().input("value", byte));
        let one = builder.constant(8, 1);
        let value = builder.concat(16, &[(byte, 0), (one, 8)]);
        builder.assert_zero(value);
    }

    #[test]
    #[should_panic(expected = "the chip has no input `valeu`")]
    fn rejects_a_call_that_binds_a_name_the_chip_lacks() {
        let mut builder = StatementBuilder::new();
        let region = builder.add_region("identity", identity_chip(8));
        let [byte] = builder.private_input(8);
        builder.call(region, CallInputs::new().input("valeu", byte));
    }

    #[test]
    fn normal_form_cancels_and_merges() {
        let vector = InvocationVector {
            region: RegionId(0),
            invocation: 0,
            committed: CommittedId(1),
        };
        let origin = Origin::Invocation(vector);
        let piece = |source_low, destination_low, length| Placement {
            source: origin,
            source_low,
            destination_low,
            length,
        };
        // Bits 0..8 and 8..16 at the same offset merge; a placement XORed with itself goes.
        assert_eq!(
            normalize(vec![
                piece(0, 4, 8),
                piece(8, 12, 8),
                piece(3, 0, 2),
                piece(3, 0, 2)
            ]),
            vec![piece(0, 4, 16)]
        );
        // Overlap cancels only the shared bits: rows 2..4 remain.
        assert_eq!(
            normalize(vec![piece(0, 0, 4), piece(0, 0, 2)]),
            vec![piece(2, 2, 2)]
        );
    }
}
