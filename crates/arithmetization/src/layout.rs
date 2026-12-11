//! Layout: the column of every committed bit and the row of every R1CS row.
//!
//! Columns and rows are laid out alike, and an index is built from fields, lowest first:
//! position inside an invocation, invocation, region.
//!
//! - Inside an invocation, committed vectors, and the rows of AND constraints, are placed in
//!   order, each at the next multiple of its width, a power of two of at most 64. So none
//!   crosses a 64-bit word, and two 32-bit vectors share a word as its low and high halves.
//!   An invocation is rounded up to a power of two, and to at least one 64-bit word.
//! - A region's invocations sit one after another, aligned to one invocation. Regions are
//!   placed largest invocation first, each at the next multiple of its invocation size, so
//!   every region is aligned. Only the total is rounded up to a power of two.
//!
//! A word of 64 columns is a word of the chip system's witness, and 64 rows are one of its
//! gates.

use crate::description::RegionId;
use crate::ir::{CommittedId, ExpressionId, GateList};
use crate::statement::Region;

const SLOT_TOO_LARGE: &str = "an invocation's columns or rows do not fit in u32";
const STATEMENT_TOO_LARGE: &str = "a statement's columns or rows do not fit in u64";

/// The fewest index bits an invocation has: one 64-bit word.
pub(crate) const WORD_BITS: u32 = 6;

/// Where one invocation's committed vectors and rows go, relative to the start of the invocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ChipLayout {
    committed_columns: Vec<u32>,
    column_bits: u32,
    /// The first row of each AND constraint, in program order.
    pub(crate) and_rows: Vec<u32>,
    /// log2 of the invocation's rows.
    pub(crate) and_row_bits: u32,
}

impl ChipLayout {
    /// Lays out one invocation of `gates`.
    ///
    /// # Panics
    ///
    /// Panics if the invocation does not fit in `u32`, which a chip never does.
    pub(crate) fn new(gates: &GateList) -> Self {
        let width = |id: ExpressionId| gates.expressions[id.index()].width;
        let (committed_columns, column_bits) =
            place(gates.committed_widths().iter().copied()).expect(SLOT_TOO_LARGE);
        let (and_rows, and_row_bits) =
            place(gates.and_constraints().iter().map(|c| width(c.a))).expect(SLOT_TOO_LARGE);
        Self {
            committed_columns,
            column_bits,
            and_rows,
            and_row_bits,
        }
    }

    /// The column of bit 0 of a committed vector. Its other bits follow.
    ///
    /// # Panics
    ///
    /// Panics if `committed` is not a committed vector of the gate list.
    pub(crate) fn column(&self, committed: CommittedId) -> u32 {
        self.committed_columns[committed.index()]
    }

    /// log2 of the invocation's columns.
    pub(crate) fn column_bits(&self) -> u32 {
        self.column_bits
    }
}

/// Places blocks of the given widths, each at the next multiple of its width. Returns the
/// start of each and log2 of the total, at least [`WORD_BITS`], or `None` if it does not
/// fit in `u32`.
fn place(widths: impl Iterator<Item = u32>) -> Option<(Vec<u32>, u32)> {
    let mut cursor: u32 = 0;
    let starts = widths
        .map(|width| {
            let start = cursor.checked_next_multiple_of(width)?;
            cursor = start.checked_add(width)?;
            Some(start)
        })
        .collect::<Option<_>>()?;
    let bits = cursor
        .checked_next_power_of_two()?
        .trailing_zeros()
        .max(WORD_BITS);
    Some((starts, bits))
}

/// Where one region's invocations go in the statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RegionLayout {
    /// The layout of the region's chip, the same in each invocation.
    pub(crate) chip: ChipLayout,
    /// The number of invocations.
    pub(crate) invocations: u32,
    /// The first column of the region.
    pub(crate) column_offset: u64,
    /// The first row of the region.
    pub(crate) and_offset: u64,
}

impl RegionLayout {
    /// The column of bit 0 of `committed` in invocation `invocation`.
    ///
    /// # Panics
    ///
    /// Panics if `committed` is not a committed vector of the region's gate list.
    pub(crate) fn column(&self, invocation: u32, committed: CommittedId) -> u64 {
        self.column_offset
            + (u64::from(invocation) << self.chip.column_bits)
            + u64::from(self.chip.column(committed))
    }
}

/// Where every region's columns and rows go, and how many there are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StatementLayout {
    regions: Vec<RegionLayout>,
    column_bits: u32,
    and_row_bits: u32,
}

impl StatementLayout {
    /// Lays out every region.
    ///
    /// # Panics
    ///
    /// Panics if the columns or rows do not fit in `u64`, or an invocation's in `u32`.
    pub(crate) fn new(statement_regions: &[Region]) -> Self {
        let mut regions = Vec::with_capacity(statement_regions.len());
        let (mut column_spans, mut row_spans) = (Vec::new(), Vec::new());
        for region in statement_regions {
            let chip = ChipLayout::new(region.chip.gates());
            column_spans.push(
                Span::invocations(region.invocations, chip.column_bits).expect(STATEMENT_TOO_LARGE),
            );
            row_spans.push(
                Span::invocations(region.invocations, chip.and_row_bits)
                    .expect(STATEMENT_TOO_LARGE),
            );
            regions.push(RegionLayout {
                chip,
                invocations: region.invocations,
                column_offset: 0,
                and_offset: 0,
            });
        }
        let (column_offsets, column_bits) = place_spans(&column_spans).expect(STATEMENT_TOO_LARGE);
        let (row_offsets, and_row_bits) = place_spans(&row_spans).expect(STATEMENT_TOO_LARGE);
        for ((region, column), row) in regions.iter_mut().zip(column_offsets).zip(row_offsets) {
            region.column_offset = column;
            region.and_offset = row;
        }
        Self {
            regions,
            column_bits,
            and_row_bits,
        }
    }

    /// The layout of one region.
    ///
    /// # Panics
    ///
    /// Panics if `region` is not a region of the statement.
    pub(crate) fn region(&self, region: RegionId) -> &RegionLayout {
        &self.regions[region.index()]
    }

    /// log2 of the statement's columns.
    pub(crate) fn column_bits(&self) -> u32 {
        self.column_bits
    }

    /// log2 of the statement's rows.
    pub(crate) fn and_row_bits(&self) -> u32 {
        self.and_row_bits
    }
}

/// A run of indices to place: `length` of them, starting at a multiple of `2^alignment_bits`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    /// log2 of the alignment.
    alignment_bits: u32,
    /// The number of indices.
    length: u64,
}

impl Span {
    /// `invocations` invocations of `2^invocation_bits` indices each, aligned to one
    /// invocation. Returns `None` if the length overflows `u64`.
    fn invocations(invocations: u32, invocation_bits: u32) -> Option<Self> {
        Some(Self {
            alignment_bits: invocation_bits,
            length: u64::from(invocations).checked_shl(invocation_bits)?,
        })
    }
}

/// Places `spans` in order of alignment, largest first, each at the next multiple of its
/// alignment after the spans placed before it. Returns each span's offset, in the order
/// given, and log2 of the total rounded up to a power of two and to at least every
/// alignment. Returns `None` if the total does not fit in `u64`.
///
/// Every alignment divides every larger one, so a span placed after a larger one starts
/// where that one ends.
fn place_spans(spans: &[Span]) -> Option<(Vec<u64>, u32)> {
    let mut order: Vec<usize> = (0..spans.len()).collect();
    order.sort_by_key(|&i| core::cmp::Reverse(spans[i].alignment_bits));
    let mut offsets = vec![0; spans.len()];
    let mut cursor: u64 = 0;
    for i in order {
        let offset =
            cursor.checked_next_multiple_of(1_u64.checked_shl(spans[i].alignment_bits)?)?;
        offsets[i] = offset;
        cursor = offset.checked_add(spans[i].length)?;
    }
    let widest = spans
        .iter()
        .map(|span| span.alignment_bits)
        .max()
        .unwrap_or(0);
    let bits = cursor
        .checked_next_power_of_two()?
        .trailing_zeros()
        .max(widest);
    Some((offsets, bits))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::description::PublicId;
    use crate::ir::ChipBuilder;
    use crate::statement::{CallInputs, Statement, StatementBuilder, Value};
    use crate::witness::{StatementInputs, StatementWitness};

    /// Vectors of 1, 8 and 64 bits, so that several share a word and one fills it: three
    /// 8-bit additions chained through a private byte, and a 64-bit doubling beside a bit.
    fn mixed_width_statement() -> (Statement, [Value; 3], Vec<PublicId>) {
        let mut bytes = ChipBuilder::new();
        let x = bytes.input("x", 8);
        let y = bytes.input("y", 8);
        let sum = bytes.wrapping_add(x, y);
        bytes.output("sum", sum);
        let mut words = ChipBuilder::new();
        let x = words.input("x", 64);
        let bit = words.input("bit", 1);
        let doubled = words.wrapping_add(x, x);
        words.output("doubled", doubled);
        words.output("same_bit", bit);

        let mut builder = StatementBuilder::new();
        let bytes = builder.add_region("bytes", bytes.finish());
        let words = builder.add_region("words", words.finish());
        let [byte] = builder.private_input(8);
        let [word] = builder.public_input(64);
        let [bit] = builder.private_input(1);
        let pinned = builder.constant(8, 0x5a);
        let mut sum = builder.call(bytes, CallInputs::new().input("x", byte).input("y", pinned));
        for _ in 0..2 {
            sum = builder.call(
                bytes,
                CallInputs::new()
                    .input("x", sum.output("sum"))
                    .input("y", byte),
            );
        }
        let outputs = builder.call(words, CallInputs::new().input("x", word).input("bit", bit));
        let mut ids =
            builder.public_output(&[outputs.output("doubled"), outputs.output("same_bit")]);
        ids.extend(builder.public_output(&[sum.output("sum")]));
        (builder.finish(), [byte, word, bit], ids)
    }

    /// Two committed vectors on one column would be one bit. Vectors aligned to their width
    /// keep every vector inside one word, which the chip system's ports and witness words
    /// assume. Nothing else checks either property.
    #[test]
    fn every_committed_bit_has_its_own_aligned_column() {
        let (statement, _, _) = mixed_width_statement();
        let layout = statement.layout();

        let mut columns = vec![false; 1 << layout.column_bits()];
        for (index, placed) in layout.regions.iter().enumerate() {
            let gates = statement.region(RegionId::from_index(index)).chip.gates();
            for invocation in 0..placed.invocations {
                for (index, &width) in gates.committed_widths().iter().enumerate() {
                    let start = placed.column(invocation, CommittedId::from_index(index));
                    assert!(
                        start.is_multiple_of(u64::from(width)),
                        "a vector is not aligned"
                    );
                    for column in start..start + u64::from(width) {
                        let column = usize::try_from(column).expect("a column fits in usize");
                        assert!(!columns[column], "column {column} is used twice");
                        columns[column] = true;
                    }
                }
            }
        }
    }

    /// The BLAKE3 tests only pack 32-bit and 1-bit vectors. Here vectors share words and fill
    /// them, and an invocation is smaller than a word, so packing, reading back and the chip
    /// system's ports are checked at every width the layout handles.
    #[test]
    fn a_mixed_width_witness_satisfies_the_chip_system() {
        let (statement, [byte, word, bit], ids) = mixed_width_statement();
        let (byte_value, word_value) = (0xc3_u8, 0x8123_4567_89ab_cdef_u64);
        let mut inputs = StatementInputs::new(&statement);
        inputs.set(byte, u64::from(byte_value));
        inputs.set(word, word_value);
        inputs.set(bit, 1);
        let (witness, public) = StatementWitness::generate(&statement, &inputs).unwrap();
        let system = statement.chip_system();
        assert!(system.is_well_formed());
        system.check(&public, &witness).unwrap();

        let sum = (0x5a_u8.wrapping_add(byte_value))
            .wrapping_add(byte_value)
            .wrapping_add(byte_value);
        let expected = [word_value.wrapping_mul(2), 1, u64::from(sum)];
        let values: Vec<u64> = ids.iter().map(|&id| public.value(id)).collect();
        assert_eq!(values, expected);
    }
}
