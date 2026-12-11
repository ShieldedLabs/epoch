//! Layout: the column of every committed bit and the row of every R1CS row.
//!
//! Columns and rows are laid out alike, and an index is built from fields, lowest first:
//! position inside a slot, slot, region.
//!
//! - Inside a slot, committed vectors, and the rows of AND constraints, are placed in order,
//!   each at the next multiple of its width, a power of two of at most 64. So none crosses a
//!   64-bit word, and two 32-bit vectors share a word as its low and high halves. A slot is
//!   rounded up to a power of two, and to at least one 64-bit word.
//! - Each chiplet is a region of its slots, one after another, aligned to one slot. Regions
//!   are placed largest slot first, each at the next multiple of its slot, so every region
//!   is aligned. Only the total is rounded up to a power of two.
//!
//! A word of 64 columns is a word of the chip system's witness, and 64 rows are one of its
//! gates.

use crate::description::ChipletId;
use crate::ir::{CommittedId, ExpressionId, GateList};
use crate::statement::Chiplet;

/// The fewest index bits a slot has: one 64-bit word.
pub(crate) const WORD_BITS: u32 = 6;

/// Where one slot's committed vectors and rows go, relative to the start of the slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SlotLayout {
    committed_columns: Vec<u32>,
    column_bits: u32,
    /// The first row of each AND constraint, in program order.
    pub(crate) and_rows: Vec<u32>,
    /// log2 of the slot's rows.
    pub(crate) and_row_bits: u32,
}

impl SlotLayout {
    /// Lays out one slot of `gates`.
    ///
    /// # Panics
    ///
    /// Panics if the slot does not fit in `u32`, which a subcircuit never does.
    pub(crate) fn new(gates: &GateList) -> Self {
        Self::checked(gates).expect("a slot fits in u32")
    }

    /// Lays out one slot of `gates`, or returns `None` if it does not fit in `u32`.
    fn checked(gates: &GateList) -> Option<Self> {
        let width = |id: ExpressionId| gates.expressions[id.index()].width;
        let (committed_columns, column_bits) = place(gates.committed_widths().iter().copied())?;
        let (and_rows, and_row_bits) = place(gates.and_constraints().iter().map(|c| width(c.a)))?;
        Some(Self {
            committed_columns,
            column_bits,
            and_rows,
            and_row_bits,
        })
    }

    /// The column of bit 0 of a committed vector. Its other bits follow.
    ///
    /// # Panics
    ///
    /// Panics if `committed` is not a committed vector of the gate list.
    pub(crate) fn column(&self, committed: CommittedId) -> u32 {
        self.committed_columns[committed.index()]
    }

    /// log2 of the slot's columns.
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

/// Where one chiplet's slots go in the statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ChipletLayout {
    /// The layout of each slot.
    pub(crate) slot: SlotLayout,
    /// The number of slots.
    pub(crate) slots: u32,
    /// The first column of the chiplet's region.
    pub(crate) column_offset: u64,
    /// The first row of the chiplet's region.
    pub(crate) and_offset: u64,
}

impl ChipletLayout {
    /// The column of bit 0 of `committed` in slot `slot`.
    ///
    /// # Panics
    ///
    /// Panics if `committed` is not a committed vector of the chiplet's gate list.
    pub(crate) fn column(&self, slot: u32, committed: CommittedId) -> u64 {
        self.column_offset
            + (u64::from(slot) << self.slot.column_bits)
            + u64::from(self.slot.column(committed))
    }
}

/// Where every chiplet's columns and rows go, and how many there are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StatementLayout {
    chiplets: Vec<ChipletLayout>,
    column_bits: u32,
    and_row_bits: u32,
}

impl StatementLayout {
    /// Lays out every chiplet.
    ///
    /// # Panics
    ///
    /// Panics if the columns or rows do not fit in `u64`, or a slot's in `u32`.
    pub(crate) fn new(chiplets: &[Chiplet]) -> Self {
        Self::checked(chiplets).expect("a statement is too large")
    }

    /// Lays out every chiplet, or returns `None` if it does not fit.
    fn checked(statement_chiplets: &[Chiplet]) -> Option<Self> {
        let mut chiplets = Vec::with_capacity(statement_chiplets.len());
        let (mut column_regions, mut row_regions) = (Vec::new(), Vec::new());
        for chiplet in statement_chiplets {
            let slot = SlotLayout::checked(chiplet.subcircuit.gates())?;
            column_regions.push(Region::slots(chiplet.slots, slot.column_bits)?);
            row_regions.push(Region::slots(chiplet.slots, slot.and_row_bits)?);
            chiplets.push(ChipletLayout {
                slot,
                slots: chiplet.slots,
                column_offset: 0,
                and_offset: 0,
            });
        }
        let (column_offsets, column_bits) = place_regions(&column_regions)?;
        let (row_offsets, and_row_bits) = place_regions(&row_regions)?;
        for ((chiplet, column), row) in chiplets.iter_mut().zip(column_offsets).zip(row_offsets) {
            chiplet.column_offset = column;
            chiplet.and_offset = row;
        }
        Some(Self {
            chiplets,
            column_bits,
            and_row_bits,
        })
    }

    /// The layout of one chiplet.
    ///
    /// # Panics
    ///
    /// Panics if `chiplet` is not a chiplet of the statement.
    pub(crate) fn chiplet(&self, chiplet: ChipletId) -> &ChipletLayout {
        &self.chiplets[chiplet.index()]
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
struct Region {
    /// log2 of the alignment.
    alignment_bits: u32,
    /// The number of indices.
    length: u64,
}

impl Region {
    /// `slots` slots of `2^slot_bits` indices each, aligned to one slot. Returns `None` if the
    /// length overflows `u64`.
    fn slots(slots: u32, slot_bits: u32) -> Option<Self> {
        Some(Self {
            alignment_bits: slot_bits,
            length: u64::from(slots).checked_shl(slot_bits)?,
        })
    }
}

/// Places `regions` in order of alignment, largest first, each at the next multiple of its
/// alignment after the regions placed before it. Returns each region's offset, in the order
/// given, and log2 of the total rounded up to a power of two and to at least every
/// alignment. Returns `None` if the total does not fit in `u64`.
///
/// Every alignment divides every larger one, so a region placed after a larger one starts
/// where that one ends.
fn place_regions(regions: &[Region]) -> Option<(Vec<u64>, u32)> {
    let mut order: Vec<usize> = (0..regions.len()).collect();
    order.sort_by_key(|&i| core::cmp::Reverse(regions[i].alignment_bits));
    let mut offsets = vec![0; regions.len()];
    let mut cursor: u64 = 0;
    for i in order {
        let offset =
            cursor.checked_next_multiple_of(1_u64.checked_shl(regions[i].alignment_bits)?)?;
        offsets[i] = offset;
        cursor = offset.checked_add(regions[i].length)?;
    }
    let widest = regions
        .iter()
        .map(|region| region.alignment_bits)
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
    use crate::ir::SubcircuitBuilder;
    use crate::statement::{CallInputs, Statement, StatementBuilder, Value};
    use crate::witness::{StatementInputs, StatementWitness};

    /// Vectors of 1, 8 and 64 bits, so that several share a word and one fills it: three
    /// 8-bit additions chained through a private byte, and a 64-bit doubling beside a bit.
    fn mixed_width_statement() -> (Statement, [Value; 3], Vec<PublicId>) {
        let mut bytes = SubcircuitBuilder::new();
        let x = bytes.input("x", 8);
        let y = bytes.input("y", 8);
        let sum = bytes.wrapping_add(x, y);
        bytes.output("sum", sum);
        let mut words = SubcircuitBuilder::new();
        let x = words.input("x", 64);
        let bit = words.input("bit", 1);
        let doubled = words.wrapping_add(x, x);
        words.output("doubled", doubled);
        words.output("same_bit", bit);

        let mut builder = StatementBuilder::new();
        let bytes = builder.add_chiplet("bytes", bytes.finish());
        let words = builder.add_chiplet("words", words.finish());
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
        for (index, placed) in layout.chiplets.iter().enumerate() {
            let gates = statement
                .chiplet(ChipletId::from_index(index))
                .subcircuit
                .gates();
            for slot in 0..placed.slots {
                for (index, &width) in gates.committed_widths().iter().enumerate() {
                    let start = placed.column(slot, CommittedId::from_index(index));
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
    /// them, and a slot is smaller than a word, so packing, reading back and the chip system's
    /// ports are checked at every width the layout handles.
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
