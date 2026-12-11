//! The parts of a statement: region and public value positions, copy constraints and their
//! placements, and public values.

use crate::ir::{CommittedId, fits_width};
use crate::statement::Statement;
use crate::to_index;

/// A position in a statement's list of regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct RegionId(pub(crate) u32);

impl RegionId {
    /// The region at list index `index`.
    pub(crate) fn from_index(index: usize) -> Self {
        Self(u32::try_from(index).expect("a region index fits in u32"))
    }

    /// This position as a list index.
    pub(crate) fn index(self) -> usize {
        to_index(self.0)
    }
}

/// A position in a statement's list of public values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PublicId(pub(crate) u32);

impl PublicId {
    /// The public value at list index `index`.
    pub(crate) fn from_index(index: usize) -> Self {
        Self(u32::try_from(index).expect("a public value index fits in u32"))
    }

    /// This position as a list index.
    pub(crate) fn index(self) -> usize {
        to_index(self.0)
    }
}

/// A committed vector in one invocation of a region.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct InvocationVector {
    /// The region.
    pub(crate) region: RegionId,
    /// The invocation, below the region's invocation count.
    pub(crate) invocation: u32,
    /// The vector.
    pub(crate) committed: CommittedId,
}

/// A contiguous range of bits of a source, placed at a contiguous range of a copy
/// constraint's rows.
///
/// Bit `source_low + t` of the source contributes to row `destination_low + t`, for
/// `t < length`. Identity, slice, shift and zero-extension are each one placement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Placement<S> {
    /// Where the bits come from.
    pub(crate) source: S,
    /// The first source bit.
    pub(crate) source_low: u32,
    /// The row the first bit lands on.
    pub(crate) destination_low: u32,
    /// The number of bits, at least 1.
    pub(crate) length: u32,
}

impl<S> Placement<S> {
    /// All `width` bits of `source`, at rows 0 onward.
    pub(crate) fn whole(source: S, width: u32) -> Self {
        Self {
            source,
            source_low: 0,
            destination_low: 0,
            length: width,
        }
    }

    /// The same ranges, from `source`.
    pub(crate) fn with_source<T>(&self, source: T) -> Placement<T> {
        Placement {
            source,
            source_low: self.source_low,
            destination_low: self.destination_low,
            length: self.length,
        }
    }

    /// The rows this placement touches, as a mask.
    pub(crate) fn destination_mask(&self) -> u64 {
        range_mask(self.destination_low, self.length)
    }

    /// The bits of `source_value` this placement contributes, at their rows.
    pub(crate) fn apply(&self, source_value: u64) -> u64 {
        ((source_value >> self.source_low) & range_mask(0, self.length)) << self.destination_low
    }
}

/// A copy constraint: at most 64 rows, which become one I/O check of the chip system.
///
/// As in halo2, a copy constraint equates a committed value with another, a constant, or a
/// public value. Over GF(2), XOR is free, so here the copied value may be an XOR of bit
/// ranges of several sources at offsets, plus a constant.
///
/// Row `i < width` says: the XOR of the committed bits placed on row `i` equals bit `i` of
/// `constant`, XORed with the public bits placed on row `i`.
///
/// These invariants hold for every copy constraint of a statement:
///
/// - Every placement has `length ≥ 1` and fits its source's width and the 64 rows.
/// - Some row has a committed bit, and every row with a constant or public bit also has
///   one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CopyConstraint {
    /// Placements of committed vectors.
    pub(crate) committed: Vec<Placement<InvocationVector>>,
    /// Placements of public values.
    pub(crate) public: Vec<Placement<PublicId>>,
    /// The constant.
    pub(crate) constant: u64,
}

/// The public values of one statement, by [`PublicId`] position. Every value fits in its
/// width.
///
/// A prover gets them from witness generation. A verifier makes them with
/// [`from_words`](Self::from_words).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicValues(Vec<u64>);

/// Why words are not the public values of a statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicValuesError {
    /// The number of words is not the statement's number of public values.
    WrongCount,
    /// The word for this public value does not fit in its width.
    DoesNotFit(PublicId),
}

impl core::fmt::Display for PublicValuesError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::WrongCount => {
                formatter.write_str("the number of words is not the number of public values")
            }
            Self::DoesNotFit(id) => {
                write!(
                    formatter,
                    "the word for public value {id:?} does not fit in its width"
                )
            }
        }
    }
}

impl core::error::Error for PublicValuesError {}

impl PublicValues {
    /// The public values of `statement` from one word each, in [`PublicId`] order.
    pub fn from_words(statement: &Statement, words: Vec<u64>) -> Result<Self, PublicValuesError> {
        let widths = statement.public_widths();
        if words.len() != widths.len() {
            return Err(PublicValuesError::WrongCount);
        }
        let too_wide = words
            .iter()
            .zip(widths)
            .position(|(&word, &width)| !fits_width(word, width));
        match too_wide {
            Some(index) => Err(PublicValuesError::DoesNotFit(PublicId::from_index(index))),
            None => Ok(Self(words)),
        }
    }

    /// Public values that witness generation has already made fit their widths.
    pub(crate) fn from_fitting(values: Vec<u64>) -> Self {
        Self(values)
    }

    /// The value at `id`.
    ///
    /// # Panics
    ///
    /// Panics if `id` is not a public value of the statement.
    pub fn value(&self, id: PublicId) -> u64 {
        self.0[id.index()]
    }

    /// Every value, in [`PublicId`] order: the public input of the
    /// [`ChipSystem`](crate::chip_system::ChipSystem), one word per public value.
    pub(crate) fn words(&self) -> &[u64] {
        &self.0
    }
}

/// Whether every bit of every public value of `widths` is placed in some copy constraint.
pub(crate) fn places_every_public_bit(copy_constraints: &[CopyConstraint], widths: &[u32]) -> bool {
    let mut placed = vec![0_u64; widths.len()];
    for placement in copy_constraints
        .iter()
        .flat_map(|constraint| &constraint.public)
    {
        placed[placement.source.index()] |= range_mask(placement.source_low, placement.length);
    }
    placed
        .iter()
        .zip(widths)
        .all(|(&bits, &width)| bits == range_mask(0, width))
}

/// The bits `low` to `low + length - 1` set. `low + length` is at most 64.
pub(crate) fn range_mask(low: u32, length: u32) -> u64 {
    if length == 0 {
        0
    } else {
        (u64::MAX >> (64 - length)) << low
    }
}
