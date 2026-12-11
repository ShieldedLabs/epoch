//! The circuit IR: a straight-line program over vectors of bits.
//!
//! A [`GateList`] has committed vectors, which the witness stores, and a DAG of
//! [`Expression`]s, each a vector whose bits are GF(2)-linear functions of the committed
//! bits. A [`Chip`] adds what witness generation and the statement builder need: how
//! to compute each committed vector, and named inputs and outputs.
//! The constraints are [`AndConstraint`]s: R1CS rows `a[i] * b[i] = c[i]`, one per bit
//! position. A linear constraint inside a gate list is an R1CS row with the constant 1 on
//! the B side, so an invocation relates to other invocations only through copy constraints.
//!
//! Vector widths are powers of two up to 64. A width-1 vector is an ordinary bit, so
//! irregular bit logic would use the same operations as word logic. Word structure is only
//! an encoding, which keeps gate lists small.
//!
//! Each bit of an expression is affine in the committed bits: an XOR of some of them and a
//! constant.
//!
//! The operations are XOR, rotation, constants, broadcast of a bit, a slice of a vector,
//! AND, and addition of one or more limbs modulo a power of two. Others are added when a
//! chip needs them.

mod builder;
mod chip;
mod expression;

pub use builder::{ChipBuilder, MAX_WIDTH, Vector, is_valid_width};
pub(crate) use builder::{fits_width, indexed_name};
pub(crate) use chip::WitnessSource;
pub use chip::{AndConstraint, Chip, ChipCost, GateList, NamedVector};
pub use expression::{CommittedId, Expression, ExpressionId};
