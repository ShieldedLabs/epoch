//! The circuit IR: a straight-line program over vectors of bits.
//!
//! A [`GateList`] has committed vectors, which the witness stores, and a DAG of
//! [`Expression`]s, each a vector whose bits are GF(2)-linear functions of the committed
//! bits. A [`Subcircuit`] adds what witness generation and the statement builder need: how
//! to compute each committed vector, and named inputs and outputs.
//! The constraints are [`AndConstraint`]s: R1CS rows `a[i] * b[i] = c[i]`, one per bit
//! position. A linear constraint inside a gate list is an R1CS row with the constant 1 on
//! the B side, so a slot relates to other slots only through copy constraints.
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
//! subcircuit needs them.

mod builder;
mod expression;
mod subcircuit;

pub(crate) use builder::fits_width;
pub use builder::{MAX_WIDTH, SubcircuitBuilder, Vector, is_valid_width};
pub use expression::{CommittedId, Expression, ExpressionId};
pub(crate) use subcircuit::WitnessSource;
pub use subcircuit::{AndConstraint, GateList, NamedVector, Subcircuit, SubcircuitCost};
