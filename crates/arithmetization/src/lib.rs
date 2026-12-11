//! Builds the arithmetization of a statement: regions of repeated chips over GF(2), joined by
//! copy constraints, and lowered into the 64-bit chip R1CS of the Lean specification
//! (`Epoch/R1CS.lean`).
//!
//! A statement is a set of regions. Each region repeats one [`ir::Chip`], one invocation per
//! call. Copy constraints between invocations, constants and public inputs each say that
//! an XOR of bit ranges of committed vectors equals a constant XOR bit ranges of public
//! values.
//!
//! The crate produces two things from one statement: the
//! [`ChipSystem`](chip_system::ChipSystem) the Lean specification defines, and the witness
//! for given inputs.
//!
//! - [`ir`]: the circuit IR and its builder.
//! - [`statement`]: statements, written as calls to regions.
//! - [`chip_system`]: the specification's `ChipSystem`, valid by construction, its
//!   satisfaction check and its JSON form. It depends on nothing else in the crate.
//! - [`lowering`]: a statement, or one chip, lowered into a `ChipSystem`.
//! - [`witness`]: witness generation.

mod builder_id;
pub mod chip_system;
mod description;
pub mod ir;
mod layout;
pub mod lowering;
pub mod statement;
pub mod witness;

/// A `u32` position as a list index.
pub(crate) fn to_index(value: u32) -> usize {
    usize::try_from(value).expect("a u32 index fits in usize")
}
