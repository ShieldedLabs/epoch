//! Builds the arithmetization of a statement: chiplets over GF(2), each one subcircuit
//! repeated in slots, joined by copy constraints, and lowered into the 64-bit chip R1CS of
//! the Lean specification (`Epoch/R1CS.lean`).
//!
//! A statement is a set of chiplets. Each chiplet stamps one [`ir::Subcircuit`] into slots,
//! one per call. Copy constraints between slots, constants and public inputs each say that
//! an XOR of bit ranges of committed vectors equals a constant XOR bit ranges of public
//! values.
//!
//! The crate produces two things from one statement: the
//! [`ChipSystem`](chip_system::ChipSystem) the Lean specification defines, and the witness
//! for given inputs.
//!
//! - [`ir`]: the circuit IR and its builder.
//! - [`statement`]: statements, written as calls to chiplets.
//! - [`chip_system`]: a statement as the specification's `ChipSystem`, its satisfaction
//!   check, and its JSON form.
//! - [`witness`]: witness generation.

mod builder_id;
pub mod chip_system;
mod description;
pub mod ir;
mod layout;
pub mod statement;
pub mod witness;

/// A `u32` position as a list index.
pub(crate) fn to_index(value: u32) -> usize {
    usize::try_from(value).expect("a u32 index fits in usize")
}
