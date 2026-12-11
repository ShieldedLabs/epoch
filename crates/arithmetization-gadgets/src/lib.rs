//! Gadgets for `epoch-arithmetization`: circuit code written over statement values.
//!
//! A gadget that needs its own region is a handle. Its `new` adds the region to a
//! [`StatementBuilder`](epoch_arithmetization::statement::StatementBuilder) once, and its
//! methods take the builder and values and return values, so circuit code reads as calls
//! on values. A gadget built from others holds their handles, and pure wiring is a plain
//! function over values.
//!
//! Gadget code is not trusted: what matters is the chips and copy constraints it emits,
//! which the tests check against native implementations.

pub mod benes;
pub mod blake3;
