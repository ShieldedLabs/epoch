//! The transaction statement's primitives, computed natively, as the transaction statement
//! specification defines them: the domain-separated hash, keys, notes, the note commitment
//! tree, and the spend authorization signature scheme.
//!
//! The circuit is checked against these, and witness generation uses them.
//!
//! - [`domain`]: the domain-separated hash.
//! - [`note`]: keys, notes, nullifiers and the note commitment tree.
//! - [`signature`]: the spend authorization signature scheme.

pub mod domain;
pub mod note;
pub mod signature;
