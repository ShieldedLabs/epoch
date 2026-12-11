//! The domain-separated hash: keyed BLAKE3 under a key derived from a domain name.
//!
//! The keys are computed when a circuit is built, by the native definition in
//! `epoch_primitives::domain`, so the definition has one source.

use epoch_arithmetization::statement::{StatementBuilder, Value};

use crate::little_endian_words;

/// The key of domain `name`, `BLAKE3("pqzcash.v0." ‖ name)`, as constant little-endian words.
pub(crate) fn domain_key(builder: &mut StatementBuilder, name: &str) -> [Value; 8] {
    let key = epoch_primitives::domain::domain_key(name);
    let mut words = little_endian_words(&key);
    core::array::from_fn(|_| {
        let word = words.next().expect("8 words in 32 bytes");
        builder.constant(32, u64::from(word))
    })
}
