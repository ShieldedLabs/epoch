//! The domain-separated hash: keyed BLAKE3 under a key derived from a domain name.
//!
//! The keys are computed from their definition when a circuit is built, with the `blake3`
//! crate, so the definition is their only source.

use epoch_arithmetization::statement::{StatementBuilder, Value};

use crate::little_endian_words;

/// The prefix of every domain name.
pub(crate) const DOMAIN_PREFIX: &[u8] = b"pqzcash.v0.";

/// The key of domain `name`, `BLAKE3("pqzcash.v0." ‖ name)`, as constant little-endian words.
pub(crate) fn domain_key(builder: &mut StatementBuilder, name: &str) -> [Value; 8] {
    let key = blake3::Hasher::new()
        .update(DOMAIN_PREFIX)
        .update(name.as_bytes())
        .finalize();
    let mut words = little_endian_words(key.as_bytes());
    core::array::from_fn(|_| {
        let word = words.next().expect("8 words in 32 bytes");
        builder.constant(32, u64::from(word))
    })
}
