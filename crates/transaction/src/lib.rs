//! The transaction statement of the transaction statement specification, for `N` Actions,
//! `N` in {2, 4, 8, 16}.
//!
//! Each Action spends one note and creates one. The statement proves, for every Action, that
//! the spent note belongs to the transaction's key, is in the note commitment tree unless
//! its value is 0, and has the public nullifier, and that the public commitment is the new
//! note's. Across Actions it proves that every spent note has the same key and anchor, and
//! that the values balance against the public value balance. Once per transaction it
//! verifies the signature by the key on the public sighash.
//!
//! - [`circuit`]: the statement and the handles to its inputs.
//! - [`witness`]: a transaction's values, assigned to those inputs.
//! - [`public`]: the public input encoding, read into the statement's public values.
//! - [`signature`]: the spend authorization signature scheme, natively.

pub mod circuit;
mod domain;
pub mod public;
pub mod signature;
mod spend_authority;
mod value_checks;
pub mod witness;

/// `bytes` as little-endian 32-bit words, the last one zero-padded.
pub(crate) fn little_endian_words(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    bytes.chunks(4).map(|chunk| {
        let mut word = [0_u8; 4];
        word[..chunk.len()].copy_from_slice(chunk);
        u32::from_le_bytes(word)
    })
}
