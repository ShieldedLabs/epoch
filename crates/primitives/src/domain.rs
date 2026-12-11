//! The domain-separated hash: keyed BLAKE3 under a key derived from a domain name.

/// The prefix of every domain name.
pub const DOMAIN_PREFIX: &[u8] = b"pqzcash.v0.";

/// The key of domain `name`: `BLAKE3("pqzcash.v0." ‖ name)`.
pub fn domain_key(name: &str) -> [u8; 32] {
    *blake3::Hasher::new()
        .update(DOMAIN_PREFIX)
        .update(name.as_bytes())
        .finalize()
        .as_bytes()
}

/// `H_D(message)`: keyed BLAKE3 of `message` under the key of domain `name`.
pub fn domain_hash(name: &str, message: &[u8]) -> [u8; 32] {
    *blake3::keyed_hash(&domain_key(name), message).as_bytes()
}
