//! The specification's published constants for the key of `sk = 0^32`.

use epoch_primitives::domain::domain_hash;
use epoch_primitives::signature::SigningKey;

/// The keys of `sk = 0^32` are the ones the specification publishes for dummy notes, which
/// checks the domain prefix and key generation against an outside source.
#[test]
fn the_zero_key_matches_the_specification() {
    let hex = |bytes: [u8; 32]| {
        bytes
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    };
    assert_eq!(
        hex(SigningKey::generate(&[0; 32]).verifying_key()),
        "3927cce7b902ab27abef75e86af8e6baf1d920c380c0258ddcf187a740915bf0"
    );
    assert_eq!(
        hex(domain_hash("nk", &[0; 32])),
        "1981d45df8dcb112b50b6cdaecf13c833224611d5de1e7df14243d9182d911fa"
    );
}
