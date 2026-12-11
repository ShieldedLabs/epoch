//! The native signature scheme: what the statement's Spend authority relation is checked
//! against.

use epoch_transaction::signature::{SigningKey, verify};

/// A signature verifies, and fails on another message or with one bit flipped in any part:
/// the randomizer, a FORS secret and path node, each layer's counter, chain values and path.
#[test]
fn signatures_verify_and_any_flipped_part_is_rejected() {
    let key = SigningKey::generate(&[7; 32]);
    let verifying_key = key.verifying_key();
    let message = [3; 32];
    let valid = key.sign(&message, &[0; 32]);
    assert!(verify(&verifying_key, &message, &valid));
    assert!(!verify(&verifying_key, &[4; 32], &valid), "another message");
    for part in 0..10 {
        let mut s = valid.clone();
        match part {
            0 => s.randomizer[0] ^= 1,
            1 => s.fors[0].0[0] ^= 1,
            2 => s.fors[1].1[8][0] ^= 1,
            3 => s.layers[0].counter ^= 1,
            4 => s.layers[1].counter ^= 1,
            5 => s.layers[0].chains[6][4] ^= 1,
            6 => s.layers[1].chains[30][0] ^= 1,
            7 => s.layers[0].path[0][0] ^= 1,
            8 => s.layers[1].path[5][3] ^= 1,
            _ => s.layers[1].path[12][15] ^= 0x80,
        }
        assert!(!verify(&verifying_key, &message, &s), "part {part} flipped");
    }
}
