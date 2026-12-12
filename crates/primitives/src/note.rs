//! Keys, notes, nullifiers and the note commitment tree.

use crate::domain::domain_hash;

/// The depth of the note commitment tree.
pub const TREE_DEPTH: usize = 32;

/// The incoming viewing key, `H_ivk(ak ‖ nk)`.
pub fn incoming_viewing_key(ak: &[u8; 32], nk: &[u8; 32]) -> [u8; 32] {
    domain_hash("ivk", &[&ak[..], nk].concat())
}

/// The paying key of diversifier `d`, `H_apk(ivk ‖ d)`.
pub fn paying_key(ivk: &[u8; 32], diversifier: &[u8; 11]) -> [u8; 32] {
    domain_hash("apk", &[&ivk[..], diversifier].concat())
}

/// A note's commitment, `H_cm(apk ‖ LE_8(value) ‖ ρ ‖ rcm)`.
pub fn note_commitment(apk: &[u8; 32], value: u64, rho: &[u8; 32], rcm: &[u8; 32]) -> [u8; 32] {
    domain_hash("cm", &[&apk[..], &value.to_le_bytes(), rho, rcm].concat())
}

/// A spent note's nullifier: its commitment hashed with `nk` as the BLAKE3 key.
pub fn nullifier(nk: &[u8; 32], commitment: &[u8; 32]) -> [u8; 32] {
    *blake3::keyed_hash(nk, commitment).as_bytes()
}

/// The root above `leaf` at `position`, with `siblings` from the leaf up. Layer `l` hashes
/// under `H_{node.l}`, and bit `l` of `position` is 1 if the node so far is the right child.
pub fn merkle_root(leaf: [u8; 32], position: u32, siblings: &[[u8; 32]; TREE_DEPTH]) -> [u8; 32] {
    siblings
        .iter()
        .enumerate()
        .fold(leaf, |node, (layer, sibling)| {
            let message = if (position >> layer) & 1 == 0 {
                [node, *sibling].concat()
            } else {
                [*sibling, node].concat()
            };
            domain_hash(&format!("node.{layer}"), &message)
        })
}
