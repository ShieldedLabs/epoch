//! Native witness writers for the two hash chips, written from the chips' layouts in
//! `Epoch/Gadgets/Compression.lean` and `Epoch/Gadgets/Merkle.lean`.
//!
//! A chip's frame is its inputs, then three words for each pair of half `G`s (the two sums
//! `a + b`; the two `d xor (a + b + m)`, before their rotation; the two `b xor (c + d)`, before
//! theirs), then the chaining value in four words. Two 32-bit values share each word.
//!
//! A writer is chosen by a fingerprint of the chip's witness program as the reference loads
//! it, not by the chip's name: a chip whose layout changes has another fingerprint, and its
//! frames are then left to the reference's generator.

use epoch_joinsplit::r1cs::circuit::ChipDef;

const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
const PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
/// The state words `(a, b, c, d)` of the two `G`s of each pair, as `roundSteps` has them.
const PAIRS: [[[usize; 4]; 2]; 4] = [
    [[0, 4, 8, 12], [1, 5, 9, 13]],
    [[2, 6, 10, 14], [3, 7, 11, 15]],
    [[0, 5, 10, 15], [1, 6, 11, 12]],
    [[2, 7, 8, 13], [3, 4, 9, 14]],
];

/// A native writer: fills a frame's computed words from its input words.
pub type Writer = fn(&mut [u64]);

fn pack(low: u32, high: u32) -> u64 {
    u64::from(low) | u64::from(high) << 32
}

fn halves(word: u64) -> [u32; 2] {
    [word as u32, (word >> 32) as u32]
}

/// Seven rounds from `state` on `message`, writing the 168 words from `frame[at]` and the
/// chaining value in the four after them.
fn rounds(frame: &mut [u64], mut at: usize, mut state: [u32; 16], mut message: [u32; 16]) {
    for round in 0..7 {
        for (pair, [g, h]) in PAIRS.iter().enumerate() {
            for (half, d_rotation, b_rotation) in [(0, 16, 12), (1, 8, 7)] {
                let (m, n) = (message[4 * pair + half], message[4 * pair + 2 + half]);
                let sum = state[g[0]].wrapping_add(state[g[1]]);
                let sum2 = state[h[0]].wrapping_add(state[h[1]]);
                let (a, a2) = (sum.wrapping_add(m), sum2.wrapping_add(n));
                let (first, first2) = (state[g[3]] ^ a, state[h[3]] ^ a2);
                let (d, d2) = (first.rotate_right(d_rotation), first2.rotate_right(d_rotation));
                let (c, c2) = (state[g[2]].wrapping_add(d), state[h[2]].wrapping_add(d2));
                let (second, second2) = (state[g[1]] ^ c, state[h[1]] ^ c2);
                frame[at] = pack(sum, sum2);
                frame[at + 1] = pack(first, first2);
                frame[at + 2] = pack(second, second2);
                at += 3;
                (state[g[0]], state[g[2]], state[g[3]]) = (a, c, d);
                (state[h[0]], state[h[2]], state[h[3]]) = (a2, c2, d2);
                state[g[1]] = second.rotate_right(b_rotation);
                state[h[1]] = second2.rotate_right(b_rotation);
            }
        }
        if round < 6 {
            message = PERMUTATION.map(|i| message[i]);
        }
    }
    for k in 0..4 {
        frame[at + k] = pack(state[2 * k] ^ state[2 * k + 8], state[2 * k + 1] ^ state[2 * k + 9]);
    }
}

/// The compression chip: the chaining value in words 0 to 3, the block in 4 to 11, the counter
/// in 12, the block length and the flags in 13.
fn compression(frame: &mut [u64]) {
    let word = |i: usize| halves(frame[i / 2])[i % 2];
    let state = std::array::from_fn(|i| match i {
        0..8 => word(i),
        8..12 => IV[i - 8],
        _ => word(i + 12),
    });
    let message = std::array::from_fn(|i| word(8 + i));
    rounds(frame, 14, state, message);
}

/// The Merkle node chip: the key in words 0 to 3, the child in 4 to 7, the sibling in 8 to 11
/// and the position bit in word 12. Words 13 to 16 hold the left half of the block: the sibling
/// if the bit is set, the child if not. The counter is zero, the block is whole and the flags
/// are `nodeFlags`.
fn merkle_node(frame: &mut [u64]) {
    const NODE_FLAGS: u32 = 16 | 1 | 2 | 8;
    let (left, right) = if frame[12] & 1 == 1 { (8, 4) } else { (4, 8) };
    let word = |i: usize| halves(frame[i / 2])[i % 2];
    let state = std::array::from_fn(|i| match i {
        0..8 => word(i),
        8..12 => IV[i - 8],
        12 | 13 => 0,
        14 => 64,
        _ => NODE_FLAGS,
    });
    let message = std::array::from_fn(|i| {
        if i < 8 { word(2 * left + i) } else { word(2 * right + i - 8) }
    });
    for k in 0..4 {
        frame[13 + k] = frame[left + k];
    }
    rounds(frame, 17, state, message);
}

/// The fingerprint of a chip: a hash of its size and of its witness program as loaded.
pub fn fingerprint(chip: &ChipDef) -> String {
    let program = &chip.program;
    let text = format!(
        "{} {} {:?} {:?}",
        chip.used_words, program.input_bits, program.calls, program.steps
    );
    blake3::hash(text.as_bytes()).to_hex()[..16].to_string()
}

/// The writers, by fingerprint.
const WRITERS: [(&str, Writer); 2] = [
    ("163f4c5d4941c569", compression),
    ("f49a3250c1b17954", merkle_node),
];

/// The native writer for `chip`, if its fingerprint is one of those known.
pub fn writer(chip: &ChipDef) -> Option<Writer> {
    let print = fingerprint(chip);
    WRITERS.iter().find(|(known, _)| *known == print).map(|&(_, w)| w)
}
