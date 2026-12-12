//! The chips of spend authority: the control, lane and link chips of chain-step selection.

use epoch_arithmetization::ir::{Chip, ChipBuilder, Vector};
use epoch_arithmetization_gadgets::benes::{apply, conditional_swap, switch_bit};

use super::{ITEMS, SLOTS, SWITCH_WORDS};
use epoch_primitives::signature::CHAINS;

/// The control chip of one layer: the plan rules, the router on tags, and the tag
/// checks at the chains.
///
/// Inputs: `digest_0..3` (the one-time digest, whose 64 two-bit digits are the
/// `a_i`), `plan_0..60` (address word 2 of each slot, `i_k | j_k << 16`), `start_0..60`
/// (`s_k`, 2 bits) and `switches_0..10`. It has no outputs.
pub(super) fn control_chip() -> Chip {
    let mut b = ChipBuilder::new();
    let digest: [Vector; 4] = b.inputs("digest", 32);
    let plan: [Vector; SLOTS] = b.inputs("plan", 32);
    let start: [Vector; SLOTS] = b.inputs("start", 2);
    let switches: [Vector; SWITCH_WORDS] = b.inputs("switches", 32);
    let one = b.constant(1, 1);

    // Each plan word holds a 6-bit chain and a 2-bit position, and zeros elsewhere.
    let mut chain = Vec::with_capacity(SLOTS);
    let mut position = Vec::with_capacity(SLOTS);
    for &word in &plan {
        for (low, width) in [(6, 2), (8, 8), (18, 2), (20, 4), (24, 8)] {
            let unused = b.slice(word, low, width);
            b.assert_zero(unused);
        }
        chain.push(b.slice(word, 0, 8));
        position.push(b.slice(word, 16, 2));
    }
    let bit = |b: &mut ChipBuilder, v: Vector, i: u32| b.slice(v, i, 1);

    // Plan rules.
    let first = b.xor(position[0], start[0]);
    b.assert_zero(first);
    for k in 1..SLOTS {
        let ended = bit(&mut b, position[k - 1], 1);
        let continues = b.xor(ended, one);
        b.assert_equal_where(continues, chain[k], chain[k - 1]);
        // j_k = j_{k−1} + 1: bit 0 flips, bit 1 gains bit 0.
        let (j0, j1) = (bit(&mut b, position[k], 0), bit(&mut b, position[k], 1));
        let (p0, p1) = (
            bit(&mut b, position[k - 1], 0),
            bit(&mut b, position[k - 1], 1),
        );
        let flipped = b.xor(p0, one);
        b.assert_equal_where(continues, j0, flipped);
        let carried = b.xor(p1, p0);
        b.assert_equal_where(continues, j1, carried);
        b.assert_equal_where(continues, start[k], start[k - 1]);
        b.assert_equal_where(ended, start[k], position[k]);
    }
    let last_end = bit(&mut b, position[SLOTS - 1], 1);
    let last = b.xor(last_end, one);
    b.assert_zero(last);

    // Route the tags (chain, end, start); the pads are zero.
    let zero_8 = b.constant(8, 0);
    let zero_1 = b.constant(1, 0);
    let zero_2 = b.constant(2, 0);
    let mut items: Vec<[Vector; 3]> = (0..SLOTS)
        .map(|k| {
            let end = bit(&mut b, position[k], 1);
            [chain[k], end, start[k]]
        })
        .collect();
    items.resize(ITEMS, [zero_8, zero_1, zero_2]);
    let routed = apply(items, |s, x, y| {
        let control = switch_bit(&mut b, &switches, s);
        let swapped: [(Vector, Vector); 3] =
            core::array::from_fn(|f| conditional_swap(&mut b, control, x[f], y[f]));
        (swapped.map(|(a, _)| a), swapped.map(|(_, c)| c))
    });

    // Tag checks at each chain.
    for (i, [chain_tag, end, start_tag]) in routed.into_iter().enumerate() {
        let (word, low) = digit_location(i);
        let digit = b.slice(digest[word], low, 2);
        let (a0, a1) = (bit(&mut b, digit, 0), bit(&mut b, digit, 1));
        let full = b.and(a0, a1);
        let lands = b.xor(full, end);
        let lands = b.xor(lands, one);
        b.assert_zero(lands);
        let index = b.constant(8, u64::try_from(i).expect("64 chains"));
        b.assert_equal_where(end, chain_tag, index);
        b.assert_equal_where(end, start_tag, digit);
    }
    b.finish()
}

/// The lane chip: one 32-bit word of every slot output, routed by the same switches,
/// and checked against the same word of every chain end.
///
/// Inputs: `digest_0..3`, `output_0..60` (word `w` of each slot's output), `end_0..63`
/// (word `w` of each chain end) and `switches_0..10`. It has no outputs.
pub(super) fn lane_chip() -> Chip {
    let mut b = ChipBuilder::new();
    let digest: [Vector; 4] = b.inputs("digest", 32);
    let outputs: [Vector; SLOTS] = b.inputs("output", 32);
    let ends: [Vector; CHAINS] = b.inputs("end", 32);
    let switches: [Vector; SWITCH_WORDS] = b.inputs("switches", 32);
    let zero = b.constant(32, 0);
    let mut items = outputs.to_vec();
    items.resize(ITEMS, zero);
    let routed = apply(items, |s, x, y| {
        let control = switch_bit(&mut b, &switches, s);
        conditional_swap(&mut b, control, x, y)
    });
    let one = b.constant(1, 1);
    for (i, (routed, end)) in routed.into_iter().zip(ends).enumerate() {
        let (word, low) = digit_location(i);
        let a0 = b.slice(digest[word], low, 1);
        let a1 = b.slice(digest[word], low + 1, 1);
        let full = b.and(a0, a1);
        let steps = b.xor(full, one);
        b.assert_equal_where(steps, routed, end);
    }
    b.finish()
}

/// The link chip: a slot that does not follow a run end takes the previous slot's
/// output as its input.
///
/// Inputs: `input_0..3` (`X_k`), `previous_0..3` (`h_{k−1}`) and `previous_plan`
/// (the previous slot's plan word). It has no outputs.
pub(super) fn link_chip() -> Chip {
    let mut b = ChipBuilder::new();
    let input: [Vector; 4] = b.inputs("input", 32);
    let previous: [Vector; 4] = b.inputs("previous", 32);
    let previous_plan = b.input("previous_plan", 32);
    let ended = b.slice(previous_plan, 17, 1);
    let one = b.constant(1, 1);
    let continues = b.xor(ended, one);
    for (x, h) in input.into_iter().zip(previous) {
        b.assert_equal_where(continues, x, h);
    }
    b.finish()
}

/// The word and bit offset of digit `i` of a one-time digest.
pub(super) fn digit_location(i: usize) -> (usize, u32) {
    (i / 16, u32::try_from(2 * (i % 16)).expect("small"))
}
