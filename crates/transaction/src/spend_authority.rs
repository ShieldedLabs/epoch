//! Spend authority: the signature by `ak` on the sighash, verified in the statement
//! (the transaction statement and signature specifications).
//!
//! Every hash of `Verify` is a call to the BLAKE3 compression chiplet: 324 compressions. The
//! one part the specification leaves to the circuit is chain-step selection: in each layer,
//! chain `i` starts at position `a_i` (digit `i`) and takes `3 − a_i` steps, 61 in all, and
//! the circuit has a fixed 61 chain-step compressions to spend on them.
//!
//! # Chain-step selection
//!
//! The 61 chain steps of a layer are slots. The prover fills them in chain-major order and
//! declares a plan: for slot `k`, its chain `i_k`, position `j_k` and the run's start
//! position `s_k`. A run is a maximal sequence of slots that each continue the one before.
//! A slot ends a run when `j1_k`, bit 1 of `j_k`, is set. The control chiplet checks:
//!
//! - slot 0 starts a run (`j_0 = s_0`), and the last slot ends one;
//! - a slot that does not follow an end continues the run: same chain, next position, same
//!   start position;
//! - a slot that follows an end starts a run at its own position (`s_k = j_k`).
//!
//! A Beneš network with witnessed switches permutes the 61 slots and 3 pads onto the 64
//! chains. At chain `i`, with digit `a_i` and routed tag `(i', j1', s')`:
//!
//! - `a_i0 · a_i1 = 1 ⊕ j1'`: run ends land exactly on the chains that take a step;
//! - where `j1'` is set, `i' = i` and `s' = a_i`;
//! - where `j1'` is set, the chain end `e_i` equals the routed slot output (lane chiplets).
//!
//! The network is a permutation, so each chain with `a_i < 3` receives exactly one run end,
//! of a run of its own chain that started at `a_i` and so has `3 − a_i` slots. These runs
//! are disjoint and fill all 61 slots, so `Σ (3 − a_i) = 61`: the digit sum of 131 holds
//! without a separate check. A run that started at `s = 3` would have to land on a chain with
//! `a_i = 3`, where no run end may land.
//!
//! Slot inputs `X_k` and chain ends `e_i` are private inputs. A link chiplet checks that a
//! slot that does not follow an end takes the previous slot's output. A chain with
//! `a_i = 3` takes no step, and its `e_i` is the signature's `y^(i)`.
//!
//! # Addresses
//!
//! An address is 4 words: `type | layer<<8 | tree<<16`, `keypair<<16`, `a | b<<16`, and 0.
//! In general word 1 also holds `tree >> 16` and word 3 holds `b >> 16`, but here `τ < 2^13`
//! and every `b < 2^16`, so both are zero.
//! `τ<<16` and `λ<<16` are private words, checked once against the digest, so that every
//! key reads them whole.

use epoch_arithmetization::ir::{Subcircuit, SubcircuitBuilder, Vector};
use epoch_arithmetization::statement::{CallInputs, ChipletHandle, StatementBuilder, Value};
use epoch_arithmetization::witness::StatementInputs;
use epoch_arithmetization_gadgets::blake3::Blake3;

use crate::little_endian_words;
use crate::signature::{
    AddressType, CHAIN_END, CHAINS, FORS_HEIGHT, FORS_TREES, Hash, LAYER_HEIGHTS, Signature,
    chain_step, placement, trace_at,
};

/// Chain-step slots per layer: `64 · 3 − 131`.
const SLOTS: usize = 61;
/// Items the router permutes: the slots and 3 pads.
const ITEMS: usize = 64;
/// Switches of a Beneš network on 64 items.
const SWITCHES: usize = 352;
/// 32-bit words holding the switch bits.
const SWITCH_WORDS: usize = SWITCHES / 32;

/// Applies a Beneš network to `items`, whose number is a power of two of at least 2.
/// `switch(s, x, y)` gives switch `s`'s outputs. Switches are numbered in the order this
/// visits them: the input column, the upper half, the lower half, then the output column.
fn benes<T>(items: Vec<T>, mut switch: impl FnMut(usize, T, T) -> (T, T)) -> Vec<T> {
    benes_from(items, &mut 0, &mut switch)
}

/// [`benes`], numbering switches from `next`.
fn benes_from<T>(
    items: Vec<T>,
    next: &mut usize,
    switch: &mut dyn FnMut(usize, T, T) -> (T, T),
) -> Vec<T> {
    let half = items.len() / 2;
    let mut items = items.into_iter();
    let pair = |items: &mut dyn Iterator<Item = T>| {
        let x = items.next().expect("an even number of items");
        let y = items.next().expect("an even number of items");
        (x, y)
    };
    if half == 1 {
        let (x, y) = pair(&mut items);
        let s = *next;
        *next += 1;
        let (a, b) = switch(s, x, y);
        return vec![a, b];
    }
    let (mut upper, mut lower) = (Vec::with_capacity(half), Vec::with_capacity(half));
    for _ in 0..half {
        let (x, y) = pair(&mut items);
        let s = *next;
        *next += 1;
        let (u, l) = switch(s, x, y);
        upper.push(u);
        lower.push(l);
    }
    let upper = benes_from(upper, next, switch);
    let lower = benes_from(lower, next, switch);
    let mut out = Vec::with_capacity(2 * half);
    for (u, l) in upper.into_iter().zip(lower) {
        let s = *next;
        *next += 1;
        let (a, b) = switch(s, u, l);
        out.push(a);
        out.push(b);
    }
    out
}

/// The switch bits, in [`benes`] order, that send item `m` to output `destination[m]`. A set
/// bit crosses its switch.
fn route(destination: &[usize]) -> Vec<bool> {
    let n = destination.len();
    if n == 2 {
        return vec![destination[0] == 1];
    }
    let mut source = vec![0; n];
    for (input, &output) in destination.iter().enumerate() {
        source[output] = input;
    }
    // Whether each input goes to the lower half. The two inputs of a switch go to different
    // halves, and so must the two outputs of a switch: follow each cycle of that rule.
    let mut lower: Vec<Option<bool>> = vec![None; n];
    for start in (0..n).step_by(2) {
        let mut input = start;
        while lower[input].is_none() {
            lower[input] = Some(false);
            lower[input ^ 1] = Some(true);
            // The partner's output comes from the lower half, so the other output of that
            // switch comes from the upper half, as `input` does.
            input = source[destination[input ^ 1] ^ 1];
        }
    }
    let goes_lower = |input: usize| lower[input].expect("every input is assigned");
    let first: Vec<bool> = (0..n / 2).map(|j| goes_lower(2 * j)).collect();
    let mut halves = [vec![0; n / 2], vec![0; n / 2]];
    for input in 0..n {
        halves[usize::from(goes_lower(input))][input / 2] = destination[input] / 2;
    }
    let last = (0..n / 2).map(|j| goes_lower(source[2 * j]));
    let mut bits = first;
    bits.extend(route(&halves[0]));
    bits.extend(route(&halves[1]));
    bits.extend(last);
    bits
}

/// The control subcircuit of one layer: the plan rules, the router on tags, and the tag
/// checks at the chains.
///
/// Inputs: `digest_0..3` (the one-time digest, whose 64 two-bit digits are the
/// `a_i`), `plan_0..60` (address word 2 of each slot, `i_k | j_k << 16`), `start_0..60`
/// (`s_k`, 2 bits) and `switches_0..10`. It has no outputs.
fn control_subcircuit() -> Subcircuit {
    let mut b = SubcircuitBuilder::new();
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
    let bit = |b: &mut SubcircuitBuilder, v: Vector, i: u32| b.slice(v, i, 1);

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
    let routed = benes(items, |s, x, y| {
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

/// The lane subcircuit: one 32-bit word of every slot output, routed by the same switches,
/// and checked against the same word of every chain end.
///
/// Inputs: `digest_0..3`, `output_0..60` (word `w` of each slot's output), `end_0..63`
/// (word `w` of each chain end) and `switches_0..10`. It has no outputs.
fn lane_subcircuit() -> Subcircuit {
    let mut b = SubcircuitBuilder::new();
    let digest: [Vector; 4] = b.inputs("digest", 32);
    let outputs: [Vector; SLOTS] = b.inputs("output", 32);
    let ends: [Vector; CHAINS] = b.inputs("end", 32);
    let switches: [Vector; SWITCH_WORDS] = b.inputs("switches", 32);
    let zero = b.constant(32, 0);
    let mut items = outputs.to_vec();
    items.resize(ITEMS, zero);
    let routed = benes(items, |s, x, y| {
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

/// The link subcircuit: a slot that does not follow a run end takes the previous slot's
/// output as its input.
///
/// Inputs: `input_0..3` (`X_k`), `previous_0..3` (`h_{k−1}`) and `previous_plan`
/// (the previous slot's plan word). It has no outputs.
fn link_subcircuit() -> Subcircuit {
    let mut b = SubcircuitBuilder::new();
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
fn digit_location(i: usize) -> (usize, u32) {
    (i / 16, u32::try_from(2 * (i % 16)).expect("small"))
}

/// Switch bit `s`.
fn switch_bit(b: &mut SubcircuitBuilder, switches: &[Vector; SWITCH_WORDS], s: usize) -> Vector {
    b.slice(switches[s / 32], u32::try_from(s % 32).expect("small"), 1)
}

/// `(x, y)`, or `(y, x)` if `control` is set: `t = control · (x ⊕ y)`, then `(x ⊕ t, y ⊕ t)`.
fn conditional_swap(
    b: &mut SubcircuitBuilder,
    control: Vector,
    x: Vector,
    y: Vector,
) -> (Vector, Vector) {
    let wide = b.broadcast(control, x.width());
    let difference = b.xor(x, y);
    let t = b.and(wide, difference);
    (b.xor(x, t), b.xor(y, t))
}

/// The chiplets of spend authority in a statement.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SpendAuthority {
    control: ChipletHandle,
    lane: ChipletHandle,
    link: ChipletHandle,
}

/// The private inputs of one layer of the signature.
#[derive(Debug)]
pub(crate) struct LayerInputs {
    counter: Value,
    /// `X_k`, the input of each chain-step slot.
    slot_inputs: Vec<[Value; 4]>,
    /// Address word 2 of each slot: `i_k | j_k << 16`.
    plan: Vec<Value>,
    /// `s_k`, the start position of each slot's run.
    starts: Vec<Value>,
    /// `e_i`, the end of each chain.
    ends: Vec<[Value; 4]>,
    switches: [Value; SWITCH_WORDS],
    /// The authentication path, from height 0 upward.
    path: Vec<[Value; 4]>,
}

/// The private inputs of one FORS tree: the revealed secret and its authentication path.
#[derive(Debug)]
pub(crate) struct ForsInputs {
    secret: [Value; 4],
    path: Vec<[Value; 4]>,
}

/// The private inputs of the signature.
#[derive(Debug)]
pub(crate) struct SignatureInputs {
    randomizer: [Value; 4],
    fors: Vec<ForsInputs>,
    /// `τ << 16`.
    tree_word: Value,
    /// `λ << 16`.
    leaf_word: Value,
    layers: [LayerInputs; 2],
}

/// Where an address's tree and keypair fields come from.
#[derive(Clone, Copy)]
struct Position {
    layer: u8,
    /// `τ << 16` at layer 0; nothing at layer 1, whose tree is 0.
    tree_word: Option<Value>,
    /// `λ << 16` at layer 0, `τ << 16` at layer 1.
    keypair_word: Value,
}

impl Position {
    /// Address words 0 and 1 for type `kind`, with the keypair field if `with_keypair`.
    fn words(
        self,
        builder: &mut StatementBuilder,
        kind: AddressType,
        with_keypair: bool,
    ) -> [Value; 2] {
        let constant = builder.constant(32, u64::from(kind as u8) | (u64::from(self.layer) << 8));
        let word0 = match self.tree_word {
            Some(tree) => builder.xor(tree, constant),
            None => constant,
        };
        let word1 = if with_keypair {
            self.keypair_word
        } else {
            builder.constant(32, 0)
        };
        [word0, word1]
    }
}

fn truncate(digest: [Value; 8]) -> [Value; 4] {
    [digest[0], digest[1], digest[2], digest[3]]
}

/// `bits(D, start, count)` of a digest held as 8 words: one slice, or two across a word
/// boundary.
fn digest_bits(
    builder: &mut StatementBuilder,
    digest: &[Value; 8],
    start: u32,
    count: u32,
) -> Value {
    let word = usize::try_from(start / 32).expect("small");
    let offset = start % 32;
    if offset + count <= 32 {
        return builder.slice(digest[word], offset, count);
    }
    let low_count = 32 - offset;
    let low = builder.slice(digest[word], offset, low_count);
    let high = builder.slice(digest[word + 1], 0, count - low_count);
    builder.concat(count, &[(low, 0), (high, low_count)])
}

/// Address word 2, `a | b << 16`, with `b = constant_b + field`: `field` placed at bit 16.
fn word2(builder: &mut StatementBuilder, a: u64, constant_b: u64, field: Option<Value>) -> Value {
    let constant = builder.constant(32, a | (constant_b << 16));
    match field {
        Some(field) => {
            let placed = builder.concat(32, &[(field, 16)]);
            builder.xor(placed, constant)
        }
        None => constant,
    }
}

impl SpendAuthority {
    /// Adds the chiplets to `builder`.
    pub(crate) fn new(builder: &mut StatementBuilder) -> Self {
        Self {
            control: builder.add_chiplet("control", control_subcircuit()),
            lane: builder.add_chiplet("lane", lane_subcircuit()),
            link: builder.add_chiplet("link", link_subcircuit()),
        }
    }

    /// Constrains `Verify(ak, sighash, σ) = 1` for a private signature, and returns its
    /// inputs.
    pub(crate) fn verify(
        self,
        builder: &mut StatementBuilder,
        blake3: Blake3,
        ak: [Value; 8],
        sighash: [Value; 8],
    ) -> SignatureInputs {
        let seed = [ak[0], ak[1], ak[2], ak[3]];
        let root = [ak[4], ak[5], ak[6], ak[7]];
        let key = |adrs: [Value; 4]| {
            [
                seed[0], seed[1], seed[2], seed[3], adrs[0], adrs[1], adrs[2], adrs[3],
            ]
        };
        let randomizer: [Value; 4] = builder.private_input(32);
        let [tree_word, leaf_word] = builder.private_input(32);
        let zero = builder.constant(32, 0);

        // Step 1: the digest, its indices and the forced index.
        let msg = [zero; 4];
        let message: Vec<Value> = [&randomizer[..], &root[..], &sighash[..]].concat();
        let digest = blake3.keyed_hash(builder, key(msg), &message, 64);
        let forced = digest_bits(builder, &digest, 132, 12);
        builder.assert_zero(forced);
        let leaf = digest_bits(builder, &digest, 144, 8);
        let expected_leaf = builder.concat(32, &[(leaf, 16)]);
        builder.assert_equal(leaf_word, expected_leaf);
        let tree = digest_bits(builder, &digest, 152, 13);
        let expected_tree = builder.concat(32, &[(tree, 16)]);
        builder.assert_equal(tree_word, expected_tree);

        // Step 2: FORS.
        let bottom = Position {
            layer: 0,
            tree_word: Some(tree_word),
            keypair_word: leaf_word,
        };
        let mut fors = Vec::with_capacity(FORS_TREES);
        let mut fors_roots = Vec::with_capacity(4 * FORS_TREES);
        for i in 0..FORS_TREES {
            let tree_index = u64::try_from(i).expect("11 trees");
            let index = digest_bits(builder, &digest, 12 * u32::try_from(i).expect("small"), 12);
            let secret: [Value; 4] = builder.private_input(32);
            let [w0, w1] = bottom.words(builder, AddressType::ForsTree, true);
            let w2 = word2(builder, 0, tree_index << 12, Some(index));
            let mut node =
                truncate(blake3.keyed_hash(builder, key([w0, w1, w2, zero]), &secret, 16));
            let mut path = Vec::with_capacity(FORS_HEIGHT);
            for z in 0..FORS_HEIGHT {
                let z32 = u32::try_from(z).expect("small");
                let sibling: [Value; 4] = builder.private_input(32);
                let width = 11 - z32;
                let u = (width > 0).then(|| builder.slice(index, z32 + 1, width));
                let w2 = word2(builder, u64::from(z32 + 1), tree_index << width, u);
                let swap = builder.slice(index, z32, 1);
                node = truncate(blake3.narrow_merkle_node(
                    builder,
                    key([w0, w1, w2, zero]),
                    node,
                    sibling,
                    swap,
                ));
                path.push(sibling);
            }
            fors_roots.extend(node);
            fors.push(ForsInputs { secret, path });
        }
        let [w0, w1] = bottom.words(builder, AddressType::ForsRoots, true);
        let mut layer_root =
            truncate(blake3.keyed_hash(builder, key([w0, w1, zero, zero]), &fors_roots, 176));

        // Step 3: the two layers.
        let top = Position {
            layer: 1,
            tree_word: None,
            keypair_word: tree_word,
        };
        let layers = [(bottom, leaf_word), (top, tree_word)].map(|(position, leaf_source)| {
            let layer = usize::from(position.layer);
            let height = u32::try_from(LAYER_HEIGHTS[layer]).expect("small");
            let [counter] = builder.private_input(32);
            let [w0, w1] = position.words(builder, AddressType::WotsDigest, true);
            let mut digest_message = layer_root.to_vec();
            digest_message.push(counter);
            let one_time = truncate(blake3.keyed_hash(
                builder,
                key([w0, w1, zero, zero]),
                &digest_message,
                20,
            ));

            let [w0, w1] = position.words(builder, AddressType::WotsChain, true);
            let mut slot_inputs = Vec::with_capacity(SLOTS);
            let mut plan = Vec::with_capacity(SLOTS);
            let mut starts = Vec::with_capacity(SLOTS);
            let mut slot_outputs: Vec<[Value; 4]> = Vec::with_capacity(SLOTS);
            for _ in 0..SLOTS {
                let input: [Value; 4] = builder.private_input(32);
                let [word] = builder.private_input(32);
                let [start] = builder.private_input(2);
                slot_outputs.push(truncate(blake3.keyed_hash(
                    builder,
                    key([w0, w1, word, zero]),
                    &input,
                    16,
                )));
                slot_inputs.push(input);
                plan.push(word);
                starts.push(start);
            }
            let ends: Vec<[Value; 4]> = (0..CHAINS).map(|_| builder.private_input(32)).collect();
            let switches: [Value; SWITCH_WORDS] = builder.private_input(32);

            let [w0, w1] = position.words(builder, AddressType::WotsPk, true);
            let end_words: Vec<Value> = ends.iter().flatten().copied().collect();
            let mut node =
                truncate(blake3.keyed_hash(builder, key([w0, w1, zero, zero]), &end_words, 1024));

            let control = CallInputs::new()
                .inputs("digest", &one_time)
                .inputs("plan", &plan)
                .inputs("start", &starts)
                .inputs("switches", &switches);
            builder.call(self.control, control);
            for w in 0..4 {
                let output: Vec<Value> = slot_outputs.iter().map(|output| output[w]).collect();
                let end: Vec<Value> = ends.iter().map(|end| end[w]).collect();
                let lane = CallInputs::new()
                    .inputs("digest", &one_time)
                    .inputs("output", &output)
                    .inputs("end", &end)
                    .inputs("switches", &switches);
                builder.call(self.lane, lane);
            }
            for k in 1..SLOTS {
                let link = CallInputs::new()
                    .inputs("input", &slot_inputs[k])
                    .inputs("previous", &slot_outputs[k - 1])
                    .input("previous_plan", plan[k - 1]);
                builder.call(self.link, link);
            }

            // The tree: keypair field 0, `a` the height, `b` the index above the leaf.
            let [w0, w1] = position.words(builder, AddressType::Tree, false);
            let mut path = Vec::with_capacity(LAYER_HEIGHTS[layer]);
            for z in 0..height {
                let sibling: [Value; 4] = builder.private_input(32);
                let width = height - z - 1;
                let u = (width > 0).then(|| builder.slice(leaf_source, 16 + z + 1, width));
                let w2 = word2(builder, u64::from(z + 1), 0, u);
                let swap = builder.slice(leaf_source, 16 + z, 1);
                node = truncate(blake3.narrow_merkle_node(
                    builder,
                    key([w0, w1, w2, zero]),
                    node,
                    sibling,
                    swap,
                ));
                path.push(sibling);
            }
            layer_root = node;
            LayerInputs {
                counter,
                slot_inputs,
                plan,
                starts,
                ends,
                switches,
                path,
            }
        });

        // Step 4.
        for (computed, expected) in layer_root.into_iter().zip(root) {
            builder.assert_equal(computed, expected);
        }
        SignatureInputs {
            randomizer,
            fors,
            tree_word,
            leaf_word,
            layers,
        }
    }
}

fn set_hash(inputs: &mut StatementInputs, words: &[Value; 4], value: &Hash) {
    for (&word, value) in words.iter().zip(little_endian_words(value)) {
        inputs.set(word, u64::from(value));
    }
}

impl SignatureInputs {
    /// Assigns `signature` on `message` under `ak`, with the plan, slot inputs, chain ends
    /// and switches it implies.
    ///
    /// For a signature whose digits do not sum to 131 there is no plan. The slots are then
    /// filled anyway, and the statement is not satisfied.
    pub(crate) fn assign(
        &self,
        inputs: &mut StatementInputs,
        verifying_key: &[u8; 32],
        message: &[u8; 32],
        signature: &Signature,
    ) {
        self.assign_at(inputs, verifying_key, message, signature, placement);
    }

    /// [`assign`](Self::assign), for a signature made at the position `place` selects.
    fn assign_at(
        &self,
        inputs: &mut StatementInputs,
        verifying_key: &[u8; 32],
        message: &[u8; 32],
        signature: &Signature,
        place: impl Fn(&[u8; 32]) -> (u32, u32),
    ) {
        let derived = trace_at(verifying_key, message, signature, place);
        let seed: Hash = verifying_key[..16].try_into().expect("16 bytes");
        set_hash(inputs, &self.randomizer, &signature.randomizer);
        inputs.set(self.tree_word, u64::from(derived.bottom_tree) << 16);
        inputs.set(self.leaf_word, u64::from(derived.bottom_leaf) << 16);
        for (tree, (secret_value, path_values)) in self.fors.iter().zip(&signature.fors) {
            let (secret, path) = (&tree.secret, &tree.path);
            set_hash(inputs, secret, secret_value);
            for (sibling, value) in path.iter().zip(path_values) {
                set_hash(inputs, sibling, value);
            }
        }
        for (layer, (handles, part)) in self.layers.iter().zip(&signature.layers).enumerate() {
            inputs.set(handles.counter, u64::from(part.counter));
            for (sibling, value) in handles.path.iter().zip(&part.path) {
                set_hash(inputs, sibling, value);
            }
            let (tree, leaf) = derived.position(layer);
            let layer_byte = u8::try_from(layer).expect("two layers");
            let digits = derived.digits[layer];

            // Slots in chain-major order: (chain, position, start, input).
            let mut slots: Vec<(usize, u8, u8, Hash)> = Vec::with_capacity(SLOTS);
            let mut ends = [[0; 16]; CHAINS];
            let mut run_ends = Vec::new();
            for (i, &a) in digits.iter().enumerate() {
                let mut value = part.chains[i];
                for j in a..CHAIN_END {
                    slots.push((i, j, a, value));
                    value = chain_step(&seed, layer_byte, tree, leaf, i, j, &value);
                }
                if a < CHAIN_END {
                    run_ends.push((slots.len() - 1, i));
                }
                ends[i] = value;
            }
            slots.resize(SLOTS, (0, 0, 0, [0; 16]));
            for (k, &(i, j, s, input)) in slots.iter().enumerate() {
                set_hash(inputs, &handles.slot_inputs[k], &input);
                inputs.set(
                    handles.plan[k],
                    u64::try_from(i).expect("64 chains") | (u64::from(j) << 16),
                );
                inputs.set(handles.starts[k], u64::from(s));
            }
            for (words, value) in handles.ends.iter().zip(&ends) {
                set_hash(inputs, words, value);
            }

            // Run ends go to their chains; every other item to a chain without a step.
            let mut destination = vec![usize::MAX; ITEMS];
            let mut taken = [false; ITEMS];
            for &(slot, chain) in &run_ends {
                if slot < ITEMS && !taken[chain] {
                    destination[slot] = chain;
                    taken[chain] = true;
                }
            }
            let mut free = (0..ITEMS).filter(|&output| !taken[output]);
            for entry in &mut destination {
                if *entry == usize::MAX {
                    *entry = free.next().expect("as many outputs as items");
                }
            }
            let bits = route(&destination);
            for (w, &word) in handles.switches.iter().enumerate() {
                let value =
                    (0..32).fold(0_u64, |value, t| value | (u64::from(bits[32 * w + t]) << t));
                inputs.set(word, value);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use epoch_arithmetization::chip_system::{Chip, slot_words};
    use epoch_arithmetization::witness::{SlotWitness, StatementWitness};

    use super::*;
    use crate::signature::{SigningKey, trace};

    /// The Spend authority relation alone, as a statement, with its signature handles.
    struct Fixture {
        statement: epoch_arithmetization::statement::Statement,
        handles: SignatureInputs,
        sighash: [Value; 8],
        ak: [Value; 8],
    }

    impl Fixture {
        fn new() -> Self {
            let mut builder = StatementBuilder::new();
            let blake3 = Blake3::new(&mut builder);
            let spend_authority = SpendAuthority::new(&mut builder);
            let sighash: [Value; 8] = builder.public_input(32);
            let ak: [Value; 8] = builder.private_input(32);
            let handles = spend_authority.verify(&mut builder, blake3, ak, sighash);
            Self {
                statement: builder.finish(),
                handles,
                sighash,
                ak,
            }
        }

        /// Whether the relation holds for `signature`, assigned as made at the position
        /// `place` selects, then `forge`d.
        fn holds(
            &self,
            key: &[u8; 32],
            message: &[u8; 32],
            signature: &Signature,
            place: fn(&[u8; 32]) -> (u32, u32),
            forge: &dyn Fn(&mut StatementInputs),
        ) -> bool {
            let mut inputs = StatementInputs::new(&self.statement);
            for (words, bytes) in [(&self.sighash, message), (&self.ak, key)] {
                for (&word, value) in words.iter().zip(little_endian_words(bytes)) {
                    inputs.set(word, u64::from(value));
                }
            }
            self.handles
                .assign_at(&mut inputs, key, message, signature, place);
            forge(&mut inputs);
            let (witness, public) =
                StatementWitness::generate(&self.statement, &inputs).expect("every input is set");
            self.statement
                .chip_system()
                .check(&public, &witness)
                .is_ok()
        }
    }

    /// Forgeries of the whole relation that only one check rejects, so each case fails if
    /// its check is removed. The checks inside the control chiplet are covered by
    /// [`each_plan_rule_rejects_a_forged_plan`].
    ///
    /// - lane: a run of one step with a forged input, its chain end left honest;
    /// - link: a run of several steps whose first input is forged and the rest honest, as a
    ///   forger who knows a later chain value would skip a step;
    /// - the forced index, and the digit sum that the plan implies: signatures consistent in
    ///   every hash but breaking one rule;
    /// - the checks of `τ << 16` and `λ << 16`: signatures made at another bottom tree or
    ///   leaf than the digest selects.
    #[test]
    fn each_relation_check_rejects_a_forgery() {
        let fixture = Fixture::new();
        let key = SigningKey::generate(&[9; 32]);
        let ak = key.verifying_key();
        let message = [5; 32];
        let signature = key.sign(&message, &[0; 32]);
        let holds = |signature: &Signature, place, forge: &dyn Fn(&mut StatementInputs)| {
            fixture.holds(&ak, &message, signature, place, forge)
        };
        assert!(holds(&signature, placement, &|_| {}), "the valid signature");

        // The first slot of the run of the first chain that starts at `start`.
        let digits = trace(&ak, &message, &signature).digits[0];
        let first_slot = |start: u8| {
            let mut slot = 0;
            for &a in &digits {
                if a == start {
                    return slot;
                }
                slot += usize::from(CHAIN_END - a);
            }
            panic!("no chain starts at {start}");
        };
        let forge_input = |slot: usize| {
            let input = fixture.handles.layers[0].slot_inputs[slot];
            move |inputs: &mut StatementInputs| {
                for word in input {
                    inputs.set(word, 0);
                }
            }
        };
        assert!(
            !holds(&signature, placement, &forge_input(first_slot(2))),
            "lane"
        );
        let several = if digits.contains(&0) { 0 } else { 1 };
        assert!(
            !holds(&signature, placement, &forge_input(first_slot(several))),
            "link"
        );

        let forced = |digest: &[u8; 32]| (digest[16] >> 4) == 0 && digest[17] == 0;
        let other_leaf: fn(&[u8; 32]) -> (u32, u32) = |d| {
            let (tree, leaf) = placement(d);
            (tree, leaf ^ 1)
        };
        let other_tree: fn(&[u8; 32]) -> (u32, u32) = |d| {
            let (tree, leaf) = placement(d);
            (tree ^ 1, leaf)
        };
        let spec: fn(&[u8; 32]) -> (u32, u32) = placement;
        let cases = [
            (
                "forced index",
                key.sign_with(&message, &[0; 32], |d| !forced(d), |sum| sum == 131, spec),
                spec,
            ),
            (
                "digit sum 130",
                key.sign_with(&message, &[0; 32], forced, |sum| sum == 130, spec),
                spec,
            ),
            (
                "digit sum 132",
                key.sign_with(&message, &[0; 32], forced, |sum| sum == 132, spec),
                spec,
            ),
            (
                "leaf word",
                key.sign_with(&message, &[0; 32], forced, |sum| sum == 131, other_leaf),
                other_leaf,
            ),
            (
                "tree word",
                key.sign_with(&message, &[0; 32], forced, |sum| sum == 131, other_tree),
                other_tree,
            ),
        ];
        for (rule, broken, place) in &cases {
            assert!(!holds(broken, *place, &|_| {}), "{rule}");
        }
    }

    /// Whether the control chiplet holds for `digits`, a plan of 61 slots `(chain,
    /// position, start)`, and a route that sends each run end to `end_output(slot, chain)`
    /// and every other item to the remaining outputs in order. `extra` is XORed into the
    /// plan word of each listed slot.
    fn control_holds(
        digits: &[u8; CHAINS],
        slots: &[(usize, u8, u8)],
        end_output: &dyn Fn(usize, usize) -> usize,
        extra: &[(usize, u64)],
    ) -> bool {
        assert_eq!(slots.len(), SLOTS);
        let mut destination = vec![usize::MAX; ITEMS];
        let mut taken = [false; ITEMS];
        for (k, &(chain, position, _)) in slots.iter().enumerate() {
            if position >= 2 {
                destination[k] = end_output(k, chain);
                taken[destination[k]] = true;
            }
        }
        let mut free = (0..ITEMS).filter(|&output| !taken[output]);
        for entry in &mut destination {
            if *entry == usize::MAX {
                *entry = free.next().expect("as many outputs as items");
            }
        }
        let bits = route(&destination);
        let mut inputs: Vec<u64> = (0..4)
            .map(|w| {
                (0..16).fold(0, |word, t| {
                    word | (u64::from(digits[16 * w + t]) << (2 * t))
                })
            })
            .collect();
        inputs.extend(slots.iter().enumerate().map(|(k, &(chain, position, _))| {
            let flip = extra
                .iter()
                .filter(|&&(slot, _)| slot == k)
                .fold(0, |x, &(_, bits)| x ^ bits);
            (chain as u64 | (u64::from(position) << 16)) ^ flip
        }));
        inputs.extend(slots.iter().map(|&(_, _, start)| u64::from(start)));
        inputs.extend(
            (0..SWITCH_WORDS)
                .map(|w| (0..32).fold(0, |word, t| word | (u64::from(bits[32 * w + t]) << t))),
        );
        let subcircuit = control_subcircuit();
        let witness = SlotWitness::generate(&subcircuit, &inputs);
        Chip::new("control", subcircuit.gates())
            .check(&slot_words(subcircuit.gates(), witness.values()))
            .is_ok()
    }

    /// Digits: `starts[c]` for the listed chains, 2 for the next `twos` chains, 3 after.
    fn digits_of(starts: &[u8], twos: usize) -> [u8; CHAINS] {
        core::array::from_fn(|i| {
            if i < starts.len() {
                starts[i]
            } else if i < starts.len() + twos {
                2
            } else {
                3
            }
        })
    }

    /// One-step runs for chains `from..to`, which have digit 2.
    fn single_steps(from: usize, to: usize) -> Vec<(usize, u8, u8)> {
        (from..to).map(|chain| (chain, 2, 2)).collect()
    }

    /// Forged plans and routes that break exactly one rule of the control chiplet and keep
    /// every other rule and the slot count. A digit sum other than 131 makes room for a run
    /// of the wrong length. Each case fails if its rule is removed.
    #[test]
    fn each_plan_rule_rejects_a_forged_plan() {
        let own = |_: usize, chain: usize| chain;
        let honest = digits_of(&[], 61);
        assert!(
            control_holds(&honest, &single_steps(0, 61), &own, &[]),
            "an honest plan"
        );

        // A run for chain 61 (digit 3) in place of chain 0's, landing on chain 61.
        let mut plan = single_steps(0, 61);
        plan[0] = (61, 3, 3);
        assert!(
            !control_holds(&honest, &plan, &own, &[]),
            "run ends land on active chains"
        );

        let swapped = |_: usize, chain: usize| match chain {
            0 => 1,
            1 => 0,
            other => other,
        };
        assert!(
            !control_holds(&honest, &single_steps(0, 61), &swapped, &[]),
            "tag chain"
        );

        // Chain 0 (digit 1) takes one step from 2, chain 1 (digit 2) two from 1.
        let digits = digits_of(&[1], 59);
        let mut plan = vec![(0, 2, 2), (1, 1, 1), (1, 2, 1)];
        plan.extend(single_steps(2, 60));
        assert!(!control_holds(&digits, &plan, &own, &[]), "tag start");

        // Chains 0 and 1 (digit 1) exchange their second steps.
        let digits = digits_of(&[1, 1], 57);
        let mut plan = vec![(0, 1, 1), (1, 2, 1), (1, 1, 1), (0, 2, 1)];
        plan.extend(single_steps(2, 59));
        assert!(!control_holds(&digits, &plan, &own, &[]), "same chain");

        // Digit sum 132: chain 0 (digit 0) repeats position 0. Only bit 0 is wrong.
        let digits = digits_of(&[0], 57);
        let mut plan = vec![(0, 0, 0), (0, 0, 0), (0, 1, 0), (0, 2, 0)];
        plan.extend(single_steps(1, 58));
        assert!(
            !control_holds(&digits, &plan, &own, &[]),
            "next position, bit 0"
        );

        // Digit sum 133: chain 0 (digit 1) goes from position 1 back to 0. Only bit 1 is
        // wrong.
        let digits = digits_of(&[1], 57);
        let mut plan = vec![(0, 1, 1), (0, 0, 1), (0, 1, 1), (0, 2, 1)];
        plan.extend(single_steps(1, 58));
        assert!(
            !control_holds(&digits, &plan, &own, &[]),
            "next position, bit 1"
        );

        // Digit sum 132: chain 0 (digit 1) starts at 0 and changes its start mid-run.
        let digits = digits_of(&[1], 58);
        let mut plan = vec![(0, 0, 0), (0, 1, 1), (0, 2, 1)];
        plan.extend(single_steps(1, 59));
        assert!(!control_holds(&digits, &plan, &own, &[]), "same start");

        // The same run with start 1 from its first slot: as a later run, then as the first.
        let mut plan = single_steps(1, 59);
        plan.extend([(0, 0, 1), (0, 1, 1), (0, 2, 1)]);
        assert!(!control_holds(&digits, &plan, &own, &[]), "own start");
        let mut plan = vec![(0, 0, 1), (0, 1, 1), (0, 2, 1)];
        plan.extend(single_steps(1, 59));
        assert!(!control_holds(&digits, &plan, &own, &[]), "first slot");

        assert!(
            !control_holds(&honest, &single_steps(0, 61), &own, &[(5, 1 << 8)]),
            "unused plan bits"
        );
    }

    /// The routing sends every item to its destination, for permutations with many cycles.
    #[test]
    fn routing_realizes_the_permutation() {
        let mut state = 1_u64;
        for _ in 0..50 {
            let mut destination: Vec<usize> = (0..ITEMS).collect();
            for i in (1..ITEMS).rev() {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1);
                let j = usize::try_from(state >> 33).expect("small") % (i + 1);
                destination.swap(i, j);
            }
            let bits = route(&destination);
            assert_eq!(bits.len(), SWITCHES);
            let routed = benes(
                (0..ITEMS).collect(),
                |s, x, y| {
                    if bits[s] { (y, x) } else { (x, y) }
                },
            );
            for (item, &output) in destination.iter().enumerate() {
                assert_eq!(routed[output], item);
            }
        }
    }
}
