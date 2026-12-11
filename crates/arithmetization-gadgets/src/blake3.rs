//! BLAKE3: the compression function as a subcircuit, and the [`Blake3`] gadget that hashes
//! with it.
//!
//! This follows Section 2 of the BLAKE3 specification. Each compression has 7 rounds of
//! 8 quarter-rounds, called G. XOR and rotation are free, so the constraints come from the
//! additions inside G, and from the conditional swap of the block that a Merkle node needs
//! before it hashes.

use epoch_arithmetization::ir::{Subcircuit, SubcircuitBuilder, Vector};
use epoch_arithmetization::statement::{CallInputs, ChipletHandle, StatementBuilder, Value};

/// The BLAKE3 initialization vector, which is also its default chaining value.
pub const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

/// Domain flag: this block starts a chunk.
pub const CHUNK_START: u32 = 1 << 0;
/// Domain flag: this block ends a chunk.
pub const CHUNK_END: u32 = 1 << 1;
/// Domain flag: this block produces the root output.
pub const ROOT: u32 = 1 << 3;
/// Domain flag: the hash is keyed.
const KEYED_HASH: u32 = 1 << 4;

/// Bytes in one block.
const BLOCK_BYTES: usize = 64;
/// Blocks in one chunk.
const CHUNK_BLOCKS: usize = 16;

const ROUNDS: usize = 7;
const MESSAGE_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// BLAKE3 hashing in a statement: a handle to the statement's compression chiplet.
///
/// Make one with [`Blake3::new`] per statement, and pass it to every gadget that hashes, so
/// all compressions share one chiplet. The handle is a plain copyable id; each method takes
/// the builder for the duration of the call.
#[derive(Clone, Copy, Debug)]
pub struct Blake3 {
    chiplet: ChipletHandle,
}

impl Blake3 {
    /// Adds the compression chiplet to `builder`.
    pub fn new(builder: &mut StatementBuilder) -> Self {
        Self {
            chiplet: builder.add_chiplet("blake3 compression", compression_subcircuit()),
        }
    }

    /// BLAKE3's `keyed_hash` of a message of at most one chunk, with a 32-byte output.
    ///
    /// `key` is 8 words. `message` holds the message as little-endian 32-bit words. If the
    /// last word is partly filled, its unused high bytes are constrained to zero. A longer
    /// message would need the chunk counter and parent nodes, which this does not build.
    ///
    /// # Panics
    ///
    /// Panics if `length` is 0 or above 1,024 bytes, `message` does not have exactly the
    /// words that hold `length` bytes, a word is not 32 bits wide, or the unused bytes of
    /// the last word come from a public input alone, which no copy constraint can assert.
    pub fn keyed_hash(
        self,
        builder: &mut StatementBuilder,
        key: [Value; 8],
        message: &[Value],
        length: usize,
    ) -> [Value; 8] {
        let digest = self.hash(builder, key, message, length, Swap::None);
        let used_bits = 8 * u32::try_from(length % 4).expect("below 4");
        if used_bits != 0 {
            let last = message[message.len() - 1];
            let unused = builder.slice(last, used_bits, 32 - used_bits);
            builder.assert_zero(unused);
        }
        digest
    }

    /// A 32-byte Merkle node, as in the note commitment tree: the keyed hash of `child` and
    /// `sibling`, with `child` first if `bit` is 0 and second if it is 1.
    ///
    /// # Panics
    ///
    /// Panics if `bit` is not 1 bit wide or a word is not 32 bits wide.
    pub fn merkle_node(
        self,
        builder: &mut StatementBuilder,
        key: [Value; 8],
        child: [Value; 8],
        sibling: [Value; 8],
        bit: Value,
    ) -> [Value; 8] {
        let message = [child, sibling].concat();
        self.hash(builder, key, &message, 64, Swap::Wide(bit))
    }

    /// The root of a 32-byte Merkle tree above `leaf`.
    ///
    /// `path` lists, from the leaf up, each layer's sibling and position bit: the bit is 0 if
    /// the node so far is the left child and 1 if it is the right. Layer `l` hashes under
    /// `keys[l]`.
    ///
    /// # Panics
    ///
    /// Panics if `keys` and `path` differ in length, or as [`merkle_node`](Self::merkle_node)
    /// does.
    pub fn merkle_root(
        self,
        builder: &mut StatementBuilder,
        keys: &[[Value; 8]],
        leaf: [Value; 8],
        path: &[([Value; 8], Value)],
    ) -> [Value; 8] {
        assert_eq!(keys.len(), path.len(), "one key per layer of the path");
        keys.iter()
            .zip(path)
            .fold(leaf, |node, (&key, &(sibling, bit))| {
                self.merkle_node(builder, key, node, sibling, bit)
            })
    }

    /// A 16-byte Merkle node, as in the signature's trees: the keyed hash of `child` and
    /// `sibling`, with `child` first if `bit` is 0 and second if it is 1.
    ///
    /// # Panics
    ///
    /// Panics if `bit` is not 1 bit wide or a word is not 32 bits wide.
    pub fn narrow_merkle_node(
        self,
        builder: &mut StatementBuilder,
        key: [Value; 8],
        child: [Value; 4],
        sibling: [Value; 4],
        bit: Value,
    ) -> [Value; 8] {
        let message = [child, sibling].concat();
        self.hash(builder, key, &message, 32, Swap::Narrow(bit))
    }

    /// The keyed hash, with `swap` applied to the first block.
    fn hash(
        self,
        builder: &mut StatementBuilder,
        key: [Value; 8],
        message: &[Value],
        length: usize,
        swap: Swap,
    ) -> [Value; 8] {
        assert!(
            (1..=CHUNK_BLOCKS * BLOCK_BYTES).contains(&length),
            "a message of one chunk has 1 to 1,024 bytes"
        );
        assert_eq!(
            message.len(),
            length.div_ceil(4),
            "the message words hold exactly the length"
        );
        let blocks = length.div_ceil(BLOCK_BYTES);
        let zero = builder.constant(32, 0);
        let mut chaining_value = key;
        for index in 0..blocks {
            let words = &message[index * 16..message.len().min(index * 16 + 16)];
            let block: [Value; 16] =
                core::array::from_fn(|i| words.get(i).copied().unwrap_or(zero));
            let last = index + 1 == blocks;
            let mut flags = KEYED_HASH;
            if index == 0 {
                flags |= CHUNK_START;
            }
            if last {
                flags |= CHUNK_END | ROOT;
            }
            let block_length = if last {
                length - index * BLOCK_BYTES
            } else {
                BLOCK_BYTES
            };
            let inputs = CompressionInputs {
                chaining_value,
                block,
                block_length: builder
                    .constant(32, u64::try_from(block_length).expect("at most 64")),
                flags: builder.constant(32, u64::from(flags)),
                swap: if index == 0 { swap } else { Swap::None },
            };
            let call = inputs.call_inputs(builder);
            chaining_value = builder.call(self.chiplet, call).outputs("output");
        }
        chaining_value
    }
}

/// The conditional swap a compression applies to its block before hashing.
#[derive(Clone, Copy, Debug)]
enum Swap {
    /// Both swap bits pinned to 0.
    None,
    /// Words 0–7 with words 8–15 when the bit is 1.
    Wide(Value),
    /// Words 0–3 with words 4–7 when the bit is 1.
    Narrow(Value),
}

/// The inputs to one compression, all 32-bit words except the swap.
#[derive(Clone, Copy, Debug)]
struct CompressionInputs {
    chaining_value: [Value; 8],
    block: [Value; 16],
    block_length: Value,
    flags: Value,
    swap: Swap,
}

impl CompressionInputs {
    /// The inputs of a call to [`compression_subcircuit`]. The swap bit that `swap` does not
    /// use is pinned to 0.
    fn call_inputs(&self, builder: &mut StatementBuilder) -> CallInputs {
        let zero = builder.constant(1, 0);
        let (wide, narrow) = match self.swap {
            Swap::None => (zero, zero),
            Swap::Wide(bit) => (bit, zero),
            Swap::Narrow(bit) => (zero, bit),
        };
        CallInputs::new()
            .inputs("chaining_value", &self.chaining_value)
            .inputs("block", &self.block)
            .input("block_length", self.block_length)
            .input("flags", self.flags)
            .input("swap_wide", wide)
            .input("swap_narrow", narrow)
    }
}

/// One BLAKE3 compression of a block of the first chunk, with the next chaining value as its
/// output.
///
/// The inputs are the chaining value (8 words, `chaining_value_0` onward), the block (16
/// words, `block_0` onward), `block_length`, `flags`, and the swap bits `swap_wide` and
/// `swap_narrow`. The outputs are `output_0` to `output_7`. The counter is zero, as it is
/// for the first chunk.
///
/// Before the rounds, the block is swapped: first words 0–3 with 4–7 if the narrow bit is
/// 1, then words 0–7 with 8–15 if the wide bit is 1. Each swap of a pair `(x, y)` commits
/// `t = bit · (x ⊕ y)` and uses `(x ⊕ t, y ⊕ t)`. With both bits set the result is the
/// narrow swap followed by the wide one, which no tree uses; the gadget pins the bit it does
/// not use to 0 in every call.
///
/// The output is words 0 to 7 of the compression output, `state[i] ^ state[i + 8]`. Words
/// 8 to 15, which only extended output reads, are not computed.
///
/// Per slot this costs 11,392 R1CS rows: 336 additions of 32 rows each, 384 swap rows, and
/// 256 rows that tie the output bits to their expressions. It commits 12,226 bits:
/// 834 input bits, 384 swap bits, 10,752 sum bits and 256 output bits. A slot
/// is 2^14 rows and columns either way, so the swap and output rows fit in what would be
/// padding.
pub fn compression_subcircuit() -> Subcircuit {
    let mut builder = SubcircuitBuilder::new();
    let chaining_value: [Vector; 8] = builder.inputs("chaining_value", 32);
    let block: [Vector; 16] = builder.inputs("block", 32);
    let block_length = builder.input("block_length", 32);
    let flags = builder.input("flags", 32);
    let swap_wide = builder.input("swap_wide", 1);
    let swap_narrow = builder.input("swap_narrow", 1);

    let mut block = block;
    swap_halves(&mut builder, &mut block[..8], swap_narrow);
    swap_halves(&mut builder, &mut block, swap_wide);

    let iv = IV.map(|word| builder.constant(32, u64::from(word)));
    let counter = builder.constant(32, 0);
    let mut state = [
        chaining_value[0],
        chaining_value[1],
        chaining_value[2],
        chaining_value[3],
        chaining_value[4],
        chaining_value[5],
        chaining_value[6],
        chaining_value[7],
        iv[0],
        iv[1],
        iv[2],
        iv[3],
        counter,
        counter,
        block_length,
        flags,
    ];

    let mut message = block;
    for _ in 0..ROUNDS {
        apply_round(&mut builder, &mut state, &message);
        message = MESSAGE_PERMUTATION.map(|source| message[source]);
    }

    for i in 0..8 {
        let word = builder.xor(state[i], state[i + 8]);
        builder.output(&format!("output_{i}"), word);
    }
    builder.finish()
}

/// Swaps the two halves of `words` if `bit` is 1.
fn swap_halves(builder: &mut SubcircuitBuilder, words: &mut [Vector], bit: Vector) {
    let half = words.len() / 2;
    let mask = builder.broadcast(bit, 32);
    for i in 0..half {
        let (x, y) = (words[i], words[i + half]);
        let difference = builder.xor(x, y);
        let t = builder.and(mask, difference);
        words[i] = builder.xor(x, t);
        words[i + half] = builder.xor(y, t);
    }
}

fn apply_round(builder: &mut SubcircuitBuilder, state: &mut [Vector; 16], message: &[Vector; 16]) {
    // Columns.
    quarter_round(builder, state, [0, 4, 8, 12], message[0], message[1]);
    quarter_round(builder, state, [1, 5, 9, 13], message[2], message[3]);
    quarter_round(builder, state, [2, 6, 10, 14], message[4], message[5]);
    quarter_round(builder, state, [3, 7, 11, 15], message[6], message[7]);
    // Diagonals.
    quarter_round(builder, state, [0, 5, 10, 15], message[8], message[9]);
    quarter_round(builder, state, [1, 6, 11, 12], message[10], message[11]);
    quarter_round(builder, state, [2, 7, 8, 13], message[12], message[13]);
    quarter_round(builder, state, [3, 4, 9, 14], message[14], message[15]);
}

/// The function G: 6 additions.
///
/// Each addition whose result is XORed into `d` or `b` commits that XOR instead of the sum
/// ([`SubcircuitBuilder::wrapping_add_xor`]), so every `d` and `b` is a rotation of one
/// committed vector, and every `a` and `c` an XOR of two.
fn quarter_round(
    builder: &mut SubcircuitBuilder,
    state: &mut [Vector; 16],
    [a, b, c, d]: [usize; 4],
    message_x: Vector,
    message_y: Vector,
) {
    let sum = builder.wrapping_add(state[a], state[b]);
    let mixed;
    (state[a], mixed) = builder.wrapping_add_xor(sum, message_x, state[d]);
    state[d] = builder.rotate_right(mixed, 16);
    let mixed;
    (state[c], mixed) = builder.wrapping_add_xor(state[c], state[d], state[b]);
    state[b] = builder.rotate_right(mixed, 12);
    let sum = builder.wrapping_add(state[a], state[b]);
    let mixed;
    (state[a], mixed) = builder.wrapping_add_xor(sum, message_y, state[d]);
    state[d] = builder.rotate_right(mixed, 8);
    let mixed;
    (state[c], mixed) = builder.wrapping_add_xor(state[c], state[d], state[b]);
    state[b] = builder.rotate_right(mixed, 7);
}
