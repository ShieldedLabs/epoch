//! Keyed BLAKE3 hashing built end to end as a statement, checked against the whole relation
//! and the standard `blake3` crate.

use epoch_arithmetization::chip_system::Violation;
use epoch_arithmetization::statement::{PublicId, PublicValues};
use epoch_arithmetization::statement::{Statement, StatementBuilder, Value};
use epoch_arithmetization::witness::{StatementInputs, StatementWitness};
use epoch_arithmetization_gadgets::blake3::Blake3;

/// A message that ends in a partly filled block and a partly filled word.
const LENGTH: usize = 1_001;
/// The second message: two whole words.
const SECOND_LENGTH: usize = 8;

fn words_of(bytes: &[u8]) -> Vec<u32> {
    bytes
        .chunks(4)
        .map(|chunk| {
            let mut word = [0; 4];
            word[..chunk.len()].copy_from_slice(chunk);
            u32::from_le_bytes(word)
        })
        .collect()
}

fn generate(statement: &Statement, inputs: &StatementInputs) -> PublicValues {
    let (witness, public) =
        StatementWitness::generate(statement, inputs).expect("the inputs are complete");
    statement
        .chip_system()
        .check(public.words(), witness.words())
        .expect("the witness satisfies the relation");
    public
}

fn digest_bytes(public: &PublicValues, ids: &[PublicId]) -> Vec<u8> {
    ids.iter()
        .flat_map(|&id| {
            u32::try_from(public.value(id))
                .expect("a 32-bit word")
                .to_le_bytes()
        })
        .collect()
}

/// A keyed hash of one chunk, ending mid-block, then a second keyed hash whose key is the
/// first digest rotated by 2 bytes: every key word is assembled from bit ranges of two
/// digest words at offsets, which tests placements on the real compression.
#[test]
fn keyed_hashes_satisfy_the_relation_and_match_the_native_hash() {
    let mut builder = StatementBuilder::new();
    let blake3 = Blake3::new(&mut builder);
    let key: [Value; 8] = builder.private_input(32);
    let message: Vec<Value> = (0..LENGTH.div_ceil(4))
        .map(|_| builder.private_input::<1>(32)[0])
        .collect();
    let [second_message_low, second_message_high] = builder.private_input(32);
    let digest = blake3.keyed_hash(&mut builder, key, &message, LENGTH);
    let rotated_key: [Value; 8] = core::array::from_fn(|i| {
        let high = builder.slice(digest[i], 16, 16);
        let low = builder.slice(digest[(i + 1) % 8], 0, 16);
        builder.concat(32, &[(high, 0), (low, 16)])
    });
    let second = blake3.keyed_hash(
        &mut builder,
        rotated_key,
        &[second_message_low, second_message_high],
        SECOND_LENGTH,
    );
    let first_ids = builder.public_output(&digest);
    let second_ids = builder.public_output(&second);
    let statement = builder.finish();

    let mut bytes = vec![0_u8; 32 + LENGTH + SECOND_LENGTH];
    blake3::Hasher::new()
        .update(b"keyed hash test")
        .finalize_xof()
        .fill(&mut bytes);
    let (key_bytes, rest) = bytes.split_at(32);
    let (message_bytes, second_bytes) = rest.split_at(LENGTH);
    let mut inputs = StatementInputs::new(&statement);
    let message_values = key.iter().chain(&message);
    let message_words = words_of(key_bytes)
        .into_iter()
        .chain(words_of(message_bytes));
    for (&value, word) in message_values.zip(message_words) {
        inputs.set(value, u64::from(word));
    }
    let second_words = words_of(second_bytes);
    inputs.set(second_message_low, u64::from(second_words[0]));
    inputs.set(second_message_high, u64::from(second_words[1]));
    let public = generate(&statement, &inputs);

    let key_array: [u8; 32] = key_bytes.try_into().expect("32 bytes");
    let native = blake3::keyed_hash(&key_array, message_bytes);
    assert_eq!(digest_bytes(&public, &first_ids), native.as_bytes());
    let mut rotated = *native.as_bytes();
    rotated.rotate_left(2);
    let native_second = blake3::keyed_hash(&rotated, second_bytes);
    assert_eq!(digest_bytes(&public, &second_ids), native_second.as_bytes());
}

/// Merkle nodes of both sizes: a 32-byte node with the child second (bit 1), and a 16-byte
/// node over half of it with the child first (bit 0).
#[test]
fn merkle_nodes_order_child_and_sibling_by_the_bit() {
    let mut builder = StatementBuilder::new();
    let blake3 = Blake3::new(&mut builder);
    let key: [Value; 8] = builder.private_input(32);
    let child: [Value; 8] = builder.private_input(32);
    let wide_sibling: [Value; 8] = builder.private_input(32);
    let narrow_sibling: [Value; 4] = builder.private_input(32);
    let [wide_bit, narrow_bit] = builder.private_input(1);
    let wide = blake3.merkle_node(&mut builder, key, child, wide_sibling, wide_bit);
    let wide_half = [wide[0], wide[1], wide[2], wide[3]];
    let narrow =
        blake3.narrow_merkle_node(&mut builder, key, wide_half, narrow_sibling, narrow_bit);
    let wide_ids = builder.public_output(&wide);
    let narrow_ids = builder.public_output(&narrow);
    let statement = builder.finish();

    let mut bytes = vec![0_u8; 32 + 32 + 32 + 16];
    blake3::Hasher::new()
        .update(b"merkle node test")
        .finalize_xof()
        .fill(&mut bytes);
    let (key_bytes, rest) = bytes.split_at(32);
    let (child_bytes, rest) = rest.split_at(32);
    let (wide_sibling_bytes, narrow_sibling_bytes) = rest.split_at(32);
    let mut inputs = StatementInputs::new(&statement);
    let values = key
        .iter()
        .chain(&child)
        .chain(&wide_sibling)
        .chain(&narrow_sibling);
    for (&value, word) in values.zip(words_of(&bytes)) {
        inputs.set(value, u64::from(word));
    }
    inputs.set(wide_bit, 1);
    inputs.set(narrow_bit, 0);
    let public = generate(&statement, &inputs);

    let key_array: [u8; 32] = key_bytes.try_into().expect("32 bytes");
    let native_wide = blake3::keyed_hash(&key_array, &[wide_sibling_bytes, child_bytes].concat());
    assert_eq!(digest_bytes(&public, &wide_ids), native_wide.as_bytes());
    let narrow_message = [&native_wide.as_bytes()[..16], narrow_sibling_bytes].concat();
    let native_narrow = blake3::keyed_hash(&key_array, &narrow_message);
    assert_eq!(digest_bytes(&public, &narrow_ids), native_narrow.as_bytes());
}

/// The unused bytes of a partly filled last word are constrained, so a prover cannot hash a
/// different message under the same length.
#[test]
fn unused_bytes_of_the_last_word_must_be_zero() {
    let mut builder = StatementBuilder::new();
    let blake3 = Blake3::new(&mut builder);
    let key: [Value; 8] = builder.private_input(32);
    let [word] = builder.private_input(32);
    let digest = blake3.keyed_hash(&mut builder, key, &[word], 3);
    builder.public_output(&digest);
    let statement = builder.finish();

    let mut inputs = StatementInputs::new(&statement);
    for value in key {
        inputs.set(value, 0);
    }
    // Three message bytes, and a fourth that the length leaves unused.
    inputs.set(word, 0xffab_cdef);
    let (witness, public) =
        StatementWitness::generate(&statement, &inputs).expect("the inputs are complete");
    assert!(matches!(
        statement
            .chip_system()
            .check(public.words(), witness.words()),
        Err(Violation::IoCheck(_))
    ));
}
