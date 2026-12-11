//! Checks the compression subcircuit against the standard `blake3` crate, and its witness
//! against the reference lowering.

use epoch_arithmetization::chip_system::{Chip, slot_words};
use epoch_arithmetization::ir::Subcircuit;
use epoch_arithmetization::witness::SlotWitness;
use epoch_arithmetization_gadgets::blake3::{
    CHUNK_END, CHUNK_START, IV, ROOT, compression_subcircuit,
};

/// Inputs, in declaration order, for hashing `message` as a single root block.
fn root_block_inputs(message: &[u8]) -> Vec<u64> {
    assert!(message.len() <= 64);
    let mut block = [0_u8; 64];
    block[..message.len()].copy_from_slice(message);
    let block_words = block
        .chunks(4)
        .map(|word| u32::from_le_bytes(word.try_into().expect("4 bytes")));
    let block_length = u32::try_from(message.len()).expect("at most 64");
    IV.into_iter()
        .chain(block_words)
        .chain([block_length, CHUNK_START | CHUNK_END | ROOT, 0, 0])
        .map(u64::from)
        .collect()
}

/// The output words of `witness`, as little-endian bytes.
fn output_bytes(subcircuit: &Subcircuit, witness: &SlotWitness) -> Vec<u8> {
    subcircuit
        .outputs()
        .iter()
        .flat_map(|output| {
            let word = u32::try_from(witness.value(output.committed)).expect("a 32-bit word");
            word.to_le_bytes()
        })
        .collect()
}

fn test_message(len: usize) -> Vec<u8> {
    // Bytes from the native hash, so that messages are not simple patterns.
    let mut bytes = vec![0; len];
    blake3::Hasher::new()
        .update(&len.to_le_bytes())
        .finalize_xof()
        .fill(&mut bytes);
    bytes
}

#[test]
fn output_matches_the_native_hash() {
    let subcircuit = compression_subcircuit();
    for len in [0, 1, 31, 32, 33, 63, 64] {
        let message = test_message(len);
        let witness = SlotWitness::generate(&subcircuit, &root_block_inputs(&message));
        assert_eq!(
            output_bytes(&subcircuit, &witness),
            blake3::hash(&message).as_bytes(),
            "message length {len}"
        );
    }
}

/// The chip has about 400,000 bit references, so each check is costly. Rather than flip
/// every bit, as the IR's own tests do on a small circuit, this flips the low and high bit of
/// the first and last input, of the first and last vector the compression commits, and of
/// the first and last output.
#[test]
fn honest_witness_satisfies_and_tampering_is_rejected() {
    let subcircuit = compression_subcircuit();
    let gates = subcircuit.gates();
    let chip = Chip::new("compression", gates);
    let witness = SlotWitness::generate(&subcircuit, &root_block_inputs(&test_message(64)));
    let mut values = witness.values().to_vec();
    chip.check(&slot_words(gates, &values)).unwrap();

    let inputs = subcircuit.inputs().len();
    let outputs = subcircuit.outputs();
    let vectors = [
        ("the first input", 0),
        ("the last input", inputs - 1),
        ("the first committed vector", inputs),
        (
            "the last committed vector",
            gates.committed_widths().len() - 1,
        ),
        ("the first output", outputs[0].committed.index()),
        (
            "the last output",
            outputs[outputs.len() - 1].committed.index(),
        ),
    ];
    for (kind, vector) in vectors {
        let width = gates.committed_widths()[vector];
        for bit in [0, width - 1] {
            values[vector] ^= 1 << bit;
            assert!(
                chip.check(&slot_words(gates, &values)).is_err(),
                "flipping bit {bit} of {kind} was accepted"
            );
            values[vector] ^= 1 << bit;
        }
    }
}

#[test]
fn costs_match_the_documentation() {
    let cost = compression_subcircuit().cost();
    assert_eq!(cost.and_rows, 11_392);
    assert_eq!(cost.committed_bits, 12_226);
}

/// With a swap bit set, the compression hashes the block with its halves exchanged.
#[test]
fn swap_bits_exchange_the_halves_of_the_block() {
    let subcircuit = compression_subcircuit();
    let message = test_message(64);
    let wide = [&message[32..], &message[..32]].concat();
    let narrow = [&message[16..32], &message[..16], &message[32..]].concat();
    for (name, swapped) in [("swap_wide", wide), ("swap_narrow", narrow)] {
        let bit = subcircuit
            .inputs()
            .iter()
            .position(|input| input.name == name)
            .expect("the subcircuit has this swap bit");
        let mut inputs = root_block_inputs(&message);
        inputs[bit] = 1;
        let witness = SlotWitness::generate(&subcircuit, &inputs);
        assert_eq!(
            output_bytes(&subcircuit, &witness),
            blake3::hash(&swapped).as_bytes(),
            "{name}"
        );
    }
}
