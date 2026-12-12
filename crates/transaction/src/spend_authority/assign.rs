//! Assigning a signature to the private inputs of spend authority.

use epoch_arithmetization::statement::Value;
use epoch_arithmetization::witness::StatementInputs;
use epoch_arithmetization_gadgets::benes::route;

use super::{ITEMS, SLOTS, SignatureInputs};
use crate::little_endian_words;
use epoch_primitives::signature::{
    CHAIN_END, CHAINS, Hash, Signature, chain_step, placement, trace_at,
};

/// Where each item goes: each run end `(item, chain)` to its chain, the first to claim it,
/// and every other item to the remaining outputs in order. Items past the last are ignored.
pub(super) fn destinations(run_ends: impl IntoIterator<Item = (usize, usize)>) -> Vec<usize> {
    let mut destination = vec![usize::MAX; ITEMS];
    let mut taken = [false; ITEMS];
    for (item, chain) in run_ends {
        if item < ITEMS && !taken[chain] {
            destination[item] = chain;
            taken[chain] = true;
        }
    }
    let mut free = (0..ITEMS).filter(|&output| !taken[output]);
    for entry in &mut destination {
        if *entry == usize::MAX {
            *entry = free.next().expect("as many outputs as items");
        }
    }
    destination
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
    pub(super) fn assign_at(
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

            let bits = route(&destinations(run_ends.iter().copied()));
            for (w, &word) in handles.switches.iter().enumerate() {
                let value =
                    (0..32).fold(0_u64, |value, t| value | (u64::from(bits[32 * w + t]) << t));
                inputs.set(word, value);
            }
        }
    }
}
