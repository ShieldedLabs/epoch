//! A transaction's values, assigned to the inputs of its statement.
//!
//! The witness contains secrets: like the arithmetization's witness types, these types do
//! not implement `Debug` and are zeroized on drop.

use epoch_arithmetization::statement::Value;
use epoch_arithmetization::witness::StatementInputs;
use zeroize::Zeroize;

use epoch_primitives::note::TREE_DEPTH;

use crate::circuit::TransactionCircuit;
use crate::little_endian_words;
use epoch_primitives::signature::Signature;

/// The values of one Action.
///
/// A dummy spend has `value_old` 0, fresh random `rho_old` and `rcm_old`, and a zero
/// position and siblings.
pub struct ActionWitness {
    /// The spent note's diversifier.
    pub diversifier: [u8; 11],
    /// The spent note's value.
    pub value_old: u64,
    /// The spent note's `ρ`.
    pub rho_old: [u8; 32],
    /// The spent note's commitment trapdoor.
    pub rcm_old: [u8; 32],
    /// The spent note's position in the tree.
    pub position: u32,
    /// The spent note's Merkle path, from the leaf up.
    pub siblings: [[u8; 32]; TREE_DEPTH],
    /// The new note's paying key.
    pub apk_new: [u8; 32],
    /// The new note's value.
    pub value_new: u64,
    /// The new note's commitment trapdoor.
    pub rcm_new: [u8; 32],
}

/// The values of a transaction: its keys, its public inputs and its Actions. It holds the
/// public inputs too, so that one value assigns every input of the statement.
pub struct TransactionWitness {
    /// The sighash: the transaction digest the signature signs.
    pub sighash: [u8; 32],
    /// The signature by `ak` on the sighash.
    pub signature: Signature,
    /// The spend validating key, `P ‖ rt`.
    pub ak: [u8; 32],
    /// The nullifier deriving key.
    pub nk: [u8; 32],
    /// The anchor.
    pub anchor: [u8; 32],
    /// The value balance.
    pub value_balance: i64,
    /// Whether spends of non-zero value are enabled.
    pub enable_spends: bool,
    /// Whether outputs of non-zero value are enabled.
    pub enable_outputs: bool,
    /// The Actions, in order.
    pub actions: Vec<ActionWitness>,
}

impl Drop for ActionWitness {
    fn drop(&mut self) {
        self.diversifier.zeroize();
        self.value_old.zeroize();
        self.rho_old.zeroize();
        self.rcm_old.zeroize();
        self.position.zeroize();
        self.siblings.zeroize();
        self.apk_new.zeroize();
        self.value_new.zeroize();
        self.rcm_new.zeroize();
    }
}

impl Drop for TransactionWitness {
    /// Zeroizes the keys and the signature. Each Action zeroizes itself.
    fn drop(&mut self) {
        self.ak.zeroize();
        self.nk.zeroize();
        self.signature.zeroize();
    }
}

impl TransactionWitness {
    /// Assigns these values to the inputs of `circuit`.
    ///
    /// # Panics
    ///
    /// Panics if the number of Actions differs from the circuit's.
    pub fn assign(&self, circuit: &TransactionCircuit) -> StatementInputs {
        assert_eq!(
            self.actions.len(),
            circuit.actions.len(),
            "one witness per Action"
        );
        let mut inputs = StatementInputs::new(circuit.statement());
        set_bytes(&mut inputs, &circuit.sighash, &self.sighash);
        circuit
            .signature
            .assign(&mut inputs, &self.ak, &self.sighash, &self.signature);
        set_bytes(&mut inputs, &circuit.ak, &self.ak);
        set_bytes(&mut inputs, &circuit.nk, &self.nk);
        set_bytes(&mut inputs, &circuit.anchor, &self.anchor);
        inputs.set(
            circuit.value_balance,
            u64::from_le_bytes(self.value_balance.to_le_bytes()),
        );
        inputs.set(circuit.enable_spends, u64::from(self.enable_spends));
        inputs.set(circuit.enable_outputs, u64::from(self.enable_outputs));
        for (handles, action) in circuit.actions.iter().zip(&self.actions) {
            set_bytes(&mut inputs, &handles.diversifier, &action.diversifier);
            inputs.set(handles.value_old, action.value_old);
            set_bytes(&mut inputs, &handles.rho_old, &action.rho_old);
            set_bytes(&mut inputs, &handles.rcm_old, &action.rcm_old);
            for (layer, ((sibling, bit), sibling_bytes)) in
                handles.path.iter().zip(&action.siblings).enumerate()
            {
                set_bytes(&mut inputs, sibling, sibling_bytes);
                inputs.set(*bit, u64::from((action.position >> layer) & 1));
            }
            set_bytes(&mut inputs, &handles.apk_new, &action.apk_new);
            inputs.set(handles.value_new, action.value_new);
            set_bytes(&mut inputs, &handles.rcm_new, &action.rcm_new);
        }
        inputs
    }
}

/// Sets `words` to `bytes` as little-endian 32-bit words, the last one zero-padded.
fn set_bytes(inputs: &mut StatementInputs, words: &[Value], bytes: &[u8]) {
    assert_eq!(
        words.len(),
        bytes.len().div_ceil(4),
        "one word per four bytes"
    );
    for (&word, value) in words.iter().zip(little_endian_words(bytes)) {
        inputs.set(word, u64::from(value));
    }
}
