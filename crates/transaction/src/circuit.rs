//! The transaction statement, and the handles to its inputs.
//!
//! Byte strings of the specification are little-endian 32-bit words, four bytes to a word,
//! as [`Blake3::keyed_hash`] takes them. A 64-bit value is one 64-bit word, and its bytes
//! `LE_8(v)` in a hash message are its two 32-bit halves.

use epoch_arithmetization::statement::{Statement, StatementBuilder, Value};
use epoch_arithmetization_gadgets::blake3::Blake3;

use crate::domain::domain_key;
use crate::spend_authority::{SignatureInputs, SpendAuthority};
use crate::value_checks::{ActionValues, Balance, ValueChecks};

/// The depth of the note commitment tree.
pub const TREE_DEPTH: usize = 32;

/// The numbers of Actions a statement may have.
const ACTION_COUNTS: [usize; 4] = [2, 4, 8, 16];

/// The private inputs of one Action.
#[derive(Debug)]
pub(crate) struct ActionInputs {
    /// The spent note's diversifier `d`, 11 bytes: two words and three bytes of a third.
    pub(crate) diversifier: [Value; 3],
    /// The spent note's value `v_old`.
    pub(crate) value_old: Value,
    /// The spent note's `ρ`.
    pub(crate) rho_old: [Value; 8],
    /// The spent note's commitment trapdoor `rcm_old`.
    pub(crate) rcm_old: [Value; 8],
    /// The spent note's Merkle path, from the leaf up: each layer's sibling, and bit `l` of
    /// the note's position.
    pub(crate) path: [([Value; 8], Value); TREE_DEPTH],
    /// The new note's paying key `apk_new`.
    pub(crate) apk_new: [Value; 8],
    /// The new note's value `v_new`.
    pub(crate) value_new: Value,
    /// The new note's commitment trapdoor `rcm_new`.
    pub(crate) rcm_new: [Value; 8],
}

/// The transaction statement for a number of Actions, with the handles to its inputs.
#[derive(Debug)]
pub struct TransactionCircuit {
    statement: Statement,
    /// The public sighash, the message the signature signs.
    pub(crate) sighash: [Value; 8],
    /// The spend validating key `ak`, private.
    pub(crate) ak: [Value; 8],
    /// The nullifier deriving key `nk`, private.
    pub(crate) nk: [Value; 8],
    /// The public anchor.
    pub(crate) anchor: [Value; 8],
    /// The public value balance `vbal`, two's complement.
    pub(crate) value_balance: Value,
    /// The public flag `enS`: spends of non-zero value are enabled.
    pub(crate) enable_spends: Value,
    /// The public flag `enO`: outputs of non-zero value are enabled.
    pub(crate) enable_outputs: Value,
    /// The private inputs of each Action, in order.
    pub(crate) actions: Vec<ActionInputs>,
    /// The private signature.
    pub(crate) signature: SignatureInputs,
}

impl TransactionCircuit {
    /// Builds the statement for `action_count` Actions.
    ///
    /// # Panics
    ///
    /// Panics if `action_count` is not 2, 4, 8 or 16.
    pub fn new(action_count: usize) -> Self {
        assert!(
            ACTION_COUNTS.contains(&action_count),
            "a transaction has 2, 4, 8 or 16 Actions"
        );
        let mut builder = StatementBuilder::new();
        let blake3 = Blake3::new(&mut builder);
        let value_checks = ValueChecks::new(&mut builder);
        let keys = DomainKeys::new(&mut builder);
        let spend_authority = SpendAuthority::new(&mut builder);

        // Public inputs, in the order of the specification's public input encoding.
        let sighash: [Value; 8] = builder.public_input(32);
        let anchor: [Value; 8] = builder.public_input(32);
        let [value_balance] = builder.public_input(64);
        let [enable_spends, enable_outputs] = builder.public_input(1);

        let ak: [Value; 8] = builder.private_input(32);
        let nk: [Value; 8] = builder.private_input(32);
        // ivk = H_ivk(ak ‖ nk)
        let ivk = blake3.keyed_hash(&mut builder, keys.ivk, &[ak, nk].concat(), 64);
        // Spend authority: Verify(ak, sighash, σ) = 1.
        let signature = spend_authority.verify(&mut builder, blake3, ak, sighash);

        let mut actions = Vec::with_capacity(action_count);
        let mut balance = Balance::zero(&mut builder);
        for _ in 0..action_count {
            let inputs = ActionInputs::new(&mut builder);
            let derived = DerivedValues::new(&mut builder, blake3, &keys, ivk, nk, &inputs);
            let values = ActionValues {
                value_old: inputs.value_old,
                value_new: inputs.value_new,
                root: derived.root,
                anchor,
                enable_spends,
                enable_outputs,
            };
            balance = value_checks.check_action(&mut builder, &values, balance);
            builder.public_output(&derived.nullifier);
            builder.public_output(&derived.commitment_new);
            actions.push(inputs);
        }
        balance.assert_equals(&mut builder, value_balance);

        Self {
            statement: builder.finish(),
            sighash,
            ak,
            nk,
            anchor,
            value_balance,
            enable_spends,
            enable_outputs,
            actions,
            signature,
        }
    }

    /// The statement.
    pub fn statement(&self) -> &Statement {
        &self.statement
    }

    /// The number of Actions.
    pub fn action_count(&self) -> usize {
        self.actions.len()
    }
}

impl ActionInputs {
    fn new(builder: &mut StatementBuilder) -> Self {
        let diversifier = builder.private_input(32);
        let [value_old] = builder.private_input(64);
        let rho_old = builder.private_input(32);
        let rcm_old = builder.private_input(32);
        let path = core::array::from_fn(|_| {
            let sibling = builder.private_input(32);
            let [bit] = builder.private_input(1);
            (sibling, bit)
        });
        let apk_new = builder.private_input(32);
        let [value_new] = builder.private_input(64);
        let rcm_new = builder.private_input(32);
        Self {
            diversifier,
            value_old,
            rho_old,
            rcm_old,
            path,
            apk_new,
            value_new,
            rcm_new,
        }
    }
}

/// The keys of the domains the statement hashes in.
struct DomainKeys {
    ivk: [Value; 8],
    apk: [Value; 8],
    cm: [Value; 8],
    /// `node.0` to `node.31`, one per layer of the tree.
    node: [[Value; 8]; TREE_DEPTH],
}

impl DomainKeys {
    fn new(builder: &mut StatementBuilder) -> Self {
        Self {
            ivk: domain_key(builder, "ivk"),
            apk: domain_key(builder, "apk"),
            cm: domain_key(builder, "cm"),
            node: core::array::from_fn(|layer| domain_key(builder, &format!("node.{layer}"))),
        }
    }
}

/// The values one Action derives by hashing.
struct DerivedValues {
    /// The root above the spent note's commitment.
    root: [Value; 8],
    nullifier: [Value; 8],
    commitment_new: [Value; 8],
}

impl DerivedValues {
    /// The hashes of one Action: the spent note's paying key and commitment, its root and
    /// nullifier, and the new note's commitment, whose `ρ` is the nullifier.
    fn new(
        builder: &mut StatementBuilder,
        blake3: Blake3,
        keys: &DomainKeys,
        ivk: [Value; 8],
        nk: [Value; 8],
        inputs: &ActionInputs,
    ) -> Self {
        // apk_old = H_apk(ivk ‖ d)
        let apk_old = blake3.keyed_hash(
            builder,
            keys.apk,
            &[&ivk[..], &inputs.diversifier].concat(),
            43,
        );
        // cm_old = H_cm(apk_old ‖ LE_8(v_old) ‖ ρ_old ‖ rcm_old)
        let commitment_old = note_commitment(
            builder,
            blake3,
            keys.cm,
            apk_old,
            inputs.value_old,
            inputs.rho_old,
            inputs.rcm_old,
        );
        // root = MerkleRoot(cm_old, pos, sib)
        let root = blake3.merkle_root(builder, &keys.node, commitment_old, &inputs.path);
        // nf = BLAKE3-keyed(nk, cm_old)
        let nullifier = blake3.keyed_hash(builder, nk, &commitment_old, 32);
        // cm_new = H_cm(apk_new ‖ LE_8(v_new) ‖ nf ‖ rcm_new)
        let commitment_new = note_commitment(
            builder,
            blake3,
            keys.cm,
            inputs.apk_new,
            inputs.value_new,
            nullifier,
            inputs.rcm_new,
        );
        Self {
            root,
            nullifier,
            commitment_new,
        }
    }
}

/// `cm = H_cm(apk ‖ LE_8(v) ‖ ρ ‖ rcm)`.
fn note_commitment(
    builder: &mut StatementBuilder,
    blake3: Blake3,
    key: [Value; 8],
    apk: [Value; 8],
    value: Value,
    rho: [Value; 8],
    rcm: [Value; 8],
) -> [Value; 8] {
    let value_low = builder.slice(value, 0, 32);
    let value_high = builder.slice(value, 32, 32);
    let message = [&apk[..], &[value_low, value_high], &rho, &rcm].concat();
    blake3.keyed_hash(builder, key, &message, 104)
}
