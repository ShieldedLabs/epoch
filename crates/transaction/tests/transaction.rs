//! A two-Action transaction built end to end, checked against the whole relation and a
//! native computation of the specification.

use epoch_arithmetization::chip_system::Violation;
use epoch_arithmetization::witness::StatementWitness;
use epoch_transaction::circuit::{TREE_DEPTH, TransactionCircuit};
use epoch_transaction::public::{PublicInputError, public_values};
use epoch_transaction::signature::{SigningKey, trace};
use epoch_transaction::witness::{ActionWitness, TransactionWitness};

/// `H_D(message)`: keyed BLAKE3 under `BLAKE3("pqzcash.v0." ‖ D)`.
fn hash(domain: &str, message: &[u8]) -> [u8; 32] {
    let key = blake3::hash(format!("pqzcash.v0.{domain}").as_bytes());
    *blake3::keyed_hash(key.as_bytes(), message).as_bytes()
}

fn note_commitment(apk: &[u8; 32], value: u64, rho: &[u8; 32], rcm: &[u8; 32]) -> [u8; 32] {
    hash("cm", &[&apk[..], &value.to_le_bytes(), rho, rcm].concat())
}

fn merkle_root(leaf: [u8; 32], position: u32, siblings: &[[u8; 32]; TREE_DEPTH]) -> [u8; 32] {
    siblings
        .iter()
        .enumerate()
        .fold(leaf, |node, (layer, sibling)| {
            let message = if (position >> layer) & 1 == 0 {
                [node, *sibling].concat()
            } else {
                [*sibling, node].concat()
            };
            hash(&format!("node.{layer}"), &message)
        })
}

/// The key of every test transaction: about 2.2 million compressions, a fraction of a second
/// in an optimized build.
fn signing_key() -> SigningKey {
    SigningKey::generate(&bytes("sk"))
}

/// Distinct pseudorandom bytes for each label.
fn bytes<const N: usize>(label: &str) -> [u8; N] {
    let mut out = [0; N];
    blake3::Hasher::new()
        .update(label.as_bytes())
        .finalize_xof()
        .fill(&mut out);
    out
}

/// A transaction of a real spend of `value_old` at an uneven position and a dummy spend,
/// with new notes of `values_new` and the given flags.
///
/// The value balance is `value_old − Σ values_new` modulo 2^64, as two's complement: the
/// true balance whenever it fits in 64 bits, and otherwise what a prover would claim to make
/// a wrapped sum look balanced.
fn transaction(
    value_old: u64,
    values_new: [u64; 2],
    enable_spends: bool,
    enable_outputs: bool,
) -> TransactionWitness {
    let key = signing_key();
    let ak = key.verifying_key();
    let nk = bytes::<32>("nk");
    let sighash = bytes::<32>("sighash");
    let signature = key.sign(&sighash, &[0; 32]);
    let ivk = hash("ivk", &[ak, nk].concat());
    let real = ActionWitness {
        diversifier: bytes("d"),
        value_old,
        rho_old: bytes("rho"),
        rcm_old: bytes("rcm old"),
        position: 0x0bad_cafe,
        siblings: core::array::from_fn(|layer| bytes(&format!("sibling {layer}"))),
        apk_new: bytes("apk new 0"),
        value_new: values_new[0],
        rcm_new: bytes("rcm new 0"),
    };
    let dummy = ActionWitness {
        diversifier: bytes("dummy d"),
        value_old: 0,
        rho_old: bytes("dummy rho"),
        rcm_old: bytes("dummy rcm"),
        position: 0,
        siblings: [[0; 32]; TREE_DEPTH],
        apk_new: bytes("apk new 1"),
        value_new: values_new[1],
        rcm_new: bytes("rcm new 1"),
    };
    let apk_old = hash("apk", &[&ivk[..], &real.diversifier].concat());
    let commitment = note_commitment(&apk_old, real.value_old, &real.rho_old, &real.rcm_old);
    let balance = i128::from(value_old) - i128::from(values_new[0]) - i128::from(values_new[1]);
    let [low @ .., _, _, _, _, _, _, _, _] = balance.to_le_bytes();
    let value_balance = i64::from_le_bytes(low);
    TransactionWitness {
        sighash,
        signature,
        anchor: merkle_root(commitment, real.position, &real.siblings),
        ak,
        nk,
        value_balance,
        enable_spends,
        enable_outputs,
        actions: vec![real, dummy],
    }
}

/// The public input encoding of `witness`, computed natively.
fn encoding(witness: &TransactionWitness) -> Vec<u8> {
    let ivk = hash("ivk", &[witness.ak, witness.nk].concat());
    let flags = u32::from(witness.enable_spends) + 2 * u32::from(witness.enable_outputs);
    let mut encoding = witness.sighash.to_vec();
    encoding.extend(witness.anchor);
    encoding.extend(witness.value_balance.to_le_bytes());
    encoding.extend(flags.to_le_bytes());
    for action in &witness.actions {
        let apk_old = hash("apk", &[&ivk[..], &action.diversifier].concat());
        let spent = note_commitment(&apk_old, action.value_old, &action.rho_old, &action.rcm_old);
        let nullifier = *blake3::keyed_hash(&witness.nk, &spent).as_bytes();
        encoding.extend(nullifier);
        encoding.extend(note_commitment(
            &action.apk_new,
            action.value_new,
            &nullifier,
            &action.rcm_new,
        ));
    }
    encoding
}

/// Checks `witness` against the chip system of `circuit`, and that its public values are
/// those of the specification's encoding.
fn prove(circuit: &TransactionCircuit, witness: &TransactionWitness) -> Result<(), Violation> {
    let (statement_witness, public) =
        StatementWitness::generate(circuit.statement(), &witness.assign(circuit))
            .expect("the inputs are complete");
    let system = circuit.statement().chip_system();
    assert!(system.is_well_formed());
    system.check(&public, &statement_witness)?;
    assert_eq!(public_values(circuit, &encoding(witness)), Ok(public));
    Ok(())
}

/// Every value differs, has bits above 32 and the value balance is negative, so a sign,
/// order or polarity error in the values, or a commitment that drops a value's high word,
/// changes the result. A flags field above 3 is not an encoding.
#[test]
fn a_transaction_satisfies_the_relation_and_matches_the_specification() {
    let circuit = TransactionCircuit::new(2);
    let witness = transaction(
        (3 << 40) + 300,
        [(2 << 40) + 700, (1 << 40) + 100],
        true,
        true,
    );
    assert_eq!(witness.value_balance, -500);
    prove(&circuit, &witness).expect("the witness satisfies the relation");

    let mut bad_flags = encoding(&witness);
    bad_flags[73] = 1;
    assert_eq!(
        public_values(&circuit, &bad_flags),
        Err(PublicInputError::InvalidFlags)
    );
}

/// With outputs disabled and both new notes of value 0, the transaction holds with a positive
/// value balance, and fails with the two flags swapped, so their order is bound. The failure
/// is an R1CS row: the spend of 300 with spends disabled.
#[test]
fn the_flags_bind_spends_and_outputs_in_order() {
    let circuit = TransactionCircuit::new(2);
    prove(&circuit, &transaction(300, [0, 0], true, false))
        .expect("spends alone satisfy the relation");
    assert!(matches!(
        prove(&circuit, &transaction(300, [0, 0], false, true)),
        Err(Violation::Gate { .. })
    ));
}

/// The balance holds over the integers, not modulo 2^64. Spending 2^63 into notes of value
/// 0 and claiming a value balance of −2^63 has the low 64 bits of the true sum, so only the
/// high limb of the balance rejects it; accepting it would let value leave the pool while
/// the proof claims it entered.
#[test]
fn a_balance_that_wraps_is_rejected() {
    let circuit = TransactionCircuit::new(2);
    let witness = transaction(1 << 63, [0, 0], true, true);
    assert_eq!(witness.value_balance, i64::MIN);
    assert!(matches!(
        prove(&circuit, &witness),
        Err(Violation::IoCheck(_))
    ));
}

/// The signature binds the sighash: a valid signature on another message is rejected.
#[test]
fn a_signature_on_another_sighash_is_rejected() {
    let circuit = TransactionCircuit::new(2);
    let mut witness = transaction(300, [100, 200], true, true);
    prove(&circuit, &witness).expect("the transaction satisfies the relation");
    witness.signature = signing_key().sign(&bytes("another sighash"), &[0; 32]);
    assert!(prove(&circuit, &witness).is_err());
}

/// Flipping one bit in any part of the signature is rejected: the randomizer, a FORS secret
/// and path node, each layer's counter, a chain value that takes steps and one that takes
/// none, and each layer's path.
#[test]
fn a_tampered_signature_is_rejected() {
    let circuit = TransactionCircuit::new(2);
    let mut witness = transaction(300, [100, 200], true, true);
    let valid = witness.signature.clone();
    let digits = trace(&witness.ak, &witness.sighash, &valid).digits;
    let stepping = digits[0]
        .iter()
        .position(|&a| a < 3)
        .expect("a chain takes steps");
    let resting = digits[1]
        .iter()
        .position(|&a| a == 3)
        .expect("a chain takes none");
    for part in 0..10 {
        let mut s = valid.clone();
        match part {
            0 => s.randomizer[0] ^= 1,
            1 => s.fors[4].0[3] ^= 1,
            2 => s.fors[10].1[11][15] ^= 0x80,
            3 => s.layers[0].counter ^= 1,
            4 => s.layers[1].counter ^= 1,
            5 => s.layers[0].chains[stepping][0] ^= 1,
            6 => s.layers[1].chains[resting][7] ^= 1,
            7 => s.layers[0].path[7][0] ^= 1,
            8 => s.layers[1].path[0][5] ^= 1,
            _ => s.layers[1].path[12][15] ^= 0x80,
        }
        witness.signature = s;
        assert!(
            prove(&circuit, &witness).is_err(),
            "tampering {part} was accepted"
        );
    }
}

/// The keys of `sk = 0^32` are the ones the specification publishes for dummy notes, which
/// checks the domain prefix and key generation against an outside source.
#[test]
fn the_zero_key_matches_the_specification() {
    let hex = |bytes: [u8; 32]| {
        bytes
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    };
    assert_eq!(
        hex(SigningKey::generate(&[0; 32]).verifying_key()),
        "3927cce7b902ab27abef75e86af8e6baf1d920c380c0258ddcf187a740915bf0"
    );
    assert_eq!(
        hex(hash("nk", &[0; 32])),
        "1981d45df8dcb112b50b6cdaecf13c833224611d5de1e7df14243d9182d911fa"
    );
}

/// Every allowed number of Actions lowers to a chip system that meets the conditions of the
/// Lean specification's `ChipSystem`. The other tests build only two Actions.
#[test]
fn every_allowed_statement_is_a_well_formed_chip_system() {
    for actions in [2, 4, 8, 16] {
        let circuit = TransactionCircuit::new(actions);
        assert!(
            circuit.statement().chip_system().is_well_formed(),
            "N = {actions}"
        );
    }
}
