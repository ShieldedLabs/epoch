//! A digest of the transaction statement's chip system, so that the circuit changes only on
//! purpose.

use epoch_transaction::circuit::TransactionCircuit;

/// The BLAKE3 digest of the two-Action statement's chip system, as JSON. Any change to a
/// chip, a region or a copy constraint changes it. When a change is intended, update the
/// digest in the same commit, so that review sees the circuit changed.
#[test]
fn the_circuit_is_the_reviewed_one() {
    let json = TransactionCircuit::new(2)
        .statement()
        .chip_system()
        .to_json();
    assert_eq!(
        blake3::hash(json.as_bytes()).to_hex().as_str(),
        "a8a7022341b94d46b8e314c71560e79e01b57c87b5929cf9a58968e9cb81dea7"
    );
}
