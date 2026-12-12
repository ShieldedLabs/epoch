//! Writes the transaction statement's chip system as JSON, in the field names of the Lean
//! specification's `ChipSystem`.
//!
//! Run with `cargo run --release -p epoch-transaction --example export -- <N> <path>`, for
//! `N` in {2, 4, 8, 16}.

use epoch_transaction::circuit::TransactionCircuit;

fn main() -> std::io::Result<()> {
    let mut arguments = std::env::args().skip(1);
    let usage = "usage: export <N> <path>";
    let actions: usize = arguments.next().and_then(|n| n.parse().ok()).expect(usage);
    let path = arguments.next().expect(usage);
    let circuit = TransactionCircuit::new(actions);
    let system = circuit.statement().chip_system();
    std::fs::write(path, system.to_json())
}
