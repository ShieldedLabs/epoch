# epoch

Cryptography for a "post-everything" Zcash.

Epoch is a Shielded Labs project.

## Rust

The Rust workspace builds the transaction statement's circuit and lowers it into the 64-bit
chip R1CS that `Epoch/R1CS.lean` specifies.

- `crates/arithmetization`: the circuit builder, witness generation, and the lowering into
  the specification's `ChipSystem`, with its satisfaction check and JSON form.
- `crates/arithmetization-gadgets`: BLAKE3 and a Beneš network in the builder.
- `crates/primitives`: the statement's primitives computed natively: the domain-separated
  hash, notes and the note commitment tree, and the spend authorization signature.
- `crates/transaction`: the transaction statement.

Run the tests with `cargo test`. To write the transaction statement's chip system as JSON:

```
cargo run --release -p epoch-transaction --example export -- 2 chip-system.json
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT license](LICENSE-MIT), at your option.
