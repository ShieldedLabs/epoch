# epoch

Cryptography for a "post-everything" Zcash.

Epoch is a Shielded Labs project.

## Specifications

Each specification is a [Typst](https://typst.app) document; build it with `typst compile main.typ`.

- [Hash-based shielded transaction statement](specs/statements/transaction/main.typ): the
  statement proved by a post-quantum shielded transaction, with BLAKE3 as its only primitive.
- [Hash-based spend authorization signature](specs/signature/main.typ): the stateless
  signature scheme that the transaction statement verifies inside its proof. The circuit below
  does not verify it yet.

## Lean

A circuit builder in Lean, and the transaction's circuit **without spend authority**, with
machine-checked proofs of what the exported circuit accepts. It checks no signature, so a proof
of it does not authorize a spend:

- [docs/circuit-builder/design.md](docs/circuit-builder/design.md): what it is for, and what it
  does not yet do.
- [Epoch/TRUST.md](Epoch/TRUST.md): what the proofs establish, what they rely on, and the
  conventions for extending them.
- [Statements.lean](Statements.lean): the top-level theorems, which with `Epoch/Spec` are what
  a reader must check to know what is proved.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT license](LICENSE-MIT), at your option.
