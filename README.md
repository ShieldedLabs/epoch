# epoch

Cryptography for a "post-everything" Zcash.

Epoch is a Shielded Labs project.

## Specifications

Each specification is a [Typst](https://typst.app) document; build it with `typst compile main.typ`.

- [Hash-based shielded transaction statement](specs/statements/transaction/main.typ): the
  statement proved by a post-quantum shielded transaction, with BLAKE3 as its only primitive.
- [Hash-based spend authorization signature](specs/signature/main.typ): the stateless
  signature scheme that the transaction statement verifies inside its proof.

## Lean

The `Epoch` Lean library builds circuits and proves them against these specifications.
[`Epoch/TRUST.md`](Epoch/TRUST.md) says what the proofs establish and what they rely on;
[`Statements.lean`](Statements.lean) states the top-level theorems, and
[`Epoch/PRINCIPLES.md`](Epoch/PRINCIPLES.md) the rules that keep them worth trusting.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT license](LICENSE-MIT), at your option.
