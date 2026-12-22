# Circuit builder: what this PR is for

**Goal.** A way to write the hash-based transaction's circuit in Lean, export it for the prover in
`ShieldedLabs/epoch-joinsplit`, and prove what the exported system accepts.
This PR is one thin slice through every layer, wide enough to show that finishing the transaction
circuit will not hit a wall.

## What it seeks to do

1. **A general builder.** Circuits are ordinary Lean programs over values; reusable chips are
   called like functions, with inputs that may be private to the chip, and a chip may call
   chips. Nothing in the builder is specific to one circuit. The proved examples' chips call
   none; chips that call chips are compiled, exported and run by the reference in CI
   (`export-bench nested`), without a theorem.
2. **Output the reference prover takes, in its own encoding.** Constraints are encoded as the
   reference encodes them, the compression chip is laid out as the reference's word for word,
   and nothing the reference needs for speed is ruled out. Not shown: a comparison with the
   reference's own transaction circuit, which waits for ours. Where a layout choice is open
   (the Merkle node), the code says so.
3. **Soundness and completeness, checked by Lean's kernel.** For each example there is one theorem:
   the system accepts a public input exactly when the specification's relation holds of it.
4. **A small audit surface.** What a person must read to know what is proved is `Statements.lean`
   and `Epoch/Spec`, about 650 lines for what the circuits accept and about 330 for what a key's
   bytes mean. CI checks that the statements read nothing else, and that the proofs prove those
   statements. Proofs, gadgets and the compiler need no audit.
5. **Three examples that between them use the kinds of mechanism the transaction needs:** a
   Merkle path (hashing, chip calls), a value balance for `0 < n < 2^63` actions (arithmetic,
   range), and hash chains with a routing network (private chip inputs, permutations).
   Deferred: hashing more than one block, and a routing network of `n log n` switches with its
   proof (the one here is quadratic, proved).
6. **A verifying key that is checked.** The export is two files: a verifying key, holding only
   what a verifier checks, and a prover's file. A proved checker confirms that a key's bytes are
   the circuit the theorems are about. A small packer, to be deleted, joins the two into the one
   file the reference loads today; the reference, patched to take a circuit other than its
   own, proves and verifies one export in CI.

## What it does not seek to do

- **The transaction circuit itself.** That is the next step, built from these parts.
- **A new prover or verifier, or changes to the reference upstream.** CI patches a copy to
  take our circuits (`tools/reference-prove/any-circuit.patch`; `Epoch/TRUST.md`, step 5). Its
  loader reading the two files directly is a later step.
- **Proofs about the prover or verifier**, or about Rust code. The verifier's loading and
  evaluation of the file are tested against Lean, not proved.
- **A proved witness program in the export.** Completeness is proved of the Lean witness generator;
  the exported program is compared with it in CI.
- **Performance guarantees in CI.** Benchmarks were used during development only.
