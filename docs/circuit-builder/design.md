# Circuit builder: what this PR is for

**Goal.** A way to write the hash-based transaction's circuit in Lean, export it for the prover in
`ShieldedLabs/epoch-joinsplit`, and prove what the exported system accepts. This PR is one thin
slice through every layer, to show that finishing the transaction circuit needs no change of
design.

## What it seeks to do

1. **A general builder.** Circuits are Lean programs over values; chips are called like
   functions, may take private inputs, and may call chips. Nothing is specific to one circuit.
2. **Output the reference prover takes, in its own encoding.** The compression chip is laid out
   as the reference's, word for word. Nothing found rules out what the reference does for
   speed; two things its builder does are not done yet (`Epoch/TRUST.md`, "Known costs").
3. **Soundness and completeness, checked by Lean's kernel.** One theorem for each example,
   about the system the circuit is exported as: every witness of a statement is held by a vector
   that satisfies it, and whatever satisfies it holds a witness, at fixed places. One more
   carries that to a checked key's bytes.
4. **A small audit surface.** What a person reads to know what is proved is `Statements.lean`
   and `Epoch/Spec`: about 720 lines for what the circuits accept and 333 for what a key's
   bytes mean. CI checks that the statements read nothing else. Proofs, gadgets and the
   compiler need no audit.
5. **Three proved examples:** a Merkle path (hashing, chip calls), a value balance for
   `0 < n < 2^63` actions (arithmetic, range), and hash chains (private chip inputs, routing).
6. **Four more with no theorem, checked against the reference in CI,** for what the
   transaction needs and those do not have (`Bench/Circuits.lean`). The reference's generator
   computes and checks the witnesses of three: chips that call chips, a message of several
   blocks of one chunk, and a routing network of `n log n` switches. The fourth, twenty of the
   chains' signatures, with private chip inputs, routing and copies narrower than a word, the
   reference proves and verifies, and its constraints are compared with Lean's.
7. **A verifying key that is checked.** The export is a verifying key and a prover's file; a
   proved checker confirms a key's bytes are the circuit the theorems are about. A packer, to
   be deleted, joins the two into the one file the reference loads today; that the loaded file
   has the key's constraints is tested, not proved (`Epoch/TRUST.md`, step 4).

## What it does not seek to do

- **The transaction circuit**, or theorems for the four circuits of item 6.
- **A like-for-like comparison of speed with the reference's own circuit**, which needs ours.
- **A new prover or verifier, or changes to the reference upstream.** CI patches a copy to take
  our circuits (`Epoch/TRUST.md`, step 4).
- **Proofs about the prover, the verifier or Rust code**, or of the exported witness program:
  those are tested against Lean in CI.
- **Performance checks in CI.** `tools/README.md` says how to repeat what was measured.
