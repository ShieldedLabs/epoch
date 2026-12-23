# Working on this repository

Read these before changing the Lean code:

- `Epoch/TRUST.md`: what the circuit proofs establish, what they rely on, and the conventions for
  extending them.

## Rules

- **Statements are the reviewer's.** The top-level theorems' statements (`Statements.lean`,
  `comparator.json`, `Statements.pinned`) and what they are stated with (`Epoch/Spec`) define
  what is proved. Do not change them to make a proof go through. If a goal cannot be met without
  changing one, stop and say so: that is a statement change, for a person to decide. A circuit,
  a gadget or the compiler is not among them: a statement says what a system accepts, whatever
  defines it.
- **A specification states what a gadget means, not what its constraints are.** Its hypotheses are
  about how a call is built, never about witness values.
- **Never raise `maxHeartbeats` or `maxRecDepth`.** A proof that needs more is evaluating a circuit
  or unrolling repeated structure; restructure it.
- **No `sorry`, `native_decide`, `bv_decide`, axioms, `@[csimp]`, `@[implemented_by]`,
  `@[extern]`, `unsafe`, `partial` or `opaque`.** CI rejects them.

## Checks

CI (`.github/workflows/lean.yml`) runs, among others:

- `lake build --wfail`;
- `lake exe check-merkle-path` at depths 32, 5, 1 and 0, `lake exe check-value-balance` at 16
  and 1, `lake exe check-chains`, and `lake exe check-transaction-without-spend-authority` at
  2, 4, 8 and 16;
- `lake exe export-circuit`, whose transaction **without spend authority** the reference proves
  and verifies at each of those sizes, and `lake exe export-bench` for four circuits with no theorem,
  whose exports the reference prover's witness generator, prover and verifier check
  (`tools/reference-witness`, `tools/reference-prove`): three for the witness generator, and
  `signatures 20`, with private chip inputs, routing and copies narrower than a word, which the
  reference proves and verifies as it does the Merkle path;
- `lake exe check-vk`, which checks that the verifying key exported of each circuit with a theorem
  is its own, and refuses it with a field changed, for a sample of each kind of field;
- the axiom audit and leanchecker;
- `lake comparator`, which checks `Epoch.Theorems` against `Statements.lean`, and
  `lake env lean Surface.lean`, which checks what the statements read and that they are those
  `Statements.pinned` records.

## Running the statement checks

- `lake comparator` sandboxes the build with bubblewrap, so it runs on Linux. Elsewhere,
  `lake comparator --inadvisably-no-sandbox` gives the same verdict, without the sandbox's
  protection against code a proof runs while it builds.
- `lake build Statements && lake env lean Surface.lean` runs the surface check. When it fails
  with "the statements, as elaborated, are not those Statements.pinned records", the lines it
  prints before the first `audit:` line are the statements as elaborated: those lines replace
  `Statements.pinned`. That is a change to what is proved, for a person to decide.
