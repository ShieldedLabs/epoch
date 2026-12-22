# Working on this repository

Read these before changing the Lean code:

- `Epoch/TRUST.md`: what the circuit proofs establish, what they rely on, and the conventions for
  extending them.
- `Epoch/PRINCIPLES.md`: the rules that keep the proofs worth trusting, and where each is checked.

## Rules

- **Statements are the reviewer's.** The top-level theorems' statements (`Statements.lean`,
  `comparator.json`, `Statements.pinned`) and what they are stated with (`Epoch/Spec`) define
  what is proved (`PRINCIPLES.md`, S6). Do not change them to make a proof go through. If a goal cannot be met without changing one, stop and say so: that is a
  statement change, for a person to decide. A circuit, a gadget or the compiler is not among
  them: a statement says what a system accepts, whatever defines it.
- **A specification states what a gadget means, not what its constraints are.** Its hypotheses are
  about how a call is built, never about witness values (`PRINCIPLES.md`, S2).
- **Never raise `maxHeartbeats` or `maxRecDepth`.** A proof that needs more is evaluating a circuit
  or unrolling repeated structure; restructure it (`PRINCIPLES.md`, K1).
- **No `sorry`, `native_decide`, `bv_decide`, axioms, `@[csimp]`, `@[implemented_by]`,
  `@[extern]`, `unsafe`, `partial` or `opaque`.** CI rejects them.

## Checks

CI (`.github/workflows/lean.yml`) runs, among others:

- `lake build --wfail`;
- `lake exe check-merkle-path` at depths 32, 5 and 1, `lake exe check-value-balance` at 16
  and 1, and `lake exe check-chains`;
- `lake exe export-circuit`, and `lake exe export-bench nested` for chips that call chips,
  whose exports the reference prover's witness generator, prover and verifier check
  (`tools/reference-witness`, `tools/reference-prove`);
- `lake exe check-vk`, which checks that the verifying key exported of each circuit with a theorem
  is its own, and refuses it with any field changed;
- the axiom audit and leanchecker;
- `lake comparator`, which checks `Epoch.Theorems` against `Statements.lean`, and
  `lake env lean Surface.lean`, which checks what the statements read and that they are those
  `Statements.pinned` records.
