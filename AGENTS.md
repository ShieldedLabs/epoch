# Working on this repository

Read these before changing the Lean code:

- `Epoch/TRUST.md`: what the circuit proofs establish, what they rely on, and the conventions for
  extending them.
- `Epoch/PRINCIPLES.md`: the rules that keep the proofs worth trusting, and where each is checked.

## Rules

- **Statements are the reviewer's.** `Statements.lean`, `comparator.json`, and everything outside
  `Epoch/Proofs` that `Statements.lean` imports (`Epoch/Spec`, `Epoch/R1CS.lean`, the circuits,
  their gadgets and `Epoch/Arithmetization`) define what is proved (`PRINCIPLES.md`, S6). Do not change them to make a proof go through. If a goal cannot be met
  without changing one, stop and say so: that is a statement change, for a person to decide.
- **A specification states what a gadget means, not what its constraints are.** Its hypotheses are
  about how a call is built, never about witness values (`PRINCIPLES.md`, S2).
- **Never raise `maxHeartbeats` or `maxRecDepth`.** A proof that needs more is evaluating a circuit
  or unrolling repeated structure; restructure it (`PRINCIPLES.md`, K1).
- **No `sorry`, `native_decide`, `bv_decide`, axioms, `@[csimp]`, `@[implemented_by]`,
  `@[extern]`, `unsafe`, `partial` or `opaque`.** CI rejects them.

## Checks

CI (`.github/workflows/lean.yml`) runs, among others:

- `lake build --wfail`;
- `lake exe check-merkle-path` at depths 32, 5 and 1, `lake exe check-hash-gadget`, and
  `lake exe check-transaction` with 2 and 16 Actions;
- `lake comparator`, which needs `bwrap` (Linux). Without it, `lake comparator
  --inadvisably-no-sandbox` gives the same verdict, untrusted.

After a merge to main, the `trust` job also runs `lake comparator --paranoid` and leanchecker.
