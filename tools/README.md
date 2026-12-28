# Checking the export against the reference prover

These tools run `ShieldedLabs/epoch-joinsplit`, at a pinned revision, on what the builder
exports. CI runs the first three; the fourth is for repeating a measurement by hand. They can
be deleted without touching the Lean code.

**The one circuit exported checks no signature.** That the reference proves and verifies it does
not show that a spend is authorized (`Epoch/TRUST.md`).

- `reference-witness [--padded] DIR/NAME [REPS]`: the reference's witness generator computes the
  Lean witness from the exported witness program, and its satisfaction check rejects mutations
  of it. The times it prints are medians of `REPS` runs, and nothing is asserted of them.
- `reference-constraints FILE.iwk FILE.list` (in `reference-witness`): the constraints the
  reference's loader holds are those Lean reads from the verifying key.
- `reference-prove DIR/NAME KEY PACKED OTHER [WORKERS [REPS [UNREAD]]]`: the reference proves
  and verifies the circuit, and rejects wrong public words, a changed proof and another circuit.
  Given the public words that no constraint reads, it also tries to prove false statements, a
  proof for each public word. CI does not: a proof takes about a minute on its x86 machines,
  where the reference has no fast code, and a fraction of a second on ARM. Run it by hand when
  the reference's revision, its patch, its loader or the packed format changes. For `N` Actions,
  `UNREAD` is `0,1,2,3,` and then `10 + 8 N`: the words of `sighash`, and the padding.
  `reference-prove/setup.sh` fetches the reference and patches a copy to take a circuit other
  than its own (`Epoch/TRUST.md`, step 4, says what the patch changes).
  `reference-prove digests DIR/NAME` prints the two digests of a circuit whose digests are not
  committed, for `measure.sh`; it checks nothing of the circuit's identity.
- `measure.sh WORKERS REPS KIND ARGS...`: exports the transaction's circuit and prints
  the reference's proving and verifying times for it. Its header has examples.

The digests of the transaction without spend authority, at 2, 4, 8 and 16 Actions, are in
`reference-prove/transaction-without-spend-authority.keys`: the number of Actions, `KEY` and
`PACKED`. A change to the circuit changes them, and `reference-prove digests` prints the new ones.

What was measured during development, on an Apple M6 with 10 cores, best of 9; the reference's
domain is fixed at 2^21 words, and all but a few per cent of each time is that domain's:

| Circuit | Command | 1 worker | 6 workers |
|---|---|---|---|
| transaction without spend authority, 16 Actions | `measure.sh N 9 transaction-without-spend-authority 16` | 271 ms | 79 ms |

It is not a like-for-like comparison with the reference's own circuit, which checks a signature.
