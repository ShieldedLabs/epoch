# Checking the export against the reference prover

These tools run `ShieldedLabs/epoch-joinsplit`, at a pinned revision, on what the builder
exports. CI runs the first three; the fourth is for repeating a measurement by hand. They can
be deleted without touching the Lean code.

- `reference-witness DIR/NAME`: the reference's witness generator computes the Lean witness
  from the exported witness program, and its satisfaction check rejects mutations of it.
- `reference-constraints FILE.iwk FILE.list` (in `reference-witness`): the constraints the
  reference's loader holds are those Lean reads from the verifying key.
- `reference-prove DIR/NAME KEY PACKED OTHER`: the reference proves and verifies the circuit,
  and rejects wrong public words, a changed proof and another circuit. `reference-prove/setup.sh`
  fetches the reference and patches a copy to take a circuit other than its own
  (`Epoch/TRUST.md`, step 5, says what the patch changes).
- `measure.sh WORKERS REPS KIND ARGS...`: exports a circuit of `Bench/Circuits.lean` and prints
  the reference's proving and verifying times for it. Its header has examples.

What was measured during development, on an Apple M6 with 10 cores, best of 9; the reference's
domain is fixed at 2^21 words, and all but a few per cent of each time is that domain's:

| Circuit | Command | 1 worker | 6 workers |
|---|---|---|---|
| 12 chains signatures | `measure.sh N 9 signatures 12` | 306 ms | 85 ms |
| 421 compressions, 16 paths of depth 32, 16 actions | `measure.sh N 9 mix node 421 16 32 16` | 324 ms | 94 to 98 ms |
| the same, swap in its own chip | `... mix swapchip ...` | 331 ms | 95 to 96 ms |
| the same, one chip for swap and every compression | `... mix onechip ...` | 331 ms | 96 to 99 ms |

The differences between the three layouts are within the noise, and what differs between them
is a small part of each time. None of these is a like-for-like comparison with the reference's
own circuit.
