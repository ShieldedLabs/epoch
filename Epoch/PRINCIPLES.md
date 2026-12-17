# Principles for the circuit proofs

`TRUST.md` says what the proofs establish and how to extend them. This note says what keeps them
worth trusting as they grow: rules for statements, completeness, the trusted base, kernel cost and
the code's size. Most come from defects other circuit-verification projects found in their own
work; each names where the rule is checked, so that a reviewer's attention goes to statements, the
one thing no check can judge.

Each rule is checked in one of two places:

- **CI**: a step in `.github/workflows/lean.yml`, named in the rule. Checks affordable on every PR
  run in its `check` job; slower re-checks run in its `trust` job, after a merge to main.
- **Review**: a reviewer checks it on each PR. A rule checked in review should move to CI as soon
  as a mechanical check for it exists.

## Statements

The defect other projects found most often was a theorem that was proved but meant less than
intended: vacuous, assuming too much, or stated about the wrong object.

**S1. Every statement is shown not to be vacuous.** For each top-level theorem there is a concrete
input meeting every hypothesis. *CI:* the satisfiability checks (`check-merkle-path`,
`check-transaction`, `check-hash-gadget`) lower each circuit and check that the witness
completeness is proved of satisfies it (`assembledWords_eq`, in `Statements.lean`). *Review:* a new
gadget specification comes with an input that meets its hypotheses, from its completeness theorem
or a test, and its conclusion is not one every output meets. Vacuous and contradictory hypotheses were real defects in
[zcash/ironwood](https://github.com/zcash/ironwood/issues/60), in [Clean's completeness
statement](https://github.com/Verified-zkEVM/clean/issues/426), and in [SP1's verified
instructions](https://zkevm.ethereum.foundation/blog/sp1-fv).

**S2. A specification's hypotheses are about how a call is built, never about witness values.**
The prover chooses the witness, so no hypothesis on a value it chooses reaches the circuit's
soundness theorem; one found while proving soundness is a missing constraint (`TRUST.md`,
conventions). *Review.* The converse hides completeness bugs: a shipped SP1 bug sat behind a
hypothesis of its theorem that excluded exactly the inputs that triggered it
([EF](https://zkevm.ethereum.foundation/blog/sp1-fv)).

**S3. Top-level hypotheses mention only public inputs and parameters.** *Review:* every change to
`Statements.lean`, which comparator keeps the proved theorems equal to (S6).

**S4. Where an operation is undefined, the specification says so.** An incomplete addition of
equal points, or a hash input outside its domain, is either impossible to witness or covered by the
specification: soundness holds for every witness. *Review.* Boundary inputs are where bugs
cluster: `hash_spec` once excluded the empty message, which hid that the gadget hashed it wrongly.

**S5. A statement never assumes that a hash has no collision.** For a finite hash one always
exists, so such an assumption is false and everything under it vacuous. Where security rests on a
hash, a failure produces a collision, computed from the witness. *Review.*

**S6. The statements a reviewer reads are in one place, checked mechanically.** `Statements.lean`
states each top-level theorem; `lake comparator` (`comparator.json`) checks that `Epoch.Theorems`
proves each with exactly that statement, using only the standard axioms, and that Lean's kernel and
the independent checkers bundled with Lean accept it. So no change to a proof can weaken a
top-level theorem. A change to a definition a statement reads can, and comparator cannot see it:
everything outside `Epoch/Proofs` that `Statements.lean` imports: `Epoch/Spec`; `Epoch/R1CS.lean`,
which says what soundness, completeness and satisfaction mean; and each circuit's definition,
relation and encodings, with the gadgets, assembly and lowering they are built from
(`Epoch/Examples`, `Epoch/Circuits`, `Epoch/Gadgets`, `Epoch/Arithmetization`). Changes there, and to `Statements.lean`, are reviewed as changes to what is
proved; CI lists them on each PR. In particular, each theorem assumes its circuit lowers
(`(circuit n).lower = some C`), and a change that stops it lowering makes the theorem vacuous at
that size: only the check programs, at the sizes they run, show that it lowers. *CI:* comparator,
and the list of statement files a PR changes, on every PR; after a merge, comparator again with the
independent checkers (`trust`). *Review:* those definitions.

## Completeness

**C1. Every circuit has a completeness theorem.** An honest prover always has a satisfying witness.
A gap here is a wallet that cannot spend. The one SP1 bug that shipped past its Lean proofs was a
completeness bug, and most circuit-verification projects prove soundness only. *Review.* Not yet
met by the transaction circuit, whose completeness is not proved (`TRUST.md`).

**C2. Completeness proves that a witness exists, by computing it.** It does not say "any
assignment the witness generators produce satisfies the constraints", which holds vacuously if they
produce none: that was the shape of Clean's completeness until it was fixed. Here witness
generation is a function (`assembledWitness`), and completeness is proved of it, in layers, once
(`TRUST.md`, completeness). *Review.*

## The trusted base

**T1. Only Lean's kernel is trusted for proofs.** No `native_decide`, `bv_decide`, `sorry` or
declared axiom. *CI:* the axiom audit, comparator and the check
for forbidden constructs; after a merge, leanchecker and comparator's independent kernels.

**T2. Nothing changes what compiled code computes.** `@[csimp]`, `@[implemented_by]`, `@[extern]`,
`unsafe`, `partial` and `opaque` declarations are not used. The axiom audit cannot see them, and the
satisfiability checks run compiled code (`TRUST.md`, what is trusted). *CI:* the check for forbidden
constructs. One of CompElliptic's authors on its `@[csimp]`: "I would not have allowed it … if I
had understood the downsides better" ([zcash/pqzcash#59](https://github.com/zcash/pqzcash/pull/59)).

**T3. The prover will run exactly the system Lean lowers.** `TRUST.md`, step 4: the exported chip
system is identified by a hash that the prover and verifier check. Projects that verify a
hand-written copy of a circuit leave the copy's wiring unchecked. *Not built yet.*

## Kernel cost

**K1. No proof grows with the size of a circuit.** Nothing evaluates a program or a circuit, and
repeated structure (a hash's rounds, a scalar multiplication's steps, a Merkle path's levels) is
proved once per step, never unrolled into one term. *CI:* the module time budget, and raising
`maxHeartbeats` or `maxRecDepth` is forbidden. Unrolled hash terms reached billions of nodes in
other projects.

**K2. Concrete computation in the kernel runs on `Nat` and `BitVec`, through `decide +kernel`.**
Never on structures such as `ZMod`, which zcash/ironwood measured at over 200 times slower.
*Review.*

**K3. Large checked data is a raw `forallb … = true` over literal data, a shard per module.**
Lookup tables, curve constants and test vectors. Data that is costly to compute (curve points,
square roots) is computed outside Lean and checked cheaply in it, one squaring per square root,
one curve equation per point. A table with a formula for its rows is proved by the formula, once,
for every row. *Review.*

**K4. When a completeness proof hits a kernel limit, add a composite boundary.** Large completeness
proofs fail with `(kernel) deep recursion` even when they elaborate, because the honest prover's
values are concrete; making each child its own declaration is the fix ([Clean's notes on
performance](https://github.com/Verified-zkEVM/clean/blob/main/doc/performance-problems.md)).
*Review.*

## Size

**M1. Every declaration has a use.** Each is reached from a top-level theorem, a test or a check
program. zcash/ironwood grew to over 200,000 lines, and set out to cut it to what its statements
need ([#235](https://github.com/zcash/ironwood/issues/235)). *Review.*

**M2. Parts are named, not projected.** No anonymous projection chained three or more deep
(`h.2.2.1`): name the parts with `obtain ⟨…⟩` or a pattern. *CI:* the check for chained
projections.

**M3. Every definition, structure field and constructor has a doc comment that says what it
means.** New theorems state what they mean in their doc comment too; many existing ones do not
yet. *CI:* `linter.missingDocs` (definitions, fields, constructors). *Review:* theorems.

**M4. A parent's proof uses its children's specifications, never their bodies.** `composite_spec`
and `@[irreducible]` handles. Making a composite opaque "immensely reduced proof churn" in
zcash/ironwood. *Review.*

**M5. A generic theorem proved once beats a check repeated per circuit.** `assemble_sound` and
`lower_sound` are the model; zcash/ironwood removed over 11,000 lines moving to this
([#230](https://github.com/zcash/ironwood/pull/230)). *Review.*

**M6. No dependency on a framework developed elsewhere.** zcash/ironwood's circuit layer lives in
two copies, in ironwood and in Clean, whose meanings drifted apart. *Review.*

## Fidelity to the protocol

**F1. Every specification is tested against an independent source.** Published test vectors or an
independent implementation, never only the circuit's own output (`Tests/Blake3Vectors.lean`,
`Tests/TreeVector.lean`, `Tests/TransactionVectors.lean`). *Review.*

**F2. Every seam between representations has a stated and proved binding.** Where bytes become
words, or words become field elements, the statement says how: in what bit order, below what
bound, and that every part is bound. *Review.*

**F3. Emulated field arithmetic bounds each equation's integer value below its modulus.** Each
residue, quotient and carry bound is part of the leaf's specification, and a canonical output is a
conjunct of its own. A missing range check on a remainder and two encodings of one value (0 and p)
are the known bugs. *Review.*
