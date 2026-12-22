# Principles for the circuit proofs

`TRUST.md` says what the proofs establish and how to extend them. This note says what keeps them
worth trusting as they grow: rules for statements, completeness, the trusted base, kernel cost and
the code's size. Most come from defects other circuit-verification projects found in their own
work; each names where the rule is checked, so that a reviewer's attention goes to statements, the
one thing no check can judge.

Each rule is checked in one of two places:

- **CI**: a step in `.github/workflows/lean.yml`, named in the rule. Checks affordable on every PR
  run in its `check` job; slower re-checks (comparator's independent kernels) run in its `trust`
  job, after a merge to main.
- **Review**: a reviewer checks it on each PR. A rule checked in review should move to CI as soon
  as a mechanical check for it exists.

## Statements

The defect other projects found most often was a theorem that was proved but meant less than
intended: vacuous, assuming too much, or stated about the wrong object.

**S1. Every statement is shown not to be vacuous.** For each top-level theorem there is a concrete
input meeting every hypothesis. *CI:* the satisfiability checks (`check-merkle-path`,
`check-value-balance`, `check-chains`) compile each circuit and check that the witness
the proved generator fills satisfies it. *Review:* a new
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

**S6. The statements a reviewer reads are in one place, and little else need be read.**
`Statements.lean` states each top-level theorem; `lake comparator` (`comparator.json`) checks that
`Epoch.Theorems` proves each with exactly that statement, using only the standard axioms, and that
Lean's kernel and the independent checkers bundled with Lean accept it. So no change to a proof
can weaken a top-level theorem.

A statement names a system and says which public inputs it accepts: exactly the encodings of the
statements that have a witness in the relation (`System.Decides`), or exactly what another system
accepts (`System.Prefixes`). Soundness, completeness and that the system is satisfied on no other
public input are the two directions of one equivalence. Because the statement fixes what the
system accepts, the system's own definition is not part of what is proved: a different compiler,
gadget or circuit would give a different system of which the same theorem either holds, with the
same meaning, or fails to be proved. What is to be audited is what the equivalence is stated
with: `Statements.lean` and `Epoch/Spec`, which holds what a system is and what it is to satisfy
and to accept (`Epoch/Spec/R1CS.lean`), and each circuit's relation and public encoding with
the specifications they are stated with. A change to one of these is reviewed as a change to what is
proved; CI lists them on each PR.

A statement may also assume that a program accepted something, as `VK.check_prefixes` assumes of
`VK.check`: a hypothesis `c … = true`. The program is not audited either, because the theorem
says what follows when it is true, whatever it computes. It is allowed nowhere else in a
statement, and that it is ever true is for CI to show, by running it.

Three things keep what is not audited from changing what is. An audited file imports only
audited files. `Statements.lean` imports the modules that define the systems it names, and
nothing under `Epoch/Proofs`; `Statements.pinned` records its statements as elaborated, the
kernel's terms printed without notation, so that syntax defined in a module it imports cannot
change how it is read without changing the record. And the check that reads them
(`Surface.lean`) imports only Lean and loads the statements as data.

No theorem assumes its circuit compiles: a named system is what the executable compiler
returns, and the empty system if it returns none, of which the theorems would be false.
*CI:* comparator; `Surface.lean`, which fails if a theorem is stated and not listed for
comparator, if a statement reads a definition that is neither audited nor a named circuit or
system nor a program assumed to accept, if an audited file imports one that is not, if a proof module is imported, or if the
statements as elaborated are not those recorded; the list of statement files a PR changes;
after a merge, comparator again with the independent checkers (`trust`). *Review:* the audited
files, which `Surface.lean` lists and counts: about 650 lines for what the circuits accept, and
about 330 for what a verifying key's bytes mean.

## Completeness

**C1. Every circuit has a completeness theorem.** An honest prover always has a satisfying witness.
A gap here is a wallet that cannot spend. The one SP1 bug that shipped past its Lean proofs was a
completeness bug, and most circuit-verification projects prove soundness only. *Review.*

**C2. Completeness is about the witness the generator computes.** It does not say "any
assignment the witness generators produce satisfies the constraints", which holds vacuously if they
produce none: that was the shape of Clean's completeness until it was fixed. Here witness
generation is a function (`Entry.fillAll`, `Circuit.generate`), `Honest` is a judgment about
what it fills, and a circuit's completeness says its output satisfies the system (`TRUST.md`,
completeness). *Review.*

## The trusted base

**T1. Only Lean's kernel is trusted for proofs.** No `native_decide`, `bv_decide`, `sorry` or
declared axiom. *CI:* the axiom audit, leanchecker, comparator and the check
for forbidden constructs; after a merge, comparator's independent kernels.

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
proved once per step, never unrolled into one term. *CI:* raising
`maxHeartbeats` or `maxRecDepth` is forbidden. *Review:* a module that takes long to build. Unrolled hash terms reached billions of nodes in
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

**M4. A parent's proof uses its children's specifications, never their bodies.** The call rules
(`call_spec`, `callWhere_spec`) and `@[irreducible]` handles. Making a composite opaque "immensely reduced proof churn" in
zcash/ironwood. *Review.*

**M5. A generic theorem proved once beats a check repeated per circuit.** `Circuit.sound` and
`Circuit.complete` are the model; zcash/ironwood removed over 11,000 lines moving to this
([#230](https://github.com/zcash/ironwood/pull/230)). *Review.*

**M6. No dependency on a framework developed elsewhere.** zcash/ironwood's circuit layer lives in
two copies, in ironwood and in Clean, whose meanings drifted apart. *Review.*

## Fidelity to the protocol

**F1. Every specification is tested against an independent source.** Published test vectors or an
independent implementation, never only the circuit's own output (`Tests/Blake3Vectors.lean`,
`Tests/TreeVector.lean`). *Review.*

**F2. Every seam between representations has a stated and proved binding.** Where bytes become
words, or words become field elements, the statement says how: in what bit order, below what
bound, and that every part is bound. *Review.*

**F3. Emulated field arithmetic bounds each equation's integer value below its modulus.** Each
residue, quotient and carry bound is part of the leaf's specification, and a canonical output is a
conjunct of its own. A missing range check on a remainder and two encodings of one value (0 and p)
are the known bugs. *Review.*
