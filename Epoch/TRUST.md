# What the circuit proofs establish, and what they rely on

The goal: if a verifier accepts a proof for a statement, the statement's specification holds. This
note sets out the chain from an accepted proof to the specification: which links are proved in
Lean, which are checked by compiled code, and which do not exist yet.

## The ledger for the Recovery JoinSplit

Every claim that "a satisfying witness implies a valid statement" rests on, one row each, with
what backs it today. A row states a fact that can be checked; none states a preference. The
sections after the ledger explain the chain and its conventions, and were written for the
Merkle path and the transaction circuit.

Status, strongest first:

- **Kernel**: a theorem Lean's kernel checks, on the three standard axioms.
- **Compiled**: computed by a compiled Lean program (or Rust, where said), which the kernel does
  not check.
- **Vectors**: agrees with published test vectors or an independent implementation, on the
  inputs listed, by compiled evaluation.
- **Read**: written from a named source and compared with it by reading. No machine check.
- **Assumed**: nothing checks it.
- **Missing**: the thing the claim is about does not exist yet.

"This branch" is `lde/recovery-joinsplit`.

### The specification: what `valid` means

| ID | Claim | Status | Evidence | A counterexample would be | What would raise it |
|---|---|---|---|---|---|
| S0 | The relation proved is the IronwoodJoinSplit statement of zcash/pqzcash, `ragu-pcs/statement-ironwood-joinsplit.md`, section "The statement", at revision `a4ed7e09`. That page is a working draft, and this reference is informal. | Read | Compared condition by condition on 2026-12-18: the keys, each input, each output and the balance agree. The page says only that a path leads from a note's leaf to the root; see S8 for the hashes. | A transfer `opens` accepts and the page's conditions reject, or the reverse. | Whole-note vectors (S10); lay `opens` out in the page's order and names; track the page's revisions. |
| S1 | `opens` was written from ShieldedLabs/epoch-joinsplit `lean/Spec/RecoveryJoinSplit.lean`, not from the page of S0. | Read | Written from that file. | A condition that file has and the page does not, or the reverse, carried over here. | Covered by S0 once `opens` is laid out against the page. |
| S2 | `Pallas.Point` with `add` is the group of `y^2 = x^3 + 5` over the base field, of prime order the scalar modulus. | Kernel | `curve/EpochCurve/Pallas`: `basePrime`, `scalarPrime`, `forget_add`, `card_eq_scalar`, against mathlib's `WeierstrassCurve.Affine.Point`. | None within the logic. | Nothing needed. |
| S3 | `Blake3` is BLAKE3. | Vectors | `Tests/Blake3Vectors.lean`: 46 checks of `hash` and `keyedHash` against the `blake3` crate's outputs for the published inputs. `Tests/Blake3DeriveKeyVectors.lean`: all 35 `derive_key` cases of BLAKE3-team/BLAKE3 `test_vectors.json` at `3d2992d4`. | An input the vectors miss where they differ. | A formalization others accept, and a proof that this equals it. |
| S4 | `Blake2b.hash512` is BLAKE2b-512 with a personalization. | Vectors | `Tests/Blake2bVectors.lean`: RFC 7693's vector, 7 of BLAKE2/BLAKE2 `blake2-kat.json` at `ed1974ea` across the block boundary, and 10 `Zcash_ExpandSeed` outputs from zcash-test-vectors `orchard_key_components.json` at `6a879331`. Not covered: a personalized input of more than one block, which the note's randomness is. | Such an input where it differs. | A vector for it; see S10. |
| S5 | `Poseidon.hash` is Orchard's Poseidon (`P128Pow5T3`). | Vectors | `Tests/PoseidonVectors.lean`: 11 permutations and 11 hashes of zcash-test-vectors at `6a879331`; the hashes are checked by the kernel. | An input the vectors miss where they differ. | As S3. |
| S6 | `sinsemillaHash` and `Sequential.hash` are Sinsemilla with complete and with incomplete addition. | Vectors | `Tests/SinsemillaVectors.lean`: 9 hashes of zcash-test-vectors' test domains, each with a short last chunk, and the 32 Merkle hashes of `orchard_empty_roots.json`; each also by `Sequential.hash`, which must be defined with the same point. The test domains' start points are recovered from their first vectors, which so test nothing. | A message where they differ. | As S3. |
| S7 | `Orchard.parameters` are Orchard's fixed points and Sinsemilla's 1024 generators. | Vectors | `scripts/trust_vectors.py constants` compares all 2,060 coordinates with zcash/orchard at `c7d0bf3c` and zcash/sinsemilla 0.1.0: none differ (`scripts/orchard_constants.txt`). The six points' encodings are also checked in Lean against zcash-test-vectors' generators. That those constants are the outputs of hashing to the curve is assumed: hashing to the curve is not defined here. | A coordinate that differs from the cited constants. | A definition of the group hash. |
| S8 | `leafHash`, `parentHash` and `membershipRoot` are the recovery tree's hashes. | Read, with a known difference | They are BLAKE3 `derive_key` under a context string for the leaf and for each level, as the source of S1 has them. The construction of pqzcash's `ragu-pcs/commitment-tree-hash.md` at `a4ed7e09` is another: BLAKE3 `keyed_hash` under a key of the pool, the level and the position. No vector: `Tests/TreeVector.lean` tests the transaction's tree. | A path whose root differs from an independent implementation's. | Decide which construction the circuit is to have; then a tree vector for it. |
| S9 | `Statement.encode` is the statement's 200 bytes, and the theorem's public input is those bytes. | Kernel, for the second half | `encodePublic C s = publicOfBytes C s.encode` (`encodePublic_eq_publicOfBytes`), and 200 bytes are determined by their public words (`publicOfBytes_injective`). That the layout of the 200 bytes is the protocol's is read, with S0. | A verifier that orders or sizes a field otherwise. | Fix the layout with the artifact (V2). |
| S10 | Keys, commitments and nullifiers of whole notes are the protocol's. | Vectors, in part | `Tests/OrchardKeyVectors.lean`: for the 10 vectors of zcash-test-vectors `orchard_key_components.json`, the spend authorization key's `x`, `nk`, both viewing keys, the transmission key, the note commitment and the nullifier agree. The tests evaluate versions with a double-and-add multiplication, proved equal to `keys`, `openNote` and `openInput` for Orchard (`curve/EpochCurve/FastMultiple.lean`). Not covered, having no published vector: the note's randomness (`PRF^expand` with tag `0x0b`, which standard Orchard does not use), a note under the internal key, the tree's hashes, the balance and `opens` as a whole. | A note whose nullifier here differs from a reference implementation's. | Vectors from an implementation of this statement, for the randomness and the tree. |

### The theorem's hypotheses

| ID | Claim | Status | Evidence | A counterexample would be | What would raise it |
|---|---|---|---|---|---|
| H1 | `OnCurve Orchard.parameters`. | Kernel | `onCurve_orchard` (`curve/EpochCurve/OrchardParameters.lean`), from the kernel's evaluation of the literal points in `Epoch/Proofs/Spec/Orchard.lean`: 8 theorems of 128 generators, each module under 10 s and 1.2 GB. | None within the logic. | Nothing needed. That the points are Orchard's is S7. |
| H2 | `SinsemillaDefined Orchard.parameters`. | Kernel | `sinsemillaDefined_orchard`, from the same evaluation. | None within the logic. | Nothing needed. |
| H3 | `(circuit (Tables.ofParameters Orchard.parameters)).lower` is `some C`. | Compiled | `export-joinsplit all` lowers it: word log 21, gate log 21. It lowers the circuit of H4's tables. | Lowering returning `none`. | Follows from X2 once the artifact is kernel-bound. |
| H4 | The exporter's tables are `Tables.ofParameters`'s. | Compiled, in part | The arrays follow the definitions' recurrences; 10 entries are compared with the definitions called directly. | An entry that differs. | A kernel-checked certificate of the tables. |

### The proof

| ID | Claim | Status | Evidence | A counterexample would be | What would raise it |
|---|---|---|---|---|---|
| P1 | For Orchard's parameters and every `C` the circuit lowers to: if some witness satisfies `C` on the public input of 200 bytes, the bytes are the encoding of a valid statement. | Kernel | `Circuits.RecoveryJoinSplit.valid_of_satisfies_bytes_orchard` (`curve/EpochCurve/OrchardParameters.lean`); `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`. Its one hypothesis is H3. For any parameters meeting H1 and H2: `valid_of_satisfies_bytes_ofParameters`. | None within the logic. | P2, P3; H3. |
| P2 | No theorem depends on an axiom beyond the standard three, and none uses `native_decide`. | Kernel, by CI's audit | CI's axiom audit (axiom-audit v0.1.2, allowing `propext`, `Classical.choice`, `Quot.sound`) passes on every module: 10,630 declarations in one import of all the library's modules, and each check program's module separately. CI's bans on `native_decide`, in both packages, pass. | A declaration the audit does not reach. | Nothing needed while CI runs it. |
| P3 | An independent kernel accepts every module. | Kernel, twice | CI's `leanchecker` step passes on all 165 modules, one at a time. | A module it rejects. | Nothing needed while CI runs it. |
| P4 | This branch passes CI. | Met, with one unexplained crash | Both jobs pass in CI on the draft pull request (2026-12-18; the main job in 17 minutes), and every step passes when run locally with CI's commands and pins: the strict builds, module coverage, the audits of P2 and P3, each module within 45 s and 4 GB (the slowest 14 s, the largest 1.6 GB), and the check programs, among them `check-chord all`, `check-transaction` with 2 and 16 Actions, and 16 cases of `check-hints`, one for each kind of chip. Once, on 2026-12-19, the step that re-checks each module with `leanchecker` ended in a segmentation fault (exit 139) late in its loop, without naming the module; the same commit passed when the job was run again. The strict build, whose kernel checked every proof, passed both times. Locally the crash has not been seen: every module passes, also with an eighth of the stack, and the last 27 modules of the loop pass 12 times each. The cause is not known. The step now names each module and checks a failing one twice more. | A later change that fails a step; a fault in `leanchecker` or in a module that the re-check does not survive. | Find the module and the cause when the crash next shows. |
| P5 | The witness of `valid` is extracted. | Not claimed | The transfer is obtained classically (`extract`); there is no model of an extractor. | Not applicable. | A computable decoder, if knowledge soundness is to be stated. |

### That the theorem is not vacuous

| ID | Claim | Status | Evidence | A counterexample would be | What would raise it |
|---|---|---|---|---|---|
| N1 | Each gadget's chips hold on an honest prover's witness. | Compiled | `lake exe check-hints all`: 36 cases, among them a whole Poseidon hash and a whole scalar multiplication, each checking every AND constraint of every call, and two that must fail. It checks chips' constraints, not the lowered system. | An honest input a chip rejects; one was found this way and fixed (the Poseidon enter-basis map). | Completeness proofs (N4). |
| N2 | The chord addition's lowered system accepts an honest witness and rejects a wrong sum and equal points. | Compiled | `lake exe check-chord all`. | As N1. | As N1. |
| N3 | The whole circuit's lowered system accepts an honest witness, on the public input of the specification's statement. | Compiled, and Rust | One transfer: a note of value 1000 spent at its `membershipRoot`, a note of value 0, notes of 600 and 400 made. 0 of 2,097,152 gates and 0 of 64,456 I/O checks fail; one bit of the anchor flipped is rejected. The check is `export-joinsplit all check DIR`; the witness is the Rust generator's (`witness/`), and the specification's `Point.multiple` was run as double-and-add. | A valid transfer with no accepted witness. | More transfers (non-zero net value, internal spends); N4. |
| N4 | Every valid transfer has a witness. | Missing | No completeness theorem for this circuit. One case that had no witness is fixed: the scalar multiplication rejected the scalar 1, where two table entries add a point to itself; those nine additions are now the complete addition, and `check-hints` has the case ("scalar multiplication by one"), which the earlier circuit fails. | As N3. | Prove it. |

### From the theorem to what a verifier checks

| ID | Claim | Status | Evidence | A counterexample would be | What would raise it |
|---|---|---|---|---|---|
| X1 | There is an artifact for this circuit. | Missing | `export-joinsplit` prints sizes and writes a witness program; no chip system is written. | Not applicable. | Decide what is shipped: the lowered system, or the chips and the calls with lowering done by the verifier's side. |
| X2 | The artifact is the `C` of P1. | Missing | It would come from compiled Lean. | Bytes that decode to another system. | Kernel-check what is shipped against its definition, in parts; the kernel evaluates a chip of 3,198 expressions in 3 s and 0.9 GB, and one of 74,283 not within 2.7 GB as written. |
| X3 | The exporter changes nothing but the encoding. | Missing | `Check/FlatExport.lean`, for the hash circuit, also transforms the system; no theorem relates its output to `ChipSystem.Satisfies`. | A system the exporter writes that accepts more than `C`. | A theorem for each transformation, or none of them. |
| V1 | The verifier checks exactly the artifact's system. | Missing | No verifier for this circuit. See step 4 of the chain below. | Not applicable. | Step 4. |
| V2 | The verifier's public input for a statement's bytes is the one the theorem uses. | Kernel on the Lean side; no verifier | `valid_of_satisfies_bytes` (`curve/EpochCurve/RecoveryJoinSplitPublic.lean`): if some witness satisfies `C` on `publicOfBytes C bytes`, for 200 bytes, the bytes are the encoding of a valid statement. It follows from `valid_of_satisfies_public`: a public input on which `C` is satisfiable is the encoding of a valid statement, whatever it is. What is left is that a verifier computes `publicOfBytes`: each word the little-endian number of its bytes, 4 for the anchor's and the signature hash's words and 8 for the others. | A verifier that packs the bytes into words otherwise. | The verifier (V1). |

### Outside this ledger

Zero knowledge, the proof system's soundness, the verifier's implementation, and consensus rules
such as that a nullifier is new.

## The chain

1. **Specification.** The statement is written in Lean, independently of any circuit, in
   `Epoch/Spec`: for example, `Spec/Transaction/Tree.lean` defines `merkleRoot`, and
   `Spec/Blake3.lean` defines BLAKE3. The BLAKE3 definition is tested against the published test
   vectors in `Epoch/Tests/Blake3Vectors.lean`, and the tree's `merkleRoot` against an
   independent implementation in `Epoch/Tests/TreeVector.lean`. Specifications are stated on
   bytes, as the protocol is; what a circuit computes on words is related to them by proved
   lemmas (`Epoch/Proofs/Spec`).
2. **Circuit to specification (proved).** The circuit is a program in Lean, and the
   `ChipSystem` `C` it lowers to, as defined in `Epoch/R1CS.lean`. The proof has three layers,
   each proved once and reused:
   - **Lowering** (`Epoch/Proofs/Arithmetization`). A circuit program writes a log
     (`Log.lean`): each private input, each chip call with the values passed, each value it
     asserts is zero (`assertValueZero`), and each composite chip's run. Its values are terms
     over variables, a call's vectors, the private inputs and the public values
     (`Var.publicValue`, a public input when the circuit makes it public as itself), so a value
     means the same however the program continues, and the log means that every entry holds in
     an environment of the variables' bits. `assemble` replays the log through
     the circuit builder, which places each call in its chip's region and each private input
     in the first call input that takes it whole, and makes public the values the program
     returns. `assemble_sound` holds for every program: if the circuit it assembles lowers to
     `C` and `C` is satisfied, the log holds in the environment the witness gives, and each
     public word is its value's. Under it, `Circuit.lower_sound` holds for every circuit: if
     `C` is satisfied, every invocation's chip constraints hold on its vectors, every copy
     constraint holds, and each public word's bits above its value's width are zero
     (`Circuit.publicInput_canonical`); `lower_sound` does the same for every chip. Chip vectors
     and circuit values carry their width in their type, so programs and proofs never state
     the widths of vectors or values.
   - **Gadgets** (`Epoch/Proofs/Gadgets`). The chip builder produces each chip's IR from its
     program, and the chip's proof is about that program; a `TypedChip` holds the kernel's check,
     once per chip, that it is well formed, that its vectors are at most 64 bits, and that its
     interface is as calls bind it. The BLAKE3 gadgets' specifications
     (`compress_spec`, `hash_spec`, `keyedHash_spec`, `merkleNode_spec`, and `merkleRoot_spec`,
     stated against the transaction statement's `merkleRoot`) build on the chip's, and the
     transaction statement's hashes and value checks (`Proofs/Gadgets/Transaction.lean`,
     `Proofs/Gadgets/ValueChecks.lean`) on those and the value checks chip's.
   - **Circuits** (`Epoch/Proofs/Examples` for the Merkle path, `Epoch/Proofs/Circuits` for the
     transaction). A circuit's proof composes its program's specification from the gadgets', and
     reads it as the statement's specification.

   For the Merkle path, `Examples.MerklePath.sound` is `Reduction.Sound` (`Epoch/R1CS.lean`), for
   every depth and every `C` the circuit lowers to (CI checks that it lowers at depths 32, 5 and
   1; at depth 0 it does not), and
   `encodePublic_rootOf` says each public input `C` accepts is the encoding of the root it
   states, by the round trip proved once for every circuit whose public values are words of
   one width (`Circuit.encodeWords_decodeWords`). `Examples.MerklePath.complete` is
   `Reduction.Complete`, for every depth and every `C` the circuit lowers to: every leaf, position
   and path whose Merkle root is `root` encodes to a witness that satisfies `C` on `root`'s public
   input (see completeness, below). For the transaction, `Circuits.Transaction.sound` is
   `Reduction.Sound` against the relation without spend authority, for up to 16 Actions and
   every `C` the circuit lowers to, and `encodePublic_publicOf` says each public input `C`
   accepts is the encoding of the public input it states, its values of several widths each in
   the low bits of its own public word. No proof evaluates a circuit, so their
   cost does not grow with the number of invocations. The kernel does evaluate each chip once, to
   check it is well formed and its interface is as calls bind it, so that cost grows with the
   chip's size; chips are fixed size. All of this is kernel-checked and uses only the standard
   axioms.
3. **The circuit is satisfiable (checked by compiled code).** `lake exe check-merkle-path`
   lowers the circuit and checks that `C` exists and that its chips' rows fit them, and that the
   circuit has a nested description (`Arithmetization.describe`; see step 4). For the
   tree test vector's leaf and path, it computes the witness the reduction encodes
   (`assembledWitness`, as `assembledWords`, proved equal by `assembledWords_eq`) and checks that
   it satisfies `C`, as `System.check` (`Epoch/R1CS.lean`) decides, on the public input of the
   specification's root. CI runs this check at depths 32, 5 and 1. At those depths it shows `C`
   is satisfiable, so step 2 is not vacuous there, and that the circuit computes the
   specification's root on that input. `lake exe check-transaction` does the same for the
   transaction circuit with 2, 4, 8 and 16 Actions, on the specification's test vectors for 2 and
   4 and on that of 2 repeated for 8 and 16, with the vector's public inputs as the public values
   its calls read, and also checks that the public input it computes is the vector's public input
   encoded; CI runs it with 2 and 16. Step 2 holds for every witness.
4. **Circuit to verifier (not built yet).** Nothing yet says that the verifier checks
   exactly `C`, because there is no prover or verifier yet. This link plays the role that
   comparing verifying keys plays for Plonk. It needs three things:
   1. **The `ChipSystem` is the verifying key, and the verifier reads it directly.** A
      sumcheck-based verifier needs the multilinear extensions of the gate matrices A, B and C,
      and of the copy-check matrix, at random points. Because chips repeat across regions, it
      can compute these from `C`'s own content (chip operands, region bases and I/O checks) at a
      cost proportional to the chips, not the circuit. The copy checks are meant to be read the
      same way, from the circuit's nested description (`Arithmetization.Description`): each
      composite chip's copy constraints once, as a definition, and each run as a call of it.
      `describe` returns a description only if it expands to exactly the circuit's copy
      constraints (`expand_of_describe`), which lowering turns into `C`'s copy checks. Not yet
      built: lowering a description itself, to the copy checks with their ports, which a verifier
      would read; and the layout a succinct evaluation needs, the runs of one definition placing
      their invocations at regular, power-of-two-spaced positions. The alternative is to commit
      to the matrices in a preprocessing step and have the prover open them; `C` then enters through
      whatever builds those commitments.
   2. **A proof that the verifier's structured evaluation equals the true multilinear extension
      of `toSystem C`'s matrices.** This is the bridge layer between circuits and the proof
      system. Without it, a bug in the fast evaluation would make the verifier check a different
      circuit from `C`, and the proof system's soundness ("an accepted proof means some witness
      satisfies `toSystem C`") would not carry over to the real verifier.
   3. **A canonical encoding and hash of `C`.** Nothing encodes `C` yet. Lean would emit the
      encoding, the prover and verifier would read it, and its hash would go into the
      Fiat–Shamir transcript to bind proofs to this circuit. The hash names and binds the key; the
      verifier computes from `C` itself. A verifier that reads the encoding differently from Lean
      would check a different circuit, so how it reads `C` needs a check of its own.

   With all three: a proof accepted under key `H` means some witness satisfies the `C` that
   hashes to `H`, and step 2 says that `C` implies the specification.

## What is trusted

- Lean's kernel, for steps 1 and 2. leanchecker re-checks every module with a fresh kernel; CI
  runs it on one module at a time, because replaying all modules in parallel crashes
  leanchecker v4.36.0 here.
- Lean's compiler and runtime, and the check programs, for step 3 (`check-merkle-path`), for the
  hash gadget run as a circuit against BLAKE3's test vectors (`check-hash-gadget`), and for the
  specification's test vectors, which are `#guard`s run by compiled evaluation. Once the chip system is exported
  (step 4), also for the exported system being the `C` of step 2: the theorems are about the
  system Lean's definition of lowering gives, and the export would come from running that
  definition compiled.
- **Nothing compiled for any chip's soundness.** What soundness rests on of a chip
  (`TypedChip.sound`: its interface's inputs are the chip's, it is sound, `Chip.Sound`, and its
  committed vectors are at most 64 bits) is the kernel's for every chip, and no theorem uses
  `native_decide`: CI fails if it appears, and the axiom audit allows the three standard axioms
  only. `build` checks the chip a program describes once, when it runs, and gives it only if the
  check passes, and otherwise a chip no assignment satisfies (`Chip.checked`); so those facts
  hold of every built chip, from a proof about `build` and not from evaluating the chip
  (`build_sound`). The kernel evaluates:
  - for the compression chip and the value checks chip, the whole program, in the one
    `decide +kernel` of `ChipChecks`, which also gives their well-formedness (and for the two
    test chips of `Tests/LoweringChecks.lean`, in that of `TypedChip.sound`);
  - for the Pallas field product chip and the chord chip, whose programs take the kernel too
    long, only the declaration of their inputs (`FieldProduct.declaredSoundChecks`,
    `Chord.declaredSoundChecks`), a few seconds each. Their well-formedness beyond `Chip.Sound`
    (witness sources read earlier positions, inputs are plain, widths fit) is not checked by
    the kernel or by compiled code in a proof; nothing proved uses it. Completeness of those
    two chips would.
  That those two chips pass `build`'s check, and so are what their programs describe and not the
  chip nothing satisfies, is not proved: the check programs find it by running them
  (`check-field-product`, `check-chord`), and soundness does not depend on it.
- The references the test vectors come from: BLAKE3's published inputs with the `blake3` crate's
  outputs, and the independent implementation of the tree the tree vector's root was computed
  with.
- The CI workflow and the actions it pins: `lean-action` and the `axiom-audit` tool, which
  checks that every theorem uses only the standard axioms.

## What the proofs do not cover yet

- **The Pallas field product and the chord addition are proved sound, not complete.**
  `assertProduct_spec` (`Epoch/Proofs/Gadgets/FieldValue.lean`) says that a call of the field
  product chip makes its remainder the product of its factors modulo the prime, and
  `chordAdd_spec` (`Epoch/Proofs/Gadgets/ChordAddition.lean`) that the chord addition's result
  satisfies the addition's equations modulo the prime (`ChordSum`), for points with coordinates
  below the prime. `chordAdd_sound` (`curve/EpochCurve/ChordAddition.lean`) reads those
  equations on the curve: on values that hold two points of the Pallas curve
  (`Epoch/Spec/Pallas.lean`), the result holds their sum.
  - The facts about the curve and its field (the prime is prime, inverses, no point with
    `y = 0`, the addition formulas) are in the package `curve/`, the one part of the project
    that depends on mathlib. Everything in `Epoch/` is checked without it.
  - Not proved yet: completeness, that true products and sums, with an honest prover's hints,
    satisfy the chips. `check-field-product` and `check-chord` test it on a few values. A proof
    would also need the two chips' full well-formedness (`Chip.WellFormed`), which completeness
    takes as a hypothesis (`TypedChip.Complete`) and which nothing establishes for them: the
    kernel cannot evaluate them, and no theorem about the builder gives it.

- **The transaction without spend authority, and its soundness only.** The transaction circuit
  (`Epoch/Circuits/Transaction.lean`) is proved sound for up to 16 Actions against the relation
  without spend authority (`Circuits.Transaction.sound`). Spend authority is not in it, and its
  completeness is not proved. The generic layer allows it: witness generation takes the bits of
  the public values calls read (`computedEnv`), and `assemble_complete` holds for any. What is
  missing is reading the relation into it: that the value checks chip and the balance assertions
  hold on what the relation's witness computes, with the statement's public inputs as public
  values, and that the public input it computes is `encodePublic`'s.
- **The public input as bytes, at the verifier.** The transaction reduction's public input is
  the specification's `PublicInput`, one value per public word. The specification's byte string
  and `PublicInput` are in one-to-one correspondence: `decode?` reads a string, rejecting a wrong
  length or a flags field with a bit above `enS` and `enO`, and `encode` writes one, and they are
  proved inverse (`Transaction.decode?_encode`, `Transaction.encode_of_decode?`). So a verifier
  that reads the string with `decode?` and passes the result to `encodePublic` checks exactly
  the statement the string states. That the verifier does so is part of the link of step 4.
- **Extraction.** `Reduction.Sound.decode_extracted` and `badEvent_imp` are one-line
  logical steps: there is no model of an extractor, its probability of success, or its running
  time.
- **A circuit's private witness is laid out by hand.** A reduction encodes its witness from
  bits for each private input (the Merkle path's `privatesOf`), numbered as its program takes
  them, and proves that numbering with lemmas about its own program. A generic encoding, reading
  each handle's private input off its term with one lemma about programs built from
  `privateInput`, would save each circuit that work.

## Conventions for extending it

- **A circuit proof composes specifications, with no state.** A circuit program's specification
  is `Spec prog φ`: in every environment its log holds in, `φ` holds of its result. Each step
  of a program is `Spec.seq`, whose continuation may assume the step's specification; loops use
  `Spec.foldlM` (`Spec.foldlM_facts` with a fact of each element) and `Spec.ofFnM`, and a program
  that only adds private inputs says nothing (`Spec.true`). A call's specification
  (`callTyped_spec`) gives its outputs as a call's vectors, on which the chip's constraints hold and
  whose inputs equal the values passed, one segment of the interface at a time; it reads each
  segment with `wordsOf_of_inputs`, `wordOf_of_input` or `bit_of_input`, its outputs with
  `wordsOf_outputs`, and applies the chip's theorem. Chip programs run in the chip builder's state,
  and are proved in its logic (`Program.lean`: `Logic.Spec`, one `ChipSpec.step` per part, then
  `ChipSpec.done` or `ChipSpec.last`).
- **Widths are types.** Chip vectors are `Vec w` and circuit values are `Value w`; programs
  and proofs never state their widths.
- **A chip is called by its `TypedChip`.** Each chip states its `Interface` in segments of one
  width, and its `TypedChip` carries what soundness rests on (`TypedChip.sound`). A gadget
  calls it with `callTyped`, passing values typed by the segments and getting typed outputs
  back, so a call's inputs' number and widths hold by construction; assembly places the call
  in the chip's region, so no program names a region.
- **A gadget that calls chips is a composite chip.** It runs its body under `composite name`, a
  node of the log, so the circuit can be described one composite at a time; its specification is
  its body's (`composite_spec`). Assembly places calls with no regard for composites; the
  description reads the runs off the log, with the whole program as the root, `circuit`, which
  alone holds the copy constraints of the public values. It gives a definition per name and
  shape: runs of one name
  whose copy constraints differ beyond their invocations, outside values and constants (as when a
  private input lives in one run's call and reaches the next by a copy constraint) get a
  definition each, and a constant that differs between runs of one definition becomes an argument
  of its calls. A name only groups runs, so a wrong one costs definitions, never soundness, and a
  composite with parameters needs none in its name: runs that differ in shape get definitions of
  their own.
- **The program returns its public values.** `assemble program publics` makes public, in order,
  the terms `publics` gives of the program's result, so a program states its public values as
  values, and `assemble_sound` gives each public word as its value's word. No gadget publishes,
  so no specification tracks public positions.
- **A chip's theorem comes from its program's.** `ChipSpec.holds` gives a sound chip's
  program specification whenever its constraints hold (a chip that holds passed `build`'s
  check), and `Input.word`, `Input.bit`,
  `words_of_inputs` and `Output.word` read its named inputs and outputs as the chip's vectors.
- **One kernel check per chip.** A chip's well-formedness, widths and interface are checked
  together, in one `decide +kernel` of its `ChipChecks`, so the kernel builds the chip once
  (`Gadgets.Blake3.compressionChecks`); a chip too large for that checks only its declaration
  (see "Nothing compiled for any chip's soundness" above). Well-formedness covers what
  soundness and completeness rely on:
  expressions and witness sources read only earlier positions, input and output names are
  distinct, inputs are distinct plain vectors, and every expression and constraint reads only
  bits below the widths of what it reads (`Chip.WidthsFit`). Both passes that look something up
  by position are written so the kernel's steps stay near the chip's size: the width check finds
  a position's width in the widths packed as one number, by a shift, which the kernel does
  natively, and the source check takes the witness sources in step with the expressions that
  read their vectors. The compression chip's module checks in about 5 s.
- **Nothing evaluates a program.** Chips and a circuit's handles are `@[irreducible]`, each with
  an `_eq` lemma proved in its defining module. Proofs never use
  `rfl`, `show` or `decide` against them; the kernel evaluates each chip only for its
  well-formedness and interface checks. The kernel ignores `@[irreducible]`, so a proof must
  not leave it to decide that two forms of a chip's vector name are equal: the interface readers
  give each name exactly as the chip's theorem states it (`ids k`, not `(Vector.ofFn ids)[k]`).
- **Rule out by construction what can be; lowering checks the rest.** Programs built with the
  log's operations cannot write what no circuit means where a type can say so: a call's inputs
  and interface are its chip's (`TypedChip`, `callTyped`), every chip vector is at most 64 bits
  (`TypedChip`), and a hash is at most one chunk (`hash`'s length bound); assembly places every
  call in a region that exists. Lowering checks these again, since a `Circuit` is data. What the
  types do not rule out, lowering rejects (`Circuit.errors`), with a test in
  `Epoch/Tests/LoweringChecks.lean`: the log numbers its calls and private inputs as they come and
  each value reads only what is made before it, and only public values that are public inputs
  (`logErrors`); every value in a copy constraint
  fits, at most 64 bits, which also bounds each public value, its
  constant below `2 ^ width`, and each placement inside its width and inside its source, which
  exists; every private input lives in a call input; and, for a circuit with no other error,
  each copy constraint reads inside its vectors' widths (`Circuit.PlacementsFit`, which
  completeness uses; the fit checks should imply it, but that is not proved, so `assemble` checks
  it). Only lowering checks these, so a proved
  circuit must also be shown to lower, as its soundness theorem assumes and CI checks. A new
  operation states what it needs in its types where it can, and otherwise adds its rule here, with
  its test. And a specification's hypotheses should exclude only what no caller needs: `hash_spec`
  once assumed a non-empty message, which hid that the gadget hashed the empty one wrongly.
- **Public inputs are decoded generically where they can be.** A circuit whose public values are
  words of one width uses `encodeWords` and `decodeWords`, and `Circuit.encodeWords_decodeWords`
  proves its round trip; the transaction's, of several widths, has its own
  (`Circuits.Transaction.encodePublic_publicOf`).
- **Specifications are in bytes.** A specification states its hashes and values on bytes, as the
  protocol does, and its relation's public and private values are bytes. A circuit's
  specifications are stated on words, and lemmas in `Epoch/Proofs/Spec` carry them to bytes,
  once: `Blake3.keyedHash_flatMap` for a keyed hash of whole words, and `digest_keyWords` and
  `keyWords_digest` for a 32-byte value and its words. A 32-byte value, BLAKE3's keys and
  outputs among them, is a `Vector Byte 32`, so no specification can pass a key of another
  length.

## Known costs of extending it

- **What lowering does not check.** Lowering rejects a circuit that does not mean what its
  program wrote (see the conventions above), but not one that means less than was intended: it
  does not check, for example, that every region is called, that every public bit is placed, or
  that every public output reads a committed vector. Such a circuit is still sound, but may not
  prove what was meant.
- **Positional chip calls.** A call passes and reads its interface's segments by position; for a
  chip of more than a handful of segments, naming them would read better.

## Outside the chain

- **Witness generation** is the reduction's `encodeWitness`, `assembledWitness`
  (`Arithmetization.Encoding`), which completeness is proved of, from bits for the private inputs
  and for the public values calls read. Read as a program it computes a value again at each bit
  read, so the check programs compute it as `assembledAssignment` and `assembledWords`, with each
  value computed once (a vector's bits below its width as a word, a chip's expressions and a log's
  calls in order, where each private input and call lives read from maps, and each witness word
  assembled as a number); `assembledWords_eq` proves the two equal. That the compiled program
  computes what the definition says is Lean's compiler's, as for the rest of the check.
- **Completeness** is proved, in layers that mirror soundness's, each once:
  - *Chips*: a chip built with the builder's operations holds exactly when each committed vector
    holds what its witness source computes and its assertions hold (`CompleteSpec.holds_iff`);
    each operation that commits a vector adds the rows that pin it to its source and no more,
    and the builder lists the rest as assertions. From any inputs, `Chip.compute` gives such an
    assignment (`Chip.computes_compute`), and a chip with no assertions holds on it; the
    compression chip does (`compressionChip_holds_compute`), and a chip with assertions where
    they hold on it (`CompleteSpec.holds_iff`). That it is the only one below each
    vector's width is not proved: it would also need each witness source to read its operands
    no wider than its vector, which well-formedness does not check.
  - *Logs*: witness generation's environment, computed call by call from private inputs and the
    public values calls read (`computedEnv`), holds a numbered log in which each call's chip holds
    on what it computes from what the call passes (`holdsAll_computedEnv`), and each asserted
    value is zero. That obligation is the chips' and the assertions': a chip with no assertions
    meets it on any inputs (`TypedChip.Complete`, and `CallsComplete` of a program, which
    composes); a chip with assertions meets it only on inputs that satisfy them, and an assertion
    only where its value is zero, which the statement's relation must give.
  - *Assembly*: the replay places each call and private input so that the assignment giving each
    invocation its call's vectors satisfies the assembled circuit (`AssemblyFacts.holds`).
  - *Lowering*: an assignment that satisfies a circuit encodes to a witness and public input that
    satisfy the chip system it lowers to (`Circuit.lower_complete`), for well-formed chips. A
    chip's vectors have disjoint columns inside its invocation's words, for every chip
    (`Chip.columns_spec`), so the witness holds each vector's bits where lowering reads them.
  `assemble_complete` composes them, and `Examples.MerklePath.complete` reads the Merkle path's
  relation into it.
