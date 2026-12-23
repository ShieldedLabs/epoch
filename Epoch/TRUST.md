# What the circuit proofs establish, and what they rely on

The goal: if a verifier accepts a proof for a statement, the statement's specification holds. This
note sets out the chain from an accepted proof to the specification: which links are proved in
Lean, which are checked by compiled code, and which do not exist yet.

**The transaction's circuit here checks no signature.** The transaction's theorem,
`TransactionWithoutSpendAuthority.decodes`, is about the relation without the signature by `ak`
over `sighash`, which it neither checks nor assumes. An accepted proof of it does not show that a
spend is authorized: anyone who knows a note's private inputs, with no signing key, can make one,
for any `sighash`. It must not authorize a spend until the signature is checked by other means
that are linked to it ("What the proofs do not cover yet").

## The chain at a glance

| Link | Checked by | State |
|---|---|---|
| 1. The specification says what is wanted | review, and test vectors | written |
| 2. The system a circuit is exported as, over one vector that begins with the unit and the public words, holds a witness of the relation: every witness of a statement is held, at fixed places, by a vector that satisfies it, and whatever satisfies it holds one at those places (`decodes`) | Lean's kernel | proved for the transaction **without spend authority**, the Merkle path, the value balance and the chains |
| 3. The bytes written, as `VK.readSystem` reads them, are a system the same vectors satisfy, if `VK.check` is true of them (`VK.check_decodes`) | Lean's kernel, once for every circuit and file; Lean's compiler running the check on each file | proved; the check is run compiled |
| 4. The prover and verifier read the bytes, once packed into the one file they take, as that system, and the verifier's evaluation of it is the system's | their implementation | outside this repository; that they load the same constraints is tested, their evaluation is not but by step 3's runs |
| 5. The proof system is sound, and binds the system it was run on | its own analysis | outside this repository |
| 6. The witness the prover computes is one the system accepts | Lean's kernel for the generator in Lean; a comparison in CI for the two faster generators | proved of one generator, tested of the others |

What a person must read to know what links 2 and 3 say is `Statements.lean` and the files in
`Epoch/Spec`, and nothing else: 932 lines for what the circuits accept and hold (link 2), and 333
for what a verifying key's bytes mean (link 3). `lake env lean Surface.lean` lists and counts
them, and fails if a statement reads anything outside them but a circuit by name. The compiler,
the circuits and their gadgets are not among them, and the proofs, which only the kernel need
read, are in `Epoch/Proofs`.

There are five statements: one for each circuit, about the system it is exported as (link 2),
and `VK.check_decodes` (link 3): bytes that `VK.check` accepts as the key of a circuit are, as
`VK.readSystem` reads them, a system that holds a witness of a specification wherever the
exported one does. The lemmas named below are their steps, proved in `Epoch/Proofs`.

## The chain

1. **Specification.** The statement is written in Lean, independently of any circuit, in
   `Epoch/Spec`: for example, `Spec/Transaction/Tree.lean` defines `merkleRoot`, and
   `Spec/Blake3.lean` defines BLAKE3. The BLAKE3 definition is tested against the published test
   vectors in `Epoch/Tests/Blake3Vectors.lean`, and the tree's `merkleRoot` against an
   independent implementation in `Epoch/Tests/TreeVector.lean`. The transaction's relation,
   hashes and public input string are tested against another independent implementation, on
   statements of 2 and 4 Actions (`Epoch/Tests/TransactionVectors.lean`). Specifications are
   stated on bytes, as the protocol is; what a circuit computes on words is related to them by proved
   lemmas (`Epoch/Proofs/Spec`).
2. **Circuit to specification (proved).** A circuit is a program in Lean (`CircuitM`,
   `Epoch/Arithmetization/Log.lean`), and the `ChipSystem` `C` it compiles to
   (`Circuit.compile`, `Epoch/Arithmetization/Compile.lean`), as defined in
   `Epoch/R1CS/Chips.lean`; the system it stands for is a `System` of `Epoch/Spec/R1CS.lean`.
   The proof has three layers, each proved once and reused:
   - **The compiler** (`Epoch/Proofs/Arithmetization`). A program writes one log: each vector
     it commits, each multiplication row, each value it asserts is zero, and each call of a
     chip, with the chip's own log and the values passed. Its values are terms over variables,
     a frame's committed vectors, so a value means the same however the
     program continues, and the log means that every entry holds in an environment of the
     variables' bits (`Entry.HoldsAll`). A call's entry holds when the chip's log holds in the
     call's frame and each input vector there equals the value passed, so a chip called means
     what the same log written inline means. The compiler gives each frame an invocation of
     its chip's region, lays each committed vector out in columns of the invocation's words,
     lowers rows to gates and input copies and assertions to I/O checks. `Circuit.sound` holds
     for every circuit: if `C` is satisfied, the log holds in the environment the witness
     gives (`Circuit.env`), and the circuit's public words, which are its own first committed
     vectors as a chip's inputs are its own, are the public input's (`Circuit.sound_public`):
     one check each binds them. `Circuit.complete` is
     the converse: a log that holds in an environment whose committed bits are those the log
     declares has a witness that satisfies `C`. `Circuit.compile_eq_compiled` says every circuit
     compiles: the regions the compiler places are aligned, apart and within the system. So
     the proofs are about `Circuit.compiled`, and the system the statements name
     (`Circuit.exported`) is what `compile` returns, lowered, over one vector.
   - **Gadgets** (`Epoch/Proofs/Gadgets`). A gadget is a program, and a chip is a `Template`,
     a program of its inputs; its specification is about that program, and no chip is
     evaluated. The BLAKE3 compression chip's (`compression_spec`), and the Merkle node's
     (`node_spec`) and `notePath_spec`, stated against the transaction statement's `merkleRoot`,
     and the value balance's (`valueBalance_spec`), build on the
     primitives' (`Proofs/Arithmetization/Log.lean`, `Addition.lean`).
   - **Circuits** (`Epoch/Proofs/Circuits`, `Epoch/Proofs/Examples`). A circuit's proof composes its program's
     specification from the gadgets', and reads it as the statement's specification.

   The top-level theorem of a circuit is `System.Decodes` (`Epoch/Spec/R1CS.lean`) of the
   system it is exported as, whose public words are the prover's vector's first: the unit,
   the public words, and padding. It says there are places in the vector, fixed before any
   statement or vector is, such that:

   - for every statement and every witness of it in the relation, on any words a verifier may
     give for the statement (a unit with bit 0 set, the public words, any padding), some
     vector that begins with those words satisfies the system and holds that witness at the
     places;
   - whatever satisfies the system on words whose unit has bit 0 set, the words are a
     statement's, and the bits at the places are a witness of it in the relation.

   A witness is written as bits by a function of the specification (`toBits`) that writes no
   two the same, and no two statements have the same public words. So what satisfies the
   system on a statement's words holds a witness of that statement, and of no other
   (`System.Decodes.direct`, a lemma). A relation with a hash in it has a witness for nearly
   every statement, so that one exists says little; this says the prover's vector holds one,
   and a reader of fixed bits cannot search for it. The first clause is for each witness, so a
   circuit that took only some witnesses of a statement would not meet it. Each bit read is an
   XOR of the vector's bits and a constant, which every value of the builder is
   (`Circuit.isRead_eval`).
   Nothing else of the system need be known, so its definition is not part of what is proved.

   The unit and the padding are as the reference's verifier treats them: it refuses a unit
   whose bit 0 is not set (`tools/reference-prove` tests that) and reads no other bit of it,
   and takes the padding as given. The theorem is for every such prefix, so nothing rests on
   what a verifier's caller puts there.

   For the transaction without spend authority, of fewer than `2 ^ 63` Actions,
   `TransactionWithoutSpendAuthority.decodes`: a satisfying vector holds `ak`, `nk` and each
   Action's private inputs, such that each spent note, whose paying key is derived from them, is
   in the anchor's tree unless its value is zero, each nullifier and new commitment is the
   statement's, each value is zero unless its kind is enabled, and the values have the
   statement's balance. The specification allows 2, 4, 8 and 16 Actions, the only sizes the
   tools take.

   For the Merkle path, at every depth, `Examples.MerklePath.decodes`: a satisfying vector
   holds a leaf, position and path whose Merkle root is the public input's. For the value
   balance, a second circuit, with sums wider than a word, guards and public values narrower
   than one, `Examples.ValueBalance.decodes`, for at least one action and fewer than `2 ^ 63`:
   it holds values that are zero unless their kind is enabled and have the statement's
   balance. With no action nothing reads the word of flags, and the theorem does not hold.
   For the chains, a third circuit, with hash keys that depend on secrets, digits read out of
   a digest and routing by private inputs, `Examples.Chains.decodes`: it holds a one-time
   signature whose digits sum as they must and whose chain ends hash to the key.

   Each is proved from theorems about the circuit's chip system, which are not top-level
   statements: `sound`, that every satisfying witness decodes, by a named decoder, to a
   witness in the relation; `holds`, that the witness a named generator computes satisfies
   the system and decodes to what it was generated from; and `public_encodes`.
   `Circuit.decodes` carries them to the one vector: a vector that satisfies the exported
   system holds, from an offset, a witness of the chip system (`exportedSystem_holds`), and
   every witness of the chip system is held by one (`exportedSystem_lifts`); the exporter
   writes a witness only as far as the last region, and a chip system reads no word past it.
   No proof evaluates a circuit or a chip, so their cost does not grow with the number of
   invocations or a chip's size. All of this is kernel-checked and uses only the standard
   axioms.
3. **The exported system, written and run (checked by compiled code).** `lake exe export-circuit`
   compiles a circuit, computes a witness, and writes the system of step 2 as
   two files: its verifying key, `NAME.vk`, which is the constraints and nothing else, and what
   the prover needs beyond it, `NAME.pk`. The exporter is not
   proved, and need not be trusted for soundness: `lake exe check-vk` reads the key back from
   disk and runs `VK.check` on its bytes, and `VK.check_decodes` says that bytes it accepts are
   a system that the same vectors satisfy. What the bytes mean is `VK.readSystem`
   (`Epoch/Spec/VK.lean`), which is audited and passes over no byte. No theorem is about the
   prover's file, and a wrong one can make a false statement verify: their verifier takes one
   file, packed from both (step 4), and their loader does not compare the constraints it reads
   there with the key's. A crafted prover's file, with the key unchanged, packs into a file
   whose verifier accepts a false root. What stops it is step 4: `reference-constraints`
   compares the constraints the loader holds with those Lean reads from the key, and the
   packed file's digest, which their verifier binds, is committed.
   CI runs the check on the key of each circuit with a theorem, and on each with a field
   changed by one, for the first, middle and last field of each kind, which it must refuse
   unless the change leaves the system the same. A digest of each key CI exports is committed
   (`tools/exports.sha256`), so that one who holds a key can check it is the one a commit
   writes. In CI, that prover's own witness generator computes the Lean witness from each
   exported witness program, its satisfaction check accepts that witness and rejects mutations
   of it (`tools/reference-witness`), and its prover and verifier prove and verify the exported
   Merkle path and reject a wrong public word (`tools/reference-prove`). Three circuits with
   no theorem go through the same witness comparison, for what the proved ones do not have
   (`Bench/Circuits.lean`): chips that call chips, a message of several blocks, and a routing
   network of `n log n` switches. A fourth, twenty of the chains' signatures, which has private
   chip inputs, a routing network and copies narrower than a word, is proved and verified as
   the Merkle path is, and its constraints are compared as the others' are (step 4). This is a
   test of the exporter and of the compiled compiler against an independent reader, not part of
   the proof: satisfiability is proved in steps 2 and 3. Also in CI, `lake exe check-merkle-path`
   runs at depths 32, 5, 1 and 0: it compiles the circuit, generates a witness for a test path with
   the generator completeness is proved of (`Entry.fillAll`), on the private inputs the theorem
   names, and checks, as `System.check` decides, that it satisfies `C` on the root's public
   input and does not with
   a bit of the root's first or last word flipped. `lake exe check-chains` does the same for
   the chains, whose steps' values are private inputs that live in a chip (`callWhere`), on
   the statement's public input and not on another key or message, and checks that wrong
   signatures are rejected. `lake exe check-value-balance` does it for the value balance, with
   inputs that must be rejected; for one or two actions it also checks that the witness is,
   word for word, the one the theorem names (`Circuit.generate`), which is too slow to run on
   the larger circuits.
   `lake exe check-transaction-without-spend-authority` does it for the transaction, at each
   size the specification allows, on the independent vectors, with a change to each part of the
   statement and of an Action that must be rejected. Two must be accepted: a wrong path of a
   note of value zero, and **another `sighash`**, since no signature is checked.
   The exported circuit of each size is proved and verified as the Merkle path is. That the
   reference's verifier then rejects a proof with a bit of `sighash` flipped shows that a proof
   is bound to its public words, and not that `sighash` was signed: a prover can make a proof
   for the other `sighash` as well.
   Each also checks that the exporter's generator (`Epoch/Check/Witness.lean`), a second
   implementation that no theorem is about, computes the same witness. What these runs test
   beyond the theorems is the compiled compiler and the layout of a witness in words.
4. **Bytes to verifier (outside this repository).** The prover and verifier are
   `epoch-joinsplit`'s. That they read the bytes as the system of step 2, and that an accepted
   proof means some vector with the verifier's prefix satisfies it, is theirs to establish;
   here it is tested by step 3's runs. Their loader takes one file, in which the constraints and
   the prover's data are interleaved, so there is a hop more: `lake exe pack-iwk1`
   (`Epoch/Check/Pack.lean`) copies the bytes of the two files into one. It is not proved, and is
   to be deleted when their loader reads the two. Three things would make this link as strong
   as the others:
   1. **A loader proved to read what `VK.readSystem` reads.** Today it is tested:
      `reference-constraints`, a binary of `tools/reference-witness`, lists the constraints
      their loader holds of the packed file, the rows in the compiled form their verifier
      evaluates, and compares them with those Lean reads from the verifying key. So the
      packing and the loading are tested together. Their verifier then moves each region to
      make room for its masks, which is not compared.
      Moving a region renames words of the witness, which changes nothing of what is accepted
      because of four checks `VK.readSystem` makes (marked (R) in `Epoch/Spec/VK.lean`); that
      argument is not proved.

      That `VK.check` is true of a file does not mean the reference takes it. It refuses some
      that Lean accepts, which can stop a proof and not make a false one verify: fewer than
      4,096 copy checks, an odd number of public words with the unit and padding, a vector of
      another size than its own, and a chip whose calls are one word apart (which the compiler
      does not make: a call has at least two words).
   2. **A proof that the verifier's structured evaluation equals the true multilinear extension
      of the system's matrices.** A sumcheck-based verifier computes these from the chips, the
      regions' bases and the copy checks, at a cost proportional to the chips and not the
      circuit. Without it, a bug in the fast evaluation would make the verifier check a
      different circuit, and the proof system's soundness would not carry over to it.
   3. **A canonical encoding and hash of the system in the transcript**, so that a proof is
      bound to the circuit it was made for. A system has more than one encoding that
      `VK.check` accepts (regions in another order, a run split in two, a chip with no calls),
      and the theorem covers each; `check-vk` takes only the exporter's, byte for byte, so that
      one digest names the system. The digest of the verifying key is that hash
      (`merkle.key`, in `tools/reference-prove`). Their verifier does not bind it yet, but the
      digest of the packed file, which holds the prover's data too: `tools/reference-prove`
      patches it to take that digest, which is committed (`merkle.packed.key`).

   The patch (`tools/reference-prove/any-circuit.patch`) changes their verifier in two ways,
   so what CI runs is not their verifier as published. It adds a constructor that takes the
   digest to pin. And it removes one check on a proof's length, that it is that of their
   circuit's proofs modulo 32: a proof holds a round for each level of a circuit's packets, so
   its length is another for another circuit, and with the check our proofs are refused as
   having an invalid length. The bounds on the length stay. The check removed repeats one the
   verifier makes later: what it reads of a proof is fixed by the circuit's number of packets
   (`packet_log`), but for a number of 32-byte digests, and it refuses a proof with bytes left
   over (`reader.finish()`). So every proof the verifier accepts for one circuit has the same
   length modulo 32, and for their circuit the patched verifier accepts exactly the proofs the
   published one does.

   With all three: a proof accepted under key `H` means some witness satisfies the system that
   hashes to `H`, and steps 2 and 3 say that system accepts only what the specification allows.

## What is trusted

- Lean's kernel, for steps 2 and 3. leanchecker re-checks every module with a fresh kernel, on
  every PR (the workflow's `check` job), one process a module (`tools/leanchecker.sh`).
- Lean's compiler and runtime, for the specification's test vectors, which are `#guard`s run
  by compiled evaluation, and for step 3: the theorems are about the systems Lean's definitions
  give, and that a file is one of them is a compiled run of `VK.check`.
- `VK.readSystem`, for what a file's bytes mean to the reference verifier (step 4).
- The references the test vectors come from: BLAKE3's published inputs with the `blake3` crate's
  outputs, and the independent implementation of the tree the tree vector's root was computed
  with.
- The CI workflow and the actions it pins: `lean-action` and the `axiom-audit` tool, which
  checks that every theorem uses only the standard axioms.
- `lake comparator`: it checks that each top-level theorem is proved with exactly its statement
  in `Statements.lean`, using only the standard axioms, and replays them through Lean's kernel,
  in a sandbox. CI runs it on every PR on a fresh checkout that nothing has built, so the
  proofs are built only in that sandbox, and code a proof runs while it builds cannot rewrite
  the statements (Linux's sandbox; the job is `statements`). The independent checkers bundled
  with Lean replay them too only in `trust`, after a merge to main or by hand
  (`lake comparator --paranoid`).
- `Surface.lean` and `Statements.pinned`, for the statements meaning what the audited files
  say and no more.
- The packer, `Epoch/Check/Pack.lean`, for step 4, while there is one.
- The driver of `check-vk` (`Epoch/Check/VKFile.lean`), for which circuit a name on its
  command line means, and for which layout: the prover's where `EPOCH_EXPORT_FOR_PROVER` is
  set, as for `export-circuit`. `VK.check_decodes` is about the circuit `VK.check` is given, for
  either layout.
- The prover and verifier, for steps 4 to 6. That includes the verifier's moving of the
  regions, which is right only if it gives each word used a place of its own and changes every
  reference to match.

## What the proofs do not cover yet

- **Spend authority.** The specification's relation has a signature by `ak` over `sighash`. The
  circuit has none, and no theorem assumes one. `ak` is a private input that no public word
  shows, so a proof that some key signed `sighash`, made elsewhere, says nothing of this one's
  `ak` until something links the two.
- **What the relation should say.** The theorem is of the relation as `Epoch/Spec` writes it.
  That it is enough for a protocol is not proved: for example, nothing in it forbids two
  Actions of a statement with one nullifier, which a verifier of the transaction must.
- **One witness generator.** Completeness is proved of witness generation as a function
  (`Entry.fillAll`, `Circuit.generate`). The exporter's generator (`Epoch/Check/Witness.lean`)
  is a second, faster implementation of the same walk, not proved equal to it: CI compares the
  two on the check circuits, and the independent reader of step 3 checks its witness.
- **Call equals inline, as a theorem about systems.** The log's meaning makes a call mean its
  chip's log inline, and the compiler can compile either; that the two systems accept the
  same public inputs is not stated.
- **The check, run by the kernel.** That a file is its circuit's verifying key is a run of
  `VK.check` as compiled code (step 3), so it rests on Lean's compiler. The theorem holds for a
  kernel's evaluation of the check as well, which is not done.
- **The loader and the verifier's evaluation** (step 4).
- **The witness an honest prover makes.** A top-level statement says a satisfying vector
  holds each witness, not which program computes it. That the generator in Lean does is
  proved (`holds`); it is not a top-level statement.
- **Extraction.** There is no model of an extractor, its probability of success, or its
  running time.

## Conventions for extending it

- **A circuit proof composes specifications, with no state.** A program's specification is
  `Spec prog φ`: in every environment its log holds in, `φ` holds of its result. Each step of
  a program is `Spec.seq`, whose continuation may assume the step's specification; loops use
  `Spec.foldlM`, `Spec.ofFnM` and `Spec.chainM`. A call's specification (`call_spec`) is its
  template's program's, on the values passed.
- **Completeness is a second proof of the same program, and reuses the first.**
  `Honest prog c pre scope post ps` says: from counters `c`, in any environment that satisfies
  `pre` and is zero on vectors not yet committed, witness generation (`Entry.fillAll`) takes
  exactly the private inputs `ps` and fills in the vectors `prog` commits so that its log
  holds and `post` holds of its result, changing nothing committed
  before and setting only bits the log declares; `scope` says the result reads only vectors
  committed by then. Each primitive has its rule (`commit_honest`, `pushRow_honest`,
  `assertZero_honest`, `call_honest`, `callWhere_honest_given`, ...); an input of a call that the
  prover supplies is `argsGiven_private`, and a chain whose steps need a fact about its state is
  `Honest.chainM_inv`. A commit's rule asks that the word claimed is what its source computes,
  so a wrong source has no proof. Facts about the values a program computes are not proved
  again: `Honest.seqSpec` gives the continuation the step's `Spec`. An assertion's rule
  needs its value zero under `pre`, which is where the statement's relation enters.
- **Widths are types.** Values are `Value w`; programs and proofs never state their widths.
- **A chip is a template.** `Template` is a name and a program of typed inputs (`Wires`); a
  gadget calls it with `call`, so a call's inputs' number and widths hold by construction,
  and the compiler places the call in the chip's region, so no program names a region.
- **Programs carry their invariants.** A `CircuitM` program and a `Template` hold, by
  construction, that their calls take consecutive frames (`framed`) and their committed
  vectors are numbered in order (`numbered`); the primitives prove them, and a program built
  from the primitives and `do` needs no proof.
- **Nothing evaluates a program.** A circuit's handles are `@[irreducible]`, with an `_eq`
  lemma proved in its defining module. Proofs never use `rfl`, `show` or `decide` against a
  circuit's rows or a chip. The one thing read off a circuit by `rfl` is its number of public
  words, where `decodes` begins.
- **A specification's hypotheses are about how a call is built, never about witness values.**
  Each hypothesis is an obligation every caller meets when it builds the call: a length, a
  width, how a message is laid out. The prover chooses the witness, so a hypothesis on a value
  it chooses could never be met by the circuit's soundness theorem; one found while proving
  soundness is a missing constraint, and the fix is the constraint. (`Honest`'s `pre` is
  completeness's, where the prover is honest: it may speak of values.)
- **Specifications are in bytes.** A specification states its hashes and values on bytes, as
  the protocol does. A circuit's specifications are stated on words, and lemmas in
  `Epoch/Proofs/Spec` carry them to bytes, once: `digest_keyWords` and `keyWords_digest` for a
  32-byte value and its words.

## Known costs of extending it

- **What the compiler does not check.** A circuit that means less than was intended still
  compiles: nothing checks, for example, that every public word is read. Such a circuit is
  sound for what it says, but may not prove what was meant.
- **Two proofs per gadget.** A gadget has a `Spec` and an `Honest` proof. The second is mostly
  scope bookkeeping (`Wires.Below`), which the `scope` tactic discharges where a hypothesis
  puts the value in scope.

Of the export, which no theorem is about:

- **A caller's values from a call are one block.** The reference's generator returns the first
  bits of a chip's output to consecutive columns of its caller. So the vectors a caller stores
  from one call must be next to each other in its columns, and every caller of a chip stores
  the same leading bits. `and`, `wrappingAdd` and `swap` store a call's value where they use it,
  which can put other vectors between: store a call's results first (`own`), then use them. The
  exporter refuses a program that does otherwise, after it compiles. The reference's builder
  takes the block when it writes the call; this one could. A call's result need not be stored
  to be another call's argument: an argument that reads one frame and no constant is passed
  straight from the call that made it, as the reference's builder passes one (`export-bench
  chain DIR 10` stores none of its chained outputs). `route` stores what its network's chip
  returns by choice.
- **A call's argument reads one frame.** It is the caller's own values, or one earlier call's
  with no constant: the reference's argument spans say no more.
- **Two things the reference's builder does for speed are not done.** It packs copies narrower
  than a word, from different places, into one check of 64 lanes; here each is a check of its
  own. And its generator can fill many frames of a chip at once, for which the exporter does
  not write the steps. Neither is ruled out by the files' format.
- **The reference prover takes no circuit with more copy checks than packets**, in powers of
  two, nor one of fewer than 4,096 checks. The exporter refuses the first when it writes for
  the prover. A circuit of few calls of large chips does not reach 4,096: 19 of the chains'
  signatures, or a Merkle path of depth 187, are the fewest it takes.
- **The exporter's time grows faster than the circuit**, as the compiler's does: seconds at the
  transaction's size, and not made to scale past it. Code written inline, not as chip calls,
  grows faster still, in time and memory: a chain of 100 compressions inline takes 12 s and a
  73 MB key, where 933 as chip calls take 4 s and 1 MB. Use chips.
- **A large chip makes a large key.** A chip's rows are in the key once, however many calls it
  has, so a chip that is called once costs its whole size. The signature's routing network is
  one chip for each network: for two layers of 128 items of five values, about 12 MB of key and
  0.45 ms of verifying time, in all about 13.8 MB of key for a transaction of 16 actions,
  against 2.3 MB with a chip for each switch, at the same proving time. One chip per network is
  kept because it is the layout that fits a prover sized to the circuit (2^18 words for 16
  actions); the reference's is fixed at 2^21, where either fits. A chip for each column of the
  network, or a key format that writes repeated rows once, would make it smaller.

## Outside the chain

- **Witness generation for the export** is the exporter's (`Epoch/Check/Witness.lean`), which
  evaluates the log in order. It is not the object completeness is proved of (CI compares the
  two on the check circuits), is not constant-time and does not zeroise; a witness program
  with those properties, proved to compute a satisfying witness, is planned.
- **The Rust kernels** that read the export are in `epoch-joinsplit`, outside this repository.
