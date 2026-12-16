# What the circuit proofs establish, and what they rely on

The goal: if a verifier accepts a proof for a statement, the statement's specification holds. This
note sets out the chain from an accepted proof to the specification: which links are proved in
Lean, which are checked by compiled code, and which do not exist yet.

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
   specification's root on that input. It also checks that the same witness satisfies `C` on no
   public input with one word changed, in its lowest or highest bit
   (`checkRejectsChangedPublic`): every public word is bound to the witness, and its high bits
   are pinned. `lake exe check-transaction` does the same for the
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
- The references the test vectors come from: BLAKE3's published inputs with the `blake3` crate's
  outputs, and the independent implementation of the tree the tree vector's root was computed
  with.
- The CI workflow and the actions it pins: `lean-action` and the `axiom-audit` tool, which
  checks that every theorem uses only the standard axioms.
- `lake comparator`, which ships with Lean, for the top-level theorems being the statements in
  `Statements.lean`: it checks that `Epoch.Theorems` proves each with exactly that statement, using
  only the standard axioms, and replays them through Lean's kernel and the independent checkers
  bundled with Lean, in a sandbox.

## What the proofs do not cover yet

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
  width, and its `TypedChip` checks it once with `decide +kernel`. A gadget calls it with
  `callTyped`, passing values typed by the segments and getting typed outputs back, so a call's
  inputs' number and widths hold by construction; assembly places the call in the chip's region,
  so no program names a region.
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
- **A chip's theorem comes from its program's.** `ChipSpec.holds` gives a well-formed chip's
  program specification whenever its constraints hold, and `Input.word`, `Input.bit`,
  `words_of_inputs` and `Output.word` read its named inputs and outputs as the chip's vectors.
- **One kernel check per chip.** A chip's well-formedness, widths and interface are checked
  together, in one `decide +kernel` in its `TypedChip`, so the kernel builds the chip once
  (`Gadgets.Blake3.compression`). Well-formedness covers what soundness and completeness rely on:
  expressions and witness sources read only earlier positions, input and output names are
  distinct, inputs are distinct plain vectors, and every expression and constraint reads only
  bits below the widths of what it reads (`Chip.WidthsFit`, which finds each position's width in
  a map keyed by binary digits, so its steps grow near the chip's size). The compression chip's
  check takes about 18 s, most of it the width check; it took about 6 s before that check.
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
- **A specification's hypotheses are about how a call is built, never about witness values.** Each
  hypothesis is an obligation every caller meets when it builds the call: a length, a width, how
  a message is laid out (`hash_spec`'s `length ≤ 1024`, `keyedHash_spec`'s message length). The
  prover chooses the witness, so a hypothesis on a value it chooses could never be met by the
  circuit's soundness theorem; one found while proving soundness is a missing constraint, and
  the fix is the constraint. A gadget's doc comment names any hypothesis that is not plainly of
  this kind.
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
