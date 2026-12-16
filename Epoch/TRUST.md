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
   - **Lowering** (`Epoch/Proofs/Arithmetization`). Chip and circuit programs share one
     program logic (`Program.lean`: `Logic.Spec`, proved by walking a program one step per
     line). Chip vectors and circuit values carry their width in their type, so programs
     and proofs never state the widths of vectors or values. `Circuit.lower_sound`
     holds for every circuit: if `C` is satisfied, every invocation's chip constraints hold on
     its vectors, every copy constraint holds, and each public word's bits above its value's
     width are zero (`Circuit.publicInput_canonical`). `lower_sound` does the same for every
     chip, and the specifications of the circuit builder's operations say what the copy
     constraints mean: through a chip's interface (`callTyped_spec`), each call's input
     vectors equal the values passed, one segment of the interface at a time, and its outputs
     are the invocation's; and each public output is its value.
   - **Gadgets** (`Epoch/Proofs/Gadgets`). The chip builder produces each chip's IR from its
     program, and the chip's proof is about that program; a `TypedChip` holds the kernel's check,
     once per chip, that it is well formed, that its vectors are at most 64 bits, and that its
     interface is as calls bind it. The BLAKE3 gadgets' specifications
     (`compress_spec`, `hash_spec`, `merkleNode_spec`, and `merkleRoot_spec`, stated against
     the transaction statement's `merkleRoot`) build on the chip's.
   - **Circuits** (`Epoch/Proofs/Examples`). A circuit's proof composes its program's
     specification from the gadgets', and reads it as the statement's specification.

   For the Merkle path, `Examples.MerklePath.sound` is `Reduction.Sound` (`Epoch/R1CS.lean`), for
   every depth and every `C` the circuit lowers to (CI checks that it lowers at depths 32, 5 and
   1; at depth 0 it does not), and
   `encodePublic_rootOf` says each public input `C` accepts is the encoding of the root it
   states, by the round trip proved once for every circuit whose public values are words of
   one width (`Circuit.encodeWords_decodeWords`). No proof evaluates a circuit, so their
   cost does not grow with the number of invocations. The kernel does evaluate each chip once, to
   check it is well formed and its interface is as calls bind it, so that cost grows with the
   chip's size; chips are fixed size. All of this is kernel-checked and uses only the standard
   axioms.
3. **The circuit is satisfiable (checked by compiled code).** `lake exe check-merkle-path`
   lowers the circuit and checks that `C` exists and that its chips' rows fit them, and that the
   circuit has a nested description (`Arithmetization.describe`; see step 4). For the
   tree test vector's leaf and path, it generates a witness in Lean
   (`Arithmetization.Witness.generate`) and checks that it satisfies `C`, as `System.check`
   (`Epoch/R1CS.lean`) decides, on the public input of the specification's root. CI runs this
   check at depths 32, 5 and 1. At those depths it shows `C` is satisfiable, so step 2 is not
   vacuous there, and that the circuit computes the specification's root on that input. Witness
   generation is not part of soundness: step 2 holds for every witness.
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
- Lean's compiler and runtime, and the check program, for step 3 and for the specification's
  test vectors, which are `#guard`s run by compiled evaluation. Once the chip system is exported
  (step 4), also for the exported system being the `C` of step 2: the theorems are about the
  system Lean's definition of lowering gives, and the export would come from running that
  definition compiled.
- The references the test vectors come from: BLAKE3's published inputs with the `blake3` crate's
  outputs, and the independent implementation of the tree the tree vector's root was computed
  with.
- The CI workflow and the actions it pins: `lean-action` and the `axiom-audit` tool, which
  checks that every theorem uses only the standard axioms.

## What the proofs do not cover yet

- **Pieces of the transaction, not the transaction.** The Merkle path system is a slice for
  testing the method, not literally part of the transaction circuit. The transaction requires
  the root to equal the anchor only when the value is nonzero, which needs a conditional check
  built from gates. Placing the Merkle path inside a larger circuit is covered: its
  specification holds in every circuit its program grows into (`Logic.Spec`). What is
  missing is the transaction's program and its other chips.
- **The public input layout.** The Merkle path system takes the root's 32 bytes as their eight
  little-endian 32-bit words, each in the low half of a 64-bit public word. This is the slice's
  own layout, defined from the root's bytes, not the specification's encoding of the
  transaction's public input. The system pins the high halves to zero, so each root has one
  public input. The transaction's public input mixes widths, so it needs a round trip like
  `Circuit.encodeWords_decodeWords` for values of several widths.
- **Circuit operations the transaction needs.** The circuit builder has only what the
  Merkle path uses: private inputs, calls and public outputs. The transaction also needs public
  inputs, the XOR of values, slices and concatenations of values, and assertions that a value is
  zero or that two are equal; each needs its operation, its place in `finish` and the lowering,
  and its specification. Its chips (value checks, and the control, lane and link chips of spend
  authority) need further chip operations, such as a slice of a vector and an equality that
  holds only where a mask is set.
- **Hashes of bytes.** `hash_spec` says a hash of up to one chunk, the empty message included,
  is BLAKE3's `hashWords` of the message's words, and `keyedHash` of bytes is `hashWords` of
  their little-endian words, the last zero-padded. `hashWords`, like the circuit, reads each
  block's 16 words whatever the length says, so hashing bytes needs exactly those words: one per
  4 bytes, no more, and for a length that is not a multiple of 4, such as the transaction's
  43-byte message, the unused bytes of the last word constrained to zero. No gadget constrains
  them yet.
- **Extraction.** `Reduction.Sound.decode_extracted` and `badEvent_imp` are one-line
  logical steps: there is no model of an extractor, its probability of success, or its running
  time.

## Conventions for extending it

- **A proof walks its program.** `Logic.Spec.intro`, then one `Logic.step` (`ChipSpec.step` for
  a chip) per part of the program that has a specification, then `Logic.done` or `Logic.last`. The
  end receives every step's fact in program order (`intro_facts` names them, beta-reduced), so
  adding a line to a program adds one step and one name to its proof. Loops use `Logic.foldlM`
  and `Logic.ofFnM`, whose invariant `I i` holds before step `i`, so a loop can add to the
  circuit as it goes: a per-Action loop that publishes 16 words takes
  `I i = Frame (P ++ replicate (16 * i) 32)`. A program ending `let x ← m; pure x` is
  elaborated as `m`, so its proof ends with `Logic.last` on `m`.
- **Widths are types.** Chip vectors are `Vec w` and circuit values are `Value w`; programs
  and proofs never state their widths.
- **A chip is called by its `TypedChip`.** Each chip states its `Interface` in segments of one
  width, and its `TypedChip` checks it once with `decide +kernel`. A gadget calls it with
  `callTyped`, which finds the chip's region or adds it, passing values typed by the segments and
  getting typed outputs back, so a call's region exists and its inputs' number and widths hold by
  construction; no program names a region. Its call's specification reads each segment with
  `wordsOf_of_inputs`, `wordOf_of_input` or `bit_of_input`, and its outputs with `wordsOf_outputs`,
  and applies the chip's theorem.
- **A gadget that calls chips is a composite chip.** It runs its body under `composite name`, which
  records the calls and public outputs the body made, so the circuit can be described one composite
  at a time; its specification is its body's (`composite_spec`). A circuit's program is its root
  composite. The description gives a definition per name and shape: runs of one name whose copy
  constraints differ beyond their invocations, outside values and constants (as when a private input
  lives in one run's call and reaches the next by a copy constraint) get a definition each, and a
  constant that differs between runs of one definition becomes an argument of its calls. A name only
  groups runs, so a wrong one costs definitions, never soundness, and a composite with parameters
  needs none in its name: runs that differ in shape get definitions of their own. Composites
  return values, and only the root publishes, so every chip keeps its frame's public widths.
- **Gadgets share one frame.** A gadget's specification asks of the circuit a `Frame`: the public
  values have widths `P`. Its calls find their own regions, so gadgets of different chips compose
  with no conversion. The circuit builder's operations are stated the same way: `privateInputs_spec`
  keeps the frame, and `publicOutput_spec` extends `P` by its values' widths, so a circuit's proof
  chains them like gadgets.
- **Public values are typed.** `publicOutput` returns a `PublicValue w` per value, and its
  specification says their words are the values' (`publicWordsOf`), so a circuit states its
  public values as words, not as bits at positions.
- **A chip's theorem comes from its program's.** `ChipSpec.holds` gives a well-formed chip's
  program specification whenever its constraints hold, and `Input.word`, `Input.bit`,
  `words_of_inputs` and `Output.word` read its named inputs and outputs as the chip's vectors.
- **One kernel check per chip.** A chip's well-formedness, widths and interface are checked
  together, in one `decide +kernel` in its `TypedChip`, so the kernel builds the chip once
  (`Gadgets.Blake3.compression`).
- **Nothing evaluates a program.** Chips, a circuit's built state and its handles are
  `@[irreducible]`, each with an `_eq` lemma proved in its defining module. Proofs never use
  `rfl`, `show` or `decide` against them; the kernel evaluates each chip only for its
  well-formedness and interface checks. The kernel ignores `@[irreducible]`, so a proof must
  not leave it to decide that two forms of a chip's vector name are equal: the interface readers
  give each name exactly as the chip's theorem states it (`ids k`, not `(Vector.ofFn ids)[k]`).
- **Rule out by construction what can be; lowering checks the rest.** Programs built with the
  builder's operations cannot write what no circuit means where a type can say so: a call's region
  exists and its inputs and interface are its chip's (`TypedChip`, `callTyped`), every chip vector
  is at most 64 bits (`TypedChip`), and a hash is at most one chunk (`hash`'s length bound). A
  program that writes the builder's state directly, or calls `Internal.callRegion`, is outside
  them, and lowering checks the first two again, since a `Circuit` is data. What the types do not
  rule out, lowering rejects (`Circuit.errors`), with a test in `Epoch/Tests/LoweringChecks.lean`:
  every value in a copy constraint fits, at most 64 bits, which also bounds each public value, its
  constant below `2 ^ width`, and each placement inside its width and inside its source, which
  exists; and every private input lives in a call input. Only lowering checks these, so a proved
  circuit must also be shown to lower, as its soundness theorem assumes and CI checks. A new
  operation states what it needs in its types where it can, and otherwise adds its rule here, with
  its test. And a specification's hypotheses should exclude only what no caller needs: `hash_spec`
  once assumed a non-empty message, which hid that the gadget hashed the empty one wrongly.
- **Public inputs are decoded generically.** A circuit whose public values are words of one
  width uses `encodeWords` and `decodeWords`, and `Circuit.encodeWords_decodeWords` proves its
  round trip.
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

- **Witness generation** (`Arithmetization.Witness`) affects only completeness: it is not
  proved, and soundness holds for every witness. Each chip's witness sources say how to compute
  its committed vectors; they are not constraints.
- **Completeness** is proved for chips, not yet for circuits. A chip built with the builder's
  operations holds exactly when each committed vector holds what its witness source computes from
  the vectors before it and its assertions hold (`CompleteSpec.holds_iff`): each operation that
  commits a vector adds the rows that pin it to its source and no more, and the builder lists the
  rest as assertions. The compression chip, which asserts nothing, holds exactly when it computes
  (`compressionChip_holds_iff`). Such an assignment exists for any inputs: well-formedness checks
  that each witness source reads only positions before its vector, so computing them in order, as
  witness generation does, gives one (`Chip.computes_compute`). That it is the only one is not
  proved, since a vector's bits above its width are free. For a circuit, the Merkle path reduction's
  witness encoding is still a placeholder, and the test vector shows only that one witness satisfies
  the system.
