// Hash-based shielded transaction statement.
// Build: typst compile main.typ   (or open in VS Code with Tinymist for live preview)

#import "notation.typ": *

// ---------- Document setup ----------
#set document(title: "Hash-based shielded transaction statement")
#set page(paper: "us-letter", margin: 1in, numbering: "1")
#set text(font: "New Computer Modern", size: 11pt)
#set par(justify: true)
#set heading(numbering: "1.1", supplement: [Section])
#show heading.where(level: 1): set block(above: 2em, below: 1em)
#show link: set text(fill: blue)

// A table in the house style: rules above and below, bold header.
// Cells are not justified. A table stays on one page unless `breakable` is set.
#let tbl(columns: (), align: left, header: (), breakable: false, ..body) = block(breakable: breakable, {
  set par(justify: false)
  set table.cell(breakable: false)
  table(
    columns: columns,
    align: align,
    stroke: none,
    inset: (x: 6pt, y: 4pt),
    table.hline(),
    table.header(..header.map(strong)),
    table.hline(stroke: 0.5pt),
    ..body,
    table.hline(),
  )
})

#align(center)[
  #text(17pt, weight: "bold")[Hash-based shielded transaction statement] \
  #v(0.3em)
  #text(11pt)[Version 0 (draft)]
]

#outline(depth: 2)

= Introduction <sec:intro>

This document specifies the statement proved by a hash-based shielded transaction. BLAKE3 @BLAKE3 is the only cryptographic primitive. The statement is independent of the proof system; @sec:prelim and @sec:claims state what it requires of one. The spend authorization signature it verifies is specified separately @SigSpec.

The statement belongs to a new shielded pool, called _the pool_ below. One proof covers a transaction's whole bundle in the pool, as for an Ironwood bundle @ZIP229: $N$ Actions, one spend authorization signature, and one balance relation. Each Action spends one note and creates one note.

*Relation to Ironwood.* In Ironwood @ZcashSpec @ZIP229 the Action circuit covers one Action at a time, with nothing relating two Actions. Three elliptic-curve mechanisms outside the proof complete the protocol: (1) each Action carries a spend authorization signature, `spendAuthSig`, under a rerandomized key $sans("rk")$; (2) the binding signature, `bindingSig`, shows that the additively homomorphic value commitments $sans("cv")$ sum to the value balance; (3) both kinds of signature sign the sighash, which binds the Actions to the transaction. A hash-based key cannot be rerandomized and a hash commitment is not homomorphic, so this statement moves all three mechanisms into the proof. It verifies one hash-based signature on the sighash, which becomes a public input, and checks the balance as an integer sum. The relations for each Action keep Orchard's structure, with BLAKE3 in place of curve operations. @app:changes lists every change from Ironwood with its reason.

*Roles.* The _signer_ holds the spending key $sk$. The _prover_ holds the full viewing key $(ak, nk)$, the notes and their Merkle paths. The two may be one entity. The prover builds the transaction, which fixes its sighash. The signer checks it and signs the sighash (@sec:signing). The prover then proves, with the signature as a private input. _Validators_ verify the proof and apply the consensus rules (@sec:consensus).

*Out of scope.* Note encryption, which happens outside the proof as in Ironwood; the transaction format, including the byte encoding of the sighash (@sec:sighash); the proof system, including the encoding of a proof and the proof system's parameters for each $N$; existing Orchard and Ironwood notes; threshold signing.

*Conventions.* The key words MUST, MUST NOT, SHOULD and MAY are to be interpreted as described in @RFC2119.

= Definitions <sec:definitions>

== Notation <sec:notation>

- $BB^b$ is the set of byte strings of length $b$. $cat$ is concatenation.
- Integers are little-endian. For an integer $0 <= x < 2^(8b)$, $LE_b (x)$ is its $b$-byte encoding.
- Bit $i$ of a byte string is bit $i mod 8$, least significant first, of byte $floor(i\/8)$. Bit $i$ of an integer $x$ is $floor(x \/ 2^i) mod 2$.
- The superscripts old and new mark the note an Action spends and the note it creates.

== Domain-separated hash <sec:hash>

For a domain name $D$, an ASCII string, the domain key is
$ K_D = "BLAKE3"(mono("pqzcash.v0.") cat D) in BB^32 $
with BLAKE3 in its default mode and a 32-byte output. Its input is the 11 ASCII bytes `pqzcash.v0.` followed by the ASCII bytes of $D$, with no length prefix or terminator. The domain-separated hash is
$ Hd("D")(m) = Bk(K_D, m), $
where $Bk(K, m)$ is the `keyed_hash` mode of @BLAKE3 with a 32-byte key and a 32-byte output.

A _compression_ is one evaluation of the BLAKE3 compression function, the unit in which hashing work is counted below.

The domains are `nk`, `ivk`, `apk`, `cm`, and `node.0` to `node.31`, and `sig.seed`, `sig.prf` and `sig.pkseed`, which the signature's key generation uses @SigSpec.
No domain key $K_D$ ends in two zero bytes, and a domain added later MUST NOT either. Every key of the signature's tweakable hash ends in two zero bytes @SigSpec[Section 4], so no tweakable-hash key equals a domain key, even though the prover chooses the public seed in it freely: $ak$ is a private input.

== Keys and addresses <sec:keys>

#tbl(
  columns: (auto, auto, auto, 1fr, auto),
  header: ([Key], [Name], [Bytes], [Definition], [Held by]),
  [$sk$], [Spending key], [32], [Random], [Signer],
  [$ak$], [Spend validating key], [32], [$KeyGen(sk)$ (@sec:sig)], [Signer, prover],
  [$nk$], [Nullifier deriving key], [32], [$Hd("nk")(sk)$], [Signer, prover],
)

$ak$ is the public key of the spend authorization signature. It never appears on chain.
The full viewing key is $(ak, nk)$.
The incoming viewing key $ivk$ is derived from $ak$ and $nk$ (@sec:st-ivk).

An address consists of a diversifier $d in BB^11$, a paying key $apk in BB^32$ derived from $ivk$ and $d$ (@sec:st-address), and a transmission key. The paying key determines who can spend a note sent to the address. Notes are encrypted to the transmission key. Note encryption is out of scope, and the statement does not constrain the transmission key.

== Spend authorization signature <sec:sig>

The signature scheme is specified in @SigSpec, version 0. The statement uses its three functions:

#tbl(
  columns: (auto, 1fr),
  header: ([Function], [Use]),
  [$KeyGen(sk) -> ak$], [Derives the spend validating key. $ak$ is 32 bytes.],
  [$Sign(sk, m) -> sigma$], [Signs a sighash (@sec:signing). $sigma$ is 4,696 bytes. At most $2^20$ signatures per key.],
  [$Verify(ak, m, sigma)$], [Checked inside the proof (@sec:st-auth). It takes 324 compressions.],
)

The sizes, the cap and the cost of $Verify$ are those of version 0 of @SigSpec.

A signer MUST meet the signing requirements of @SigSpec[Section 8], including counting its signatures.

== Notes <sec:notes>

A note is $(apk, v, rho, rcm)$:
- $apk$ is the paying key of the recipient's address (@sec:keys).
- $v$ is the value, an integer in $[0, 2^64)$.
- $rho in BB^32$ is the nullifier $nf_i$ published by the Action that created this note, which is the nullifier of the note that Action spends (@sec:st-new). It is fixed when the note is created.
- $rcm in BB^32$ is the commitment trapdoor. The sender MUST choose it uniformly at random, independently for each note.

A note has a commitment $cm$ (@sec:st-spent, @sec:st-new) and, given its owner's $nk$, a nullifier $nf$ (@sec:st-nullifier).

== Note commitment tree <sec:tree>

Note commitments are the leaves of a binary Merkle tree of depth 32, filled left to right. The tree holds at most $2^32$ commitments and is empty when the pool activates.
A node at height $l + 1$, with leaves at height 0, is
$ "node"_(l+1) = sans("H")_(mono("node.") l)("left" cat "right"), quad 0 <= l < 32. $
Heights count up from the leaves; the Zcash protocol specification @ZcashSpec numbers layers down from the root.
The domain name for height $l$ is the string `node.` followed by $l$ in decimal digits, for example `node.7` and `node.31`.
An unfilled leaf is $E_0 = mono("0x00")^32$, and an unfilled node at height $l + 1$ is $E_(l+1) = sans("H")_(mono("node.") l)(E_l cat E_l)$. The root of a partly filled tree is computed with every unfilled node at height $l$ equal to $E_l$, so the root of the empty tree is $E_32$. An anchor is the root of the tree at a block boundary.

$MerkleRoot(c, pos, sib)$ is $x_32$, where $x_0 = c$ and
$ x_(l+1) = cases(
  sans("H")_(mono("node.") l)(x_l cat sib_l) & "if bit" l "of" pos "is 0,",
  sans("H")_(mono("node.") l)(sib_l cat x_l) & "if it is 1."
) $

= The statement <sec:statement>

This section specifies the statement in full. @sec:prelim lists its values and the encoding of its public inputs. @sec:st-ivk to @sec:st-value give the relations, and @sec:st-dummy states how unused Actions are filled. What validators do with the public inputs is in @sec:consensus.

== Values <sec:prelim>

A statement has $N$ Actions, with $N in {2, 4, 8, 16}$. $N$ is public, and each $N$ is a distinct statement. A transaction pads with dummy Actions (@sec:st-dummy) to the least allowed $N$ that is at least the number of Actions it needs.
The index $i < N$ ranges over Actions, and is omitted where one Action is meant.

The table lists every value in the statement.
A public input is known to validators. A private input is part of the witness. A derived value is defined by a relation.

#tbl(
  columns: (auto, auto, auto, 1fr),
  header: ([Value], [Size], [One per], [Meaning]),
  table.cell(colspan: 4)[_Public inputs_],
  $sighash$, [32 bytes], [Transaction], [Transaction digest (@sec:sighash)],
  $anchor$, [32 bytes], [Transaction], [A root of the note commitment tree (@sec:tree)],
  [$enS$, $enO$], [1 bit each], [Transaction], [Whether spends and outputs of non-zero value are allowed],
  $vbal$, [64 bits], [Transaction], [Net value leaving the pool. A signed integer in $[-2^63, 2^63)$, two's complement],
  $nf$, [32 bytes], [Action], [Nullifier of the spent note],
  $cm^new$, [32 bytes], [Action], [Commitment of the new note],
  table.hline(stroke: 0.5pt),
  table.cell(colspan: 4)[_Private inputs_],
  $ak$, [32 bytes], [Transaction], [The key that owns every spent note (@sec:keys)],
  $nk$, [32 bytes], [Transaction], [Nullifier deriving key of every spent note (@sec:keys)],
  $sigma$, [4,696 bytes], [Transaction], [Signature by $ak$ (@sec:sig)],
  $d$, [11 bytes], [Action], [Diversifier of the spent note's address],
  $v^old$, [64 bits], [Action], [Value of the spent note],
  [$rho^old$, $rcm^old$], [32 bytes each], [Action], [The other fields of the spent note (@sec:notes)],
  $pos$, [32 bits], [Action], [Position of the spent note in the tree],
  $sib_0, dots, sib_31$, [32 bytes each], [Action], [Its Merkle path],
  $apk^new$, [32 bytes], [Action], [Paying key of the new note's recipient],
  $v^new$, [64 bits], [Action], [Value of the new note],
  $rcm^new$, [32 bytes], [Action], [Commitment trapdoor of the new note],
  table.hline(stroke: 0.5pt),
  table.cell(colspan: 4)[_Derived values_],
  $ivk$, [32 bytes], [Transaction], [Incoming viewing key (@sec:st-ivk)],
  $apk^old$, [32 bytes], [Action], [Paying key of the spent note (@sec:st-address)],
  $cm^old$, [32 bytes], [Action], [Commitment of the spent note (@sec:st-spent)],
)

*Public input encoding.* The public inputs of a statement with $N$ Actions form one byte string of $80 + 64 N$ bytes, the concatenation of these fields in order:

#tbl(
  columns: (auto, auto, 1fr),
  align: (right, right, left),
  header: ([Offset], [Bytes], [Field]),
  [0], [32], $sighash$,
  [32], [32], $anchor$,
  [64], [8], [$LE_8(vbal mod 2^64)$],
  [72], [8], [$LE_8(enS + 2 dot enO)$],
  [$80 + 64 i$], [32], [$nf_i$, for each Action $i$ in order],
  [$112 + 64 i$], [32], [$cm^new_i$],
)

Its bits are numbered as in @sec:notation: $enS$ is bit 576 and $enO$ is bit 577, and bits 578 to 639 are zero. $N$ is not part of the string. The proving system MUST bind a proof to both $N$ and this string.

*The relation.* A public input string of the length above, with bits 578 to 639 zero, and a witness satisfy the statement with $N$ Actions if and only if, with $vbal$ the two's-complement integer encoded at offset 64, $ivk$ as in @sec:st-ivk and the other derived values as defined below:
- the relations of @sec:st-auth and @sec:st-value hold; and
- for every Action $i < N$, the relations of @sec:st-address, @sec:st-spent, @sec:st-merkle, @sec:st-nullifier, @sec:st-new and @sec:st-flags hold.

== Incoming viewing key integrity <sec:st-ivk>

The incoming viewing key is derived once per transaction from its keys:
$ ivk = Hd("ivk")(ak cat nk). $
The domain `ivk` identifies the signature scheme and parameters of @sec:sig. A statement with another scheme or other parameters MUST derive $ivk$ under another domain, so that a note owned under one scheme cannot be spent through a statement for another.

== Diversified address integrity <sec:st-address>

The spent note's paying key is derived from $ivk$ and the diversifier:
$ apk^old = Hd("apk")(ivk cat d). $

== Old note commitment integrity <sec:st-spent>

The spent note's commitment is
$ cm^old = Hd("cm")(apk^old cat LE_8(v^old) cat rho^old cat rcm^old). $

== Merkle path validity <sec:st-merkle>

If the spent note's value is non-zero, its commitment is in the tree with root $anchor$:
$ v^old = 0 quad "or" quad MerkleRoot(cm^old, pos, sib) = anchor, $
with $MerkleRoot$ as in @sec:tree.

== Nullifier integrity <sec:st-nullifier>

The public nullifier is the spent note's commitment hashed under its nullifier deriving key as the BLAKE3 key:
$ nf = Bk(nk, cm^old). $
$nk$ is a private input, so a prover can choose it to equal a domain key or a key of the signature's tweakable hash. No property below depends on $nk$ differing from those keys.

== New note commitment integrity <sec:st-new>

The public commitment is the commitment of the new note, whose $rho$ is this Action's nullifier:
$ cm^new = Hd("cm")(apk^new cat LE_8(v^new) cat nf cat rcm^new). $

== Enable spend and output flags <sec:st-flags>

Spends and outputs of non-zero value can be disabled for the whole transaction:
$ v^old = 0 quad "or" quad enS = 1, wide v^new = 0 quad "or" quad enO = 1. $

== Spend authority <sec:st-auth>

The key that owns every spent note signed the sighash:
$Verify(ak, sighash, sigma)$ accepts, with $Verify$ as in @sec:sig. The same $ak$ enters $ivk$ (@sec:st-ivk) and so the paying key of every spent note, so one signature authorizes every spend.

== Value balance <sec:st-value>

The values of all Actions balance against the public value balance. Over the integers, with no wraparound,
$ sum_(i=0)^(N-1) v^old_i - sum_(i=0)^(N-1) v^new_i = vbal. $
A positive value balance is value leaving the pool for the transparent transaction value pool, from which the fee is paid @ZcashSpec.

== Dummy Actions <sec:st-dummy>

This section adds no relation. It states how a prover fills Actions it does not need.

- A *dummy spend* has $v^old = 0$, any diversifier $d$, and $rho^old$ and $rcm^old$ that the prover MUST choose uniformly at random and keep secret. By @sec:st-merkle its commitment need not be in the tree, so its $pos$ and $sib$ are unconstrained. Every other relation applies: the spent note's paying key is derived from the transaction's $ivk$, and the dummy spend publishes a nullifier.
- A *dummy output* has $v^new = 0$, any paying key, and $rcm^new$ chosen as for any note (@sec:notes). Its note-encryption data MUST be indistinguishable from that of any other output.
- A transaction that spends no note still has a key and a signature. It MAY use the key generated from $sk = mono("0x00")^32$, so that no user key is needed. Its $sk$ is public, so its signatures protect nothing and the cap of @sec:sig does not apply to it. The resulting constants are
  $ak = mono("3927cce7b902ab27abef75e86af8e6baf1d920c380c0258ddcf187a740915bf0")$ and
  $nk = mono("1981d45df8dcb112b50b6cdaecf13c833224611d5de1e7df14243d9182d911fa")$, in hexadecimal. Anyone can spend a note whose paying key is derived from this key, so a wallet MUST NOT create such a note with non-zero value.

= Signing <sec:signing>

This section states what is signed and what a signer MUST check first.

== Sighash <sec:sighash>

The sighash is the signature digest of the transaction: a hash of its effecting data, the fields that determine what the transaction does. Its byte encoding belongs to the transaction format, which is out of scope. That encoding MUST make the sighash a collision-resistant function of at least:

- $N$ and, for every Action in order, $nf_i$, $cm^new_i$ and all note-encryption data of the output;
- $enS$, $enO$ and $vbal$;
- every header field, as in the header digest of @ZIP244;
- the effecting data of every other pool and of the transparent part, including the value and script of every transparent output that a transparent input spends, as in the signature digest of @ZIP244.

It MUST NOT depend on the proof or the anchor, as in Ironwood @ZIP229. The transaction identifier MUST exclude the same two, so that proving again, including against a newer anchor, changes neither. The authorizing data commitment of @ZIP244 MUST cover the anchor and the proof, as @ZIP229 specifies for Ironwood.

A spending key MUST sign nothing but sighashes.

== Signer checks <sec:signer>

A signature on the sighash authorizes every spend in the transaction.
Before signing, the signer MUST:

+ *Check every spend.* For each Action $i$, obtain the spent note's diversifier $d$ and fields $(v, rho, rcm)$, recompute $apk$, $cm$ and the nullifier with its own $ivk$ and $nk$, and check that the nullifier equals $nf_i$. Let $C$ be the sum of the values.
+ *Check the outputs it relies on.* For each Action $i$ for which it is given an output opening $(apk, v, rcm)$, check that the opening gives $cm^new_i$ with $rho = nf_i$. Let $X$ be the total value of the checked outputs that return to the signer, and $Y$ the total value of the other checked outputs, which go to other recipients. An output _returns_ to the signer if both:
  - $apk = Hd("apk")(ivk cat d)$ for the signer's $ivk$ and a diversifier $d$ the signer knows; and
  - the signer can recover the opening later: either it has checked that the output's ciphertext decrypts to the opening, or it stores the opening.
+ *Obtain the rest of the transaction's effects:* the fee, the value of every transparent input and every transparent output, and the value balance of every other pool. These are what $vbal$ joins outside the pool, possibly together with value from other parties.
+ *Recompute the sighash* from the full effecting data. Parts it has not checked, such as the ciphertexts of outputs for which it has no opening, MAY be given to it as digests of those parts.
+ *Show the user* the net value $C - X$, every checked output to another recipient, $vbal$, and the effects of step 3. By the balance relation, the outputs the signer has not checked hold exactly $C - X - Y - vbal$. If that is not zero, show it as unidentified, or refuse.

= Validation <sec:consensus>

This section states what a validator does with a transaction's public values, outside the proof. A validator MUST reject a transaction for which any check below fails. When a block containing the transaction is accepted, the validator MUST apply every state update below.

A validator keeps four pieces of state for the pool: the note commitment tree, the roots the tree had at each earlier block boundary of the same chain, the nullifier set, and the chain value pool balance, which is the pool's total value.

A transaction either has no bundle in the pool, or has one with $N$ Actions. A transaction with no bundle has no anchor, flags, value balance or proof in the pool, and its value balance is taken as 0. The rest of this section applies to a transaction with a bundle.

#tbl(
  columns: (auto, 1.4fr, 1fr),
  header: ([Value], [Check], [State update]),
  [$N$], [$N in {2, 4, 8, 16}$.], [None.],
  $sighash$, [None. The validator computes it from the transaction as the transaction format defines (@sec:sighash) and uses that value as the public input.], [None.],
  [Proof], [The proof verifies for the statement with $N$ Actions and the public input string of @sec:prelim.], [None.],
  $anchor$, [It equals the root the note commitment tree had at an earlier block boundary of the same chain, or the root $E_32$ of the empty tree (@sec:tree).], [None.],
  $nf_i$, [It is not in the nullifier set, and it does not repeat within the transaction or in another transaction of the block.], [It is added to the nullifier set. This includes the nullifiers of dummy spends.],
  $cm^new_i$, [The block does not take the tree past $2^32$ commitments.], [It is appended to the note commitment tree as the next leaf: transactions in block order, then Actions in order.],
  $vbal$, [It is in $[-sans("MAX_MONEY"), sans("MAX_MONEY")]$, as for the value balance of every shielded pool @ZcashSpec. In a transaction that is not coinbase, the overall balance, with its transparent part and other pools, is non-negative. In a coinbase transaction, $-vbal$ adds to the total output value as for the other shielded pools @ZcashSpec. The chain value pool balance stays non-negative.], [The chain value pool balance decreases by $vbal$.],
  [Flags], [At least one of $enS$ and $enO$ is 1, as in Ironwood @ZIP229. A coinbase transaction has $enS = 0$.], [None.],
)

The rules of the version 6 transaction format that require a transaction to have at least one input and at least one output @ZIP229 count the pool as they count Ironwood: a bundle with $enS = 1$ counts as an input, and one with $enO = 1$ as an output.

How a block commits to the tree's root after its commitments are appended belongs to the block format and is not specified here.

= Security properties <sec:claims>

The statement is intended to give the following properties. None is proved here. Each is stated with what it should rest on.

One assumption recurs. The _key-derivation assumption_: the values $Hd("D")(sk)$ for $D$ in `nk`, `sig.seed`, `sig.prf` and `sig.pkseed` are jointly pseudorandom, so that the signature stays unforgeable for a party that knows $nk$. The secret here is a message under a public key, which is not the standard PRF assumption on keyed BLAKE3. The signature scheme's own assumptions are stated in @SigSpec.

The intended level is 128 bits against classical attacks. Against quantum attacks, properties resting on the signature's 16-byte values give about 64 bits, and those resting on collision resistance of 32-byte hashes about 85 bits (@sec:open).

#tbl(
  columns: (auto, 1fr, 1fr),
  breakable: true,
  header: ([\#], [Property], [Rests on]),
  [1], [*Balance.* No transaction creates value.], [Collision resistance; preimage resistance of $Hd("cm")$ at the unfilled leaf $E_0$; property 3; knowledge soundness of the proof system, with extraction from every proof in the chain; the anchor, nullifier and value balance checks of @sec:consensus.],
  [2], [*Spend authority.* Spending a note requires a signature by its $ak$ on the sighash.], [Property 12; collision resistance of $Hd("ivk")$, $Hd("apk")$, $Hd("cm")$; property 6.],
  [3], [*One nullifier per note.* A commitment determines $(ak, nk)$. Distinct commitments give distinct nullifiers.], [Collision resistance.],
  [4], [*No nullifier front-running.* Nobody without the spending key can publish a note's nullifier, even with the full viewing key.], [Second-preimage and collision resistance of $Bk$, $Hd("cm")$, $Hd("apk")$ and $Hd("ivk")$, because a note of value 0 needs no Merkle path; property 2; property 6.],
  [5], [*Faerie-gold resistance.* No two notes in the tree share a nullifier.], [Uniqueness of nullifiers by consensus, dummy spends included, which makes $rho$ unique; collision resistance of $Hd("cm")$, and of $Bk$ as a function of its key and message.],
  [6], [*Non-malleability.* A proof for one public input string cannot be turned into a proof for another, including one with a different $anchor$, without the witness.], [Simulation extractability of the proof system. Knowledge soundness is not enough.],
  [7], [*Spend unlinkability.* A nullifier is unlinkable to its note without $nk$, including by the note's sender.], [Zero knowledge of the proof system; PRF security of $Bk$ keyed by $nk$.],
  [8], [*Key and signature privacy.* The proof reveals nothing about $ak$ or $sigma$.], [Zero knowledge.],
  [9], [*Commitment hiding.* $cm$ reveals nothing about the note beyond $rho$, which is public as the nullifier of the same Action.], [$rcm$ uniform (@sec:notes); a PRF-type assumption on keyed BLAKE3.],
  [10], [*Paying key unlinkability.* Paying keys for different diversifiers are unlinkable without $ivk$. Whether whole addresses are unlinkable depends on their transmission keys (@sec:open).], [PRF-type assumption on $Hd("apk")$.],
  [11], [*Signer safety.* A signer following @sec:signer gives up at most the $C - X$ it was shown.], [Properties 2 to 6 and 13; collision resistance of $Hd("cm")$ and of the sighash.],
  [12], [*Signature unforgeability.* Without $sk$, nobody can produce a valid signature under $ak$ on a sighash the signer has not signed, even with $nk$, while the key has signed at most $2^20$ times.], [The assumptions stated in @SigSpec; the key-derivation assumption.],
  [13], [*Spendability.* A note its recipient accepted can be spent by the holder of its spending key, while that key has signed fewer than $2^20$ times and the tree has room for the commitments of the spending transaction.], [Properties 4 and 5; completeness of the proof system; the anchor rule of @sec:consensus; a recipient accepting a note only if its paying key is $Hd("apk")(ivk cat d)$ for one of its own $ivk$ and a diversifier $d$ it knows, and the note opens $cm^new_i$ with $rho = nf_i$.],
)

= Status <sec:open>

Version 0 is the statement of @sec:statement as written, with version 0 of the signature scheme @SigSpec. The rows marked as a choice in @app:changes are to be confirmed. Test vectors are to follow.

*Not in version 0.* Each of these would change the statement.

+ A derivation of $rcm$ from a seed, enforced by the statement.
+ A wallet-held proof that notes exist and are unspent. It would replace the membership relation of @sec:st-merkle and change what the nullifier must be.
+ Shared custody of a note, where spending needs approval from several parties. Ironwood keys support it with FROST, and @ZIP2005 recommends moving funds held under FROST keys to a post-quantum protocol with threshold signatures once one exists. One route is a key that is a hash of several signer keys, with the statement verifying one signature per required signer.
+ Spending notes of more than one key in a transaction. The statement would verify one signature per key, each on the sighash and the list of which key spends each Action.

*Open.* The first two may change the statement.

+ The quantum security level: about 64 bits for the signature's 16-byte values, which is NIST category 1 @SigSpec[Section 9], and about 85 bits for collision resistance of the statement's 32-byte hashes.
+ How change addresses get a viewing key separate from that of receiving addresses.
+ Limits on the number of Actions in a block.
+ Note encryption, which determines what the viewing keys can do. Here $(ak, nk)$ and $ivk$ derive paying keys and nullifiers but decrypt nothing (@app:changes). Note encryption must settle: how a recipient detects its notes; whether addresses with different diversifiers are unlinkable; how a sender recovers its outputs; how diversifiers are chosen and how a recipient learns a note's $d$; what replaces the rule that coinbase outputs decrypt under the all-zero outgoing viewing key @ZcashSpec; how a sender knows that an address's transmission key belongs to the holder of its paying key, since an address that pairs another's paying key with an attacker's transmission key lets the attacker read notes their owner never detects; and whether the recipient checks a derivation of $rcm$ from a seed.
+ Derivation of spending keys from a wallet seed, as ZIP 32 does for Ironwood.
+ How a signer learns that an output to another recipient is decryptable by its recipient.
+ The route for existing Orchard and Ironwood funds.
+ The byte encoding of the sighash (@sec:sighash), which validators need and the transaction format defines.

// ---------- Appendix ----------
#counter(heading).update(0)
#set heading(numbering: "A.1", supplement: [Appendix])

= Hash calls <app:hashing>

This appendix is informative. It lists every hash call in the statement. $Verify$ is counted as one row; its calls are listed in @SigSpec[Appendix A].

Every call is a `keyed_hash` call of @BLAKE3 on a message of 1 to 1,024 bytes, which is a single chunk. A message of $b$ bytes is $ceil(b \/ 64)$ blocks, and each block is one compression.

#tbl(
  columns: (auto, auto, 1fr, auto, auto, auto, auto),
  align: (left, left, left, right, right, right, right),
  header: ([Call], [Key], [Message], [Bytes], [Blocks], [Calls], [Count]),
  table.cell(colspan: 7)[_Per transaction_],
  [$ivk$], [$K_mono("ivk")$], [$ak cat nk$], [64], [1], [1], [1],
  [$Verify$], [Tweakable-hash keys], [@SigSpec[Appendix A]], [], [], [], [324],
  [*Per transaction*], [], [], [], [], [], [*325*],
  table.hline(stroke: 0.5pt),
  table.cell(colspan: 7)[_Per Action_],
  [$apk^old$], [$K_mono("apk")$], [$ivk cat d$], [43], [1], [1], [1],
  [$cm^old$], [$K_mono("cm")$], [$apk^old cat LE_8(v^old) cat rho^old cat rcm^old$], [104], [2], [1], [2],
  [$nf$], [$nk$], [$cm^old$], [32], [1], [1], [1],
  [Tree node, height $l$], [$K_(mono("node.") l)$], [left $cat$ right], [64], [1], [32], [32],
  [$cm^new$], [$K_mono("cm")$], [$apk^new cat LE_8(v^new) cat nf cat rcm^new$], [104], [2], [1], [2],
  [*Per Action*], [], [], [], [], [], [*38*],
)

Evaluating the relations of a statement with $N$ Actions takes $38 N + 325$ compressions: 401 for $N = 2$, 477 for $N = 4$, 629 for $N = 8$ and 933 for $N = 16$.

= Changes from Ironwood <app:changes>

This appendix is informative. It lists what the statement changes from Ironwood (@sec:intro). Anything not listed is carried over. Each change is either forced by leaving elliptic curves or a choice.

#tbl(
  columns: (34mm, 1.25fr, 1fr),
  breakable: true,
  header: ([Change], [In this statement], [Reason]),
  [Signature verified in the proof], [The signature and $ak$ are private inputs, and the proof contains $Verify$. $sans("rk")$ and `spendAuthSig` are removed.], [*Forced.* A hash-based key cannot be rerandomized. A signature published under a fixed key would link all spends of that key.],
  [One signature per transaction], [All the notes a transaction spends belong to one key, and the signer signs the sighash once (@sec:st-auth). In Ironwood each Action is signed separately and may spend under a different key.], [*Choice.* A signature check costs more than eight times as much as an Action (@app:hashing). More than one key per transaction is not in version 0 (@sec:open).],
  [Balance in the proof], [The proof sums the values. $sans("cv")$ and `bindingSig` are removed.], [*Forced.* Hash commitments are not homomorphic.],
  [Sighash is a public input], [The proof takes the sighash as a public input.], [*Forced.* With the signature inside it, the proof is what binds the Actions to the transaction.],
  [Statement size depends on the transaction], [One statement covers $N$ Actions and one signature. Each $N$ is a distinct statement. Ironwood instantiates one fixed Action circuit per Action.], [*Forced.* The balance and the signature span Actions.],
  [Build, sign, then prove], [The order is fixed. The prover builds the transaction, which takes a few hashes per Action and fixes the sighash. The signer signs. The prover then proves. In Ironwood the proof and the signatures are independent.], [*Forced.* The signature is a private input of the proof.],
  [Signing is heavy], [Signing takes hundreds of thousands of compressions, and key generation millions @SigSpec[Section 10]. In Ironwood each takes a few curve operations.], [*Forced* by hash-based signatures. The parameters are a *choice*, fixed for version 0.],
  [Signers keep a count], [A key signs at most $2^20$ times, so a signer counts its signatures @SigSpec[Section 8]. A key near the cap is replaced by a new key, with new addresses. Ironwood signers keep no state and have no cap.], [*Forced* by stateless hash-based signatures with a cap. The cap is a *choice*.],
  [2, 4, 8 or 16 Actions], [$N in {2, 4, 8, 16}$, padded with dummy Actions (@sec:prelim). Ironwood allows any number of Actions below $2^16$ per bundle. A transaction spends at most 16 notes, so consolidating more notes takes several transactions.], [*Choice.* Each $N$ is a distinct statement with its own verifying key, so a small set keeps the statements few and the anonymity set large. $N = 1$ would reveal a transaction with one spend and one output.],
  [No threshold signing], [A key is held by one signer. Ironwood supports threshold signing with FROST.], [*Forced.* The signature has no algebraic structure to share. Shared custody is not in version 0 (@sec:open).],
  [Two flags, not three], [The flags are $enS$ and $enO$. Ironwood's third flag, `enableCrossAddress`, is removed. When it is 0, each Action's output must go to the address of the note it spends.], [*Choice.* The flag exists to wind down the old Orchard pool, the only pool whose consensus rules require it to be 0. Ironwood consensus allows either value, and enabled is the normal case.],
  [The address splits in two], [An address has a paying key, which determines who can spend, and a separate transmission key, which notes are encrypted to. The statement does not constrain the transmission key. Property 10 therefore covers paying keys only, and a recipient must check a note's paying key itself (property 13).], [*Forced.* In Ironwood one curve point does both. Sprout has the same split.],
  [Viewing keys do not decrypt], [$(ak, nk)$ and $ivk$ derive paying keys and nullifiers but decrypt nothing. There is no outgoing viewing key, so nothing yet lets a sender recover its outputs, and nothing replaces the rule that coinbase outputs decrypt under the all-zero outgoing viewing key. In Ironwood $ivk$ is the key-agreement secret: it detects and decrypts every note sent to any of its diversified addresses.], [*Forced* by leaving curve-based key agreement, which is what makes $ivk$ a decryption key in Ironwood. What replaces it belongs to note encryption, which is open (@sec:open).],
  [Dummy spends use the transaction's key], [A dummy spend is a zero-value note of the transaction's key. A transaction that spends no note may use a key whose secret is public.], [*Choice.* Ironwood generates a fresh key for each dummy. Here key generation is too costly for that.],
  [No $psi$], [The note is $(apk, v, rho, rcm)$ and $nf = Bk(nk, cm)$.], [*Choice.* In Orchard $psi$ blinds the nullifier against a discrete-log adversary. Here $rcm$ hides the note.],
  [No $sans("rivk")$], [$ivk$ is a hash of $ak$ and $nk$ only. There is no diversifier key, and a diversifier is any 11 bytes.], [*Choice.* In Ironwood $sans("rivk")$ randomizes $ivk$, keys the derivation of the diversifier key and the outgoing viewing key, and yields the internal $sans("rivk")$ that gives change addresses their own viewing key. How change addresses get one here is open (@sec:open).],
  [$rcm$ is plain randomness], [The sender chooses $rcm$. Ironwood derives it from the note, for quantum recoverability.], [*Choice.* A derivation enforced by the statement is not in version 0. Whether the recipient checks one is open (@sec:open).],
)

#bibliography("refs.yml", title: [References], style: "ieee")
