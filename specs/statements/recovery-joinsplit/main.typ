// Recovery JoinSplit statement.
// Build: typst compile main.typ   (or open in VS Code with Tinymist for live preview)

#import "notation.typ": *
#import "constants.typ" as data // generated values: generators, digests, test vector

// ---------- Document setup ----------
#set document(title: "Recovery JoinSplit statement")
#set page(paper: "us-letter", margin: 1in, numbering: "1")
#set text(font: "New Computer Modern", size: 11pt)
#set par(justify: true)
#set list(spacing: 1em)
#set enum(spacing: 1em)
#set heading(numbering: "1.1", supplement: [Section])
#show heading.where(level: 1): set block(above: 2em, below: 1em)
#show link: set text(fill: blue)

// Delimiters keep their natural size. Nothing in this document needs a stretched one, and
// stretching would size the brackets around a superscript "old" differently from "new".
#set math.lr(size: 1em)
#set math.cases(gap: 0.5em)

// A table in the house style: rules above and below, bold header.
// Cells are not justified. A table may continue on the next page, with its header repeated,
// but a row is never split.
// The inset below a row is larger than the one above it: a line of text is measured from its
// cap height to its baseline, and descenders and subscripts need room above the next rule.
#let tbl(columns: (), align: left, header: (), breakable: true, inset: (x: 8pt, top: 5pt, bottom: 7.5pt), ..body) = block(breakable: breakable, context {
  // Monospace text is smaller than the body text. A strut of the body's cap height gives it the
  // body's first-line height, so that it shares a baseline with the other cells of its row.
  let cap = measure[X].height
  show raw.where(block: false): it => box(width: 0pt, height: cap) + it
  set par(justify: false)
  set table.cell(breakable: false)
  table(
    columns: columns,
    align: align,
    stroke: none,
    inset: inset,
    table.hline(),
    table.header(..header.map(strong)),
    table.hline(stroke: 0.5pt),
    ..body,
    table.hline(),
  )
})

// A label for a group of rows, across `n` columns. It is a second-level header that is not
// repeated, so a page break never separates it from the first row of its group.
#let group(n, label) = table.header(level: 2, repeat: false, table.cell(colspan: n, emph(label)))

// Width of the label column in every table of hexadecimal values, so that the values of
// consecutive tables start at the same place.
#let labelcol = 37mm

// A table of named 32-byte values in hexadecimal.
#let hextbl(header: ([Value], [Hexadecimal]), breakable: true, ..rows) = tbl(
  columns: (labelcol, 1fr),
  breakable: breakable,
  header: header,
  ..rows.pos().map(r => if r.len() == 1 { (group(2, r.at(0)),) } else { (r.at(0), raw(r.at(1))) }).flatten(),
)

#align(center)[
  #text(17pt, weight: "bold")[Recovery JoinSplit statement] \
  #v(0.3em)
  #text(11pt)[Version 0 (draft)]
]

#outline(depth: 2)

= Introduction <sec:intro>

This document specifies the statement proved by a Recovery JoinSplit, a transfer within the Ironwood shielded pool whose security does not rest on discrete logarithms being hard. It is the IronwoodJoinSplit statement of @PQZcash, which builds on the Recovery Statement of @ZIP2005. The statement is independent of the proof system; @sec:prelim and @sec:claims state what it requires of one.

A Recovery JoinSplit has two _inputs_, which spend two notes under one spending key, two _outputs_, which create two notes, and one public value, the net value that leaves the pool. Its notes are Ironwood notes as they are today, with their keys, addresses, commitments and nullifiers unchanged, so it needs no new pool.

*Relation to Ironwood.* In Ironwood @ZcashSpec the Action statement covers one Action, and two elliptic-curve mechanisms outside the proof complete the protocol: a spend authorization signature under a rerandomized key, and a binding signature over additively homomorphic value commitments. Both sign the sighash, the transaction's digest. Inside the proof, the commitments to keys and to notes bind only while discrete logarithm relations on the Pallas curve are hard to find. This statement assumes that they can be found. It keeps Ironwood's derivations and changes what is proved:
+ every key is derived from the spending key $sk$ inside the proof, so knowledge of $sk$ authorizes the spend and there is no signature;
+ each note's commitment trapdoor $rcm$ and nullifier randomness $psi$ are derived from the note's seed inside the proof, which binds a commitment to its note @ZIP2005;
+ membership is proved in a tree of the same commitments, rehashed with BLAKE3 @BLAKE3;
+ the balance is an integer sum inside the proof, and the sighash is a public input.
@app:changes lists every change from the Recovery Statement with its reason.

*Roles.* The _prover_ holds the _witness_, the private inputs: $sk$, the notes and their Merkle paths. It builds the transaction, which fixes the sighash, and then proves (@sec:auth). There is no separate signer. _Validators_ verify the proof and apply the consensus rules (@sec:consensus).

*Out of scope.* Note encryption and memos; the transaction format, including the byte encoding of the sighash; consensus rules beyond what @sec:consensus assumes; the proof system, including the encoding of a proof; keys that have a separate quantum spending key, the $sans("use_qsk")$ branch of @ZIP2005; a route by which a hardware wallet authorizes a spend without exporting $sk$; the statements that move notes of the Sprout, Sapling and Orchard pools into the Ironwood pool, which @PQZcash calls the ToIronwood statements.

*Conventions.* The key words MUST, MUST NOT, SHOULD and MAY are to be interpreted as described in @RFC2119. Layout and notation follow @TxStatement where the statements overlap, and @ZcashSpec for Ironwood's values.

= Definitions <sec:definitions>

== Notation <sec:notation>

- $BB^b$ is the set of byte strings of length $b$. $cat$ is concatenation. A string in quotes is the sequence of its ASCII bytes. The prefix `0x` marks hexadecimal. In a byte string, `0x0B` is one byte.
- Integers are little-endian. For an integer $0 <= x < 2^(8b)$, $LE_b (x)$ is its $b$-byte encoding. For $X in BB^b$, $toint(X)$ is the integer with $LE_b (toint(X)) = X$.
- $[a, b)$ is the set of integers $x$ with $a <= x < b$. $x mod n$ is the integer in $[0, n)$ congruent to $x$ modulo $n$. Bit $i$ of an integer $x$ is $floor(x \/ 2^i) mod 2$.
- $bot$ is the result of an operation where it is undefined.
- The superscripts old and new mark a note the statement spends and a note it creates. The index $i in {1, 2}$ ranges over inputs and $j in {1, 2}$ over outputs. An index is omitted where one input or one output is meant.

== The Pallas curve <sec:curve>

$ q &= mono("0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001") \
  r &= mono("0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001") $
Both are prime, and $2^254 < q < r < 2^255$. $FF$ is the field of integers modulo $q$. A field element is identified with its representative in $[0, q)$, and arithmetic on field elements is modulo $q$.

$PP$ is the set of pairs $(x, y)$ of field elements with $y^2 = x^3 + 5$, together with the identity $OO$, and $PPs = PP without {OO}$. $PP$ is a group of order $r$ under the addition:
- $OO + P = P + OO = P$;
- $(x_1, y_1) + (x_2, y_2) = OO$ if $x_1 = x_2$ and $y_1 + y_2 = 0$;
- otherwise $(x_1, y_1) + (x_2, y_2) = (x_3, y_3)$ with $x_3 = lambda^2 - x_1 - x_2$ and $y_3 = lambda (x_1 - x_3) - y_1$, where $lambda = 3 x_1^2 \/ (2 y_1)$ if $x_1 = x_2$, and $lambda = (y_2 - y_1) \/ (x_2 - x_1)$ if not.
The negative of $(x, y)$ is $(x, -y)$. For an integer $k >= 0$, the _scalar_, $[k] P$ is the sum of $k$ copies of $P$, and $[0] P = OO$. Since $r$ is prime, $[k] P = OO$ for a point $P in PPs$ only when $r$ divides $k$.

Three functions of points are used.
- *Coordinate extractor.* $Extract(OO) = 0$ and $Extract((x, y)) = x$. No point has $x = 0$, because 5 is not a square modulo $q$. So $Extract(P) = 0$ only for $P = OO$.
- *Encoding.* $rep(OO) = 0$ and $rep((x, y)) = x + 2^255 dot (y mod 2)$, an integer below $2^256$. The bytes $LE_32 (rep(P))$ are $sans("repr")_PP (P)$ of @ZcashSpec.
- *Incomplete addition.* $P iadd P' = P + P'$ if $P$ and $P'$ are points of $PPs$ whose $x$-coordinates differ. Otherwise $P iadd P' = bot$, also when $P$ or $P'$ is $bot$. Two points whose $x$-coordinates differ are neither equal nor each other's negatives, so their sum is not $OO$.

== Constants <sec:constants>

The statement uses the following constants of Ironwood. $sans("GroupHash")^PP$ is the hash to the Pallas curve of @ZcashSpec. The statement never evaluates it, and depends on the constants through their values alone, which @app:constants gives or fixes by a digest.

#tbl(
  columns: (auto, 1fr, auto),
  header: ([Constant], [Definition in @ZcashSpec], [Used in]),
  [$G$], [$sans("GroupHash")^PP (mono("\"z.cash:Orchard\""), mono("\"G\""))$], [@sec:st-auth],
  [$K$], [$sans("GroupHash")^PP (mono("\"z.cash:Orchard\""), mono("\"K\""))$], [@sec:st-nullifier],
  [$Qivk$], [$sans("GroupHash")^PP (mono("\"z.cash:SinsemillaQ\""), mono("\"z.cash:Orchard-CommitIvk-M\""))$], [@sec:st-ivk],
  [$Rivk$], [$sans("GroupHash")^PP (mono("\"z.cash:Orchard-CommitIvk-r\""), mono("\"\""))$], [@sec:st-ivk],
  [$Qcm$], [$sans("GroupHash")^PP (mono("\"z.cash:SinsemillaQ\""), mono("\"z.cash:Orchard-NoteCommit-M\""))$], [@sec:notes],
  [$Rcm$], [$sans("GroupHash")^PP (mono("\"z.cash:Orchard-NoteCommit-r\""), mono("\"\""))$], [@sec:notes],
  [$S(u)$], [$sans("GroupHash")^PP (mono("\"z.cash:SinsemillaS\""), LE_4 (u))$, for $0 <= u < 1024$], [@sec:hash],
  [$RC$, $MDS$], [The $64 times 3$ round constants and the $3 times 3$ matrix of the Poseidon instance $sans("P128Pow5T3")$ over $FF$], [@sec:hash],
)

The first seven rows are points of $PPs$.

== Hash functions <sec:hash>

*Expansion PRF.* For a key $k in BB^32$ and an input $t$ of one or more bytes,
$ PRF(k, t) = "BLAKE2b-512"(k cat t) in BB^64, $
with the 16-byte personalization `Zcash_ExpandSeed`, no key and no salt @RFC7693. It is $sans("PRF")^sans("expand")$ of @ZcashSpec. An output $X in BB^64$ is reduced to a field element or to a scalar:
$ ToBase(X) = toint(X) mod q, quad ToScalar(X) = toint(X) mod r. $

*Poseidon.* $Poseidon(x, y)$, for field elements $x$ and $y$, is the Poseidon hash of @ZcashSpec: a permutation of three field elements with 8 full and 56 partial rounds of the S-box $x^5$. With round constants $RC$ and matrix $MDS$ (@sec:constants), let $s^((0)) = (x, y, 2^65)$. For each round $n = 0, dots, 63$ and each $u in {0, 1, 2}$,
$ t_u = s^((n))_u + RC_(n, u), quad
  t'_u = cases(t_u^5 & "if" n < 4 "or" n >= 60 "or" u = 0",", t_u & "otherwise,") quad
  s^((n+1))_u = sum_(k=0)^2 MDS_(u, k) dot t'_k. $
Then $Poseidon(x, y) = s^((64))_0$.

*Sinsemilla.* $S$ is a table of 1024 points of $PPs$ (@sec:constants). For a point $Q in PPs$, a number of chunks $c$ and a message $m$, an integer in $[0, 2^(10 c))$, let $m_i = floor(m \/ 2^(10 i)) mod 2^10$ and
$ A_0 = Q, quad A_(i+1) = (A_i iadd S(m_i)) iadd A_i quad "for" 0 <= i < c, quad SHash_c (Q, m) = A_c. $
The result is a point of $PPs$ or $bot$. It is $sans("SinsemillaHashToPoint")$ of @ZcashSpec on the bits of $m$, least significant first.
Step $i$ gives $bot$ exactly when $S(m_i)$ is one of $A_i$, $-A_i$ and $-[2] A_i$. Otherwise $A_(i+1) = [2] A_i + S(m_i)$. A message with such a step is _exceptional_.

An exceptional message yields a discrete logarithm relation between the points of the table @ZcashSpec, so none is found while such relations are hard to find. This statement assumes that they can be found, so an exceptional message has to mean something: here it means that the statement has no witness (@sec:notes, @sec:st-ivk).

*Tree hash.* For integers $l$ and $p$ in $[0, 2^32)$ and a message $m in BB^64$,
$ Ht(l, p)(m) &= "BLAKE3-keyed-hash"(Kt(l, p), m) in BB^32, \
  Kt(l, p) &= mono("\"Zcash ZIP 2005 \"") cat mono("\"Ironwood\"") cat mono("0x00") cat LE_4 (l) cat LE_4 (p), $
the `keyed_hash` mode of @BLAKE3 with a 32-byte output. The key is 32 bytes: 15 of ASCII text, the pool's name padded with a zero byte to 9, and $l$ and $p$. This is $sans("MerkleRehash")^sans("Ironwood")$ of @PQZcashTree, with 2005 for the number of a ZIP not yet assigned (@sec:open). In the tree, $l$ is a height and $p$ a position (@sec:tree), so no two hashes share a key. `keyed_hash` takes the key as its chaining value, so a hash of a 64-byte message is one BLAKE3 compression.

== Notes <sec:notes>

An Ironwood address is a pair $(gd, pkd)$ with $pkd = [ivk] gd$ for an incoming viewing key $ivk$ of its owner (@sec:st-address). $gd$ is the diversified base and $pkd$ the transmission key. In Ironwood $gd$ is a hash of a diversifier. The statement takes $gd$ as given and does not check that hash, as in @ZIP2005.

A note is $(gd, pkd, v, rho, rseed)$. Spending it publishes its _nullifier_ $nf$, a field element that the note and its owner's nullifier deriving key $nk$ determine (@sec:st-nullifier). The fields of a note are:
- $gd in PPs$ and $pkd in PP$ are the recipient's address.
- $v$ is the value, an integer in $[0, 2^64)$.
- $rho in FF$ is the nullifier of a note spent where this one is created: by the input with the same index, or by the same Ironwood Action. A ToIronwood statement takes instead a hash of the nullifier it spends @PQZcashRho.
- $rseed in BB^32$ is the seed. The sender MUST choose it uniformly at random, independently for each note.

Two values are derived from the seed: $psi$, the randomness of the note's nullifier, which the commitment also covers; and $rcm$, the commitment trapdoor.
$ psi &= ToBase(PRF(rseed, mono("0x09") cat LE_32 (rho))), \
  rcm &= ToScalar(PRF(rseed, mono("0x0B") cat LE_32 (rep(gd)) cat LE_32 (rep(pkd)) cat LE_8 (v) cat LE_32 (rho) cat LE_32 (psi))), \
  cm &= SHash_109 (Qcm, m) + [rcm] Rcm, $
where the message is the integer
$ m = rep(gd) + 2^256 dot rep(pkd) + 2^512 dot v + 2^576 dot rho + 2^831 dot psi, quad m < 2^1086. $
If the Sinsemilla hash is $bot$ then $cm = bot$. Otherwise the addition of $[rcm] Rcm$ is the group addition of @sec:curve, so $cm$ is a point of $PP$ and may be $OO$. Write $NoteCommit(gd, pkd, v, rho, rseed) = (cm, psi)$.

These are $sans("H")^psi$, $sans("H")^sans("rcm")$ and $sans("NoteCommit")^sans("Orchard")$ of @ZIP2005 and @ZcashSpec for a note whose plaintext has the lead byte `0x03`. The lead byte selects this derivation of $rcm$ and is not itself hashed.

== Note commitment tree <sec:tree>

The Ironwood note commitment tree is hashed with Sinsemilla, which resists collisions only while discrete logarithm relations are hard to find. The statement uses a second tree over the same commitments in the same positions, the _rehashed tree_ @ZIP2005. It is a binary Merkle tree of depth 32. The leaf of a note with commitment $cm$ at position $pos$ is
$ "leaf" = Ht(255, pos)(LE_32 (cmx) cat LE_32 (rho)), quad "where" cmx = Extract(cm). $
Both values are public: $cmx$ is the commitment as it appears on chain, and $rho$ follows from the nullifier published with it (@sec:notes).
The height 255 is the `LEAF_TAG` of @PQZcashTree. With leaves at height 0, a node at height $l + 1$ whose children at height $l$ are left and right, in that order, is
$ "node"_(l+1) = Ht(l, p)("left" cat "right"), quad 0 <= l < 32, $
where $p$, a multiple of $2^(l+1)$, is the position of the first leaf below it. A leaf is _unfilled_ if no note is at its position, and a node if every leaf below it is unfilled. Every unfilled leaf and node is $E$, the 32 zero bytes, whatever its height and position. The root of a partly filled tree is computed with these values, and the root of the empty tree is $E$. An anchor is the root of the rehashed tree at a block boundary.

For a leaf $c in BB^32$, a position $pos in [0, 2^32)$ and a Merkle path $sib = (sib_0, dots, sib_31)$ of siblings in $BB^32$, $MerkleRoot(c, pos, sib)$ is $x_32$, where $x_0 = c$ and, for $0 <= l < 32$ and with $p_l = pos - (pos mod 2^(l+1))$,
$ x_(l+1) = cases(
  Ht(l, p_l)(x_l cat sib_l) & "if bit" l "of" pos "is 0,",
  Ht(l, p_l)(sib_l cat x_l) & "if it is 1."
) $

= The statement <sec:statement>

This section specifies the statement in full. @sec:prelim lists its values and the encoding of its public inputs. @sec:st-auth to @sec:st-value give the relations, and @sec:st-dummy states how unused inputs and outputs are filled. What validators do with the public inputs is in @sec:consensus.

== Values <sec:prelim>

A statement has two inputs and two outputs. Each input spends one note, and each output creates one. Output $j$ takes its $rho$ from input $j$.

The three tables below list every value in the statement, each of the type shown.

// Shared column widths, so that the columns of the three tables line up.
#let cols = (29mm, 27mm, 25mm, 1fr)

#block(sticky: true)[*Public inputs.* These are known to validators.]

#tbl(
  columns: cols,
  header: ([Value], [Type], [One per], [Meaning]),
  $anchor$, $BB^32$, [Transaction], [A root of the rehashed tree (@sec:tree)],
  $nf$, $FF$, [Input], [Nullifier of the spent note],
  $cmx^new$, $FF$, [Output], [Commitment of the new note],
  $vbal$, $[-2^63, 2^63)$, [Transaction], [Net value leaving the pool],
  $sighash$, $BB^32$, [Transaction], [Transaction digest (@sec:sighash)],
)

#block(sticky: true)[*Private inputs.* Together these are the witness. Their types are part of the statement: $gd$ is a point of the curve other than the identity, $pkd^new$ is a point of the curve or the identity, and $rho^old$ is less than $q$.]

#tbl(
  columns: cols,
  header: ([Value], [Type], [One per], [Meaning]),
  $sk$, $BB^32$, [Transaction], [Spending key of both spent notes],
  $internal$, ${0, 1}$, [Input], [1 if the spent note's address is internal, as the wallet's change is],
  $gd^old$, $PPs$, [Input], [Diversified base of the spent note's address],
  $v^old$, $[0, 2^64)$, [Input], [Value of the spent note],
  [$rho^old$, $rseed^old$], [$FF$, $BB^32$], [Input], [The other fields of the spent note (@sec:notes)],
  $pos$, $[0, 2^32)$, [Input], [Position of the spent note in the tree],
  $sib_0, dots, sib_31$, [$BB^32$ each], [Input], [Its Merkle path],
  [$gd^new$, $pkd^new$], [$PPs$, $PP$], [Output], [Address of the new note's recipient],
  $v^new$, $[0, 2^64)$, [Output], [Value of the new note],
  $rseed^new$, $BB^32$, [Output], [Seed of the new note],
)

#block(sticky: true)[*Derived values.* Each is defined by a relation.]

#tbl(
  columns: cols,
  header: ([Value], [Type], [One per], [Meaning]),
  [$ask$, $akP$, $ak$], [$[0, r)$, $PPs$, $FF$], [Transaction], [Spend authorizing and validating keys (@sec:st-auth)],
  $nk$, $FF$, [Transaction], [Nullifier deriving key (@sec:st-auth)],
  [$rivke$, $rivki$], [$[0, r)$], [Transaction], [Randomness of the incoming viewing keys (@sec:st-auth)],
  $H$, $PPs$, [Transaction], [Sinsemilla hash of $ak$ and $nk$ (@sec:st-ivk)],
  [$ivke$, $ivki$], [$[1, q)$], [Transaction], [Incoming viewing keys (@sec:st-ivk)],
  $pkd^old$, $PPs$, [Input], [Transmission key of the spent note (@sec:st-address)],
  [$cm^old$, $psi^old$], [$PP$, $FF$], [Input], [Commitment and $psi$ of the spent note (@sec:st-spent)],
  [$cm^new$, $psi^new$], [$PP$, $FF$], [Output], [Commitment and $psi$ of the new note (@sec:st-new)],
)

*Public input encoding.* The public inputs form one byte string of 200 bytes, the concatenation of these fields in order:

#tbl(
  columns: (auto, auto, 1fr),
  align: (right, right, left),
  header: ([Offset], [Bytes], [Field]),
  [0], [32], $anchor$,
  [$32 i$], [32], [$LE_32 (nf_i)$, for each input $i$ in order],
  [$64 + 32 j$], [32], [$LE_32 (cmxn(j))$, for each output $j$ in order],
  [160], [8], [$LE_8 (vbal mod 2^64)$],
  [168], [32], $sighash$,
)

A field element has one encoding, that of its representative below $q$. The proving system MUST bind a proof to this whole string.

*The relation.* A public input string of 200 bytes and a witness satisfy the statement if and only if each of the four fields at offsets 32, 64, 96 and 128 encodes an integer less than $q$, every private input is of its type, and, with $vbal$ the two's-complement integer encoded at offset 160 and the derived values as defined below:
- the relations of @sec:st-auth, @sec:st-ivk and @sec:st-value hold;
- for each input, the relations of @sec:st-address, @sec:st-spent, @sec:st-merkle and @sec:st-nullifier hold; and
- for each output, the relation of @sec:st-new holds.
In a relation, an equation with derived values alone on its left defines them. Every other equation or inequality is a condition.

== Spend authority <sec:st-auth>

The prover knows the spending key, and the keys of both spent notes are derived from it:
$ ask &= ToScalar(PRF(sk, mono("0x06"))), quad akP = [ask] G, quad ak = Extract(akP), \
  nk &= ToBase(PRF(sk, mono("0x07"))), \
  rivke &= ToScalar(PRF(sk, mono("0x08"))), \
  rivki &= ToScalar(PRF(LE_32 (rivke), mono("0x83") cat LE_32 (ak) cat LE_32 (nk))), $
and $akP != OO$.

These are the derivations of Ironwood key generation from a spending key @ZcashSpec @ZIP2005. Knowledge of $sk$ is what authorizes the spend: there is no signature, and one $sk$ authorizes both inputs. $akP = OO$ only if $ask = 0$, for which Ironwood has no key.

== Incoming viewing key integrity <sec:st-ivk>

The two incoming viewing keys are commitments to $ak$ and $nk$:
$ H &= SHash_51 (Qivk, ak + 2^255 dot nk), \
  ivke &= Extract(H + [rivke] Rivk), quad ivki = Extract(H + [rivki] Rivk), $
with $H != bot$, $ivke != 0$ and $ivki != 0$.

This is $sans("Commit")^sans("ivk")$ of @ZcashSpec with each of the two values of its randomness. A key and its addresses have a _scope_: the external key is for the addresses a wallet gives out, and the internal key for its change. Both additions are the group addition of @sec:curve. An incoming viewing key is 0 only if its commitment is $OO$. Ironwood key generation rejects a key whose commitment is $bot$ or $OO$.

== Diversified address integrity <sec:st-address>

The spent note's transmission key is derived from the incoming viewing key of its scope:
$ pkd^old = [ivk] gd^old, quad "where" ivk = ivki "if" internal = 1 "and" ivk = ivke "if" internal = 0. $
The scalar is the integer $ivk$, which is in $[1, q)$. Since $q < r$, $pkd^old != OO$.

== Old note commitment integrity <sec:st-spent>

The spent note has the commitment of @sec:notes:
$ (cm^old, psi^old) = NoteCommit(gd^old, pkd^old, v^old, rho^old, rseed^old), quad cm^old != bot. $

== Merkle path validity <sec:st-merkle>

If the spent note's value is non-zero, its leaf is in the rehashed tree with root $anchor$:
$ v^old = 0 quad "or" quad MerkleRoot(Ht(255, pos)(LE_32 (Extract(cm^old)) cat LE_32 (rho^old)), pos, sib) = anchor, $
with $MerkleRoot$ as in @sec:tree.

== Nullifier integrity <sec:st-nullifier>

The public nullifier is the spent note's, under its nullifier deriving key:
$ nf = Extract([(Poseidon(nk, rho^old) + psi^old) mod q] K + cm^old). $
The scalar is an integer in $[0, q)$, and the addition of $cm^old$ is the group addition of @sec:curve. This is $sans("DeriveNullifier")$ of @ZcashSpec. If the sum is $OO$ then $nf = 0$.

== New note commitment integrity <sec:st-new>

The public commitment is the new note's, with $rho$ the nullifier $nf$ of the input with the same index:
$ (cm^new, psi^new) &= NoteCommit(gd^new, pkd^new, v^new, nf, rseed^new), quad cm^new != bot, \
  cmx^new &= Extract(cm^new). $
Nothing relates $pkd^new$ to $gd^new$: the new note may be for any address. Its $psi$ and $rcm$ are derived in the statement, as a spent note's are. A commitment made with a free $rcm$ could be opened later to another note of greater value by an adversary who can find discrete logarithms @PQZcash.

== Value balance <sec:st-value>

The values balance against the public value balance. Over the integers, with no wraparound,
$ v^old_1 + v^old_2 - v^new_1 - v^new_2 = vbal. $
A positive value balance is value leaving the pool.

== Dummy inputs and outputs <sec:st-dummy>

This section adds no relation. It states how a prover fills an input or an output it does not need.

- A *dummy input* has $v^old = 0$, any $gd^old$, and $rho^old$ and $rseed^old$ that the prover MUST choose uniformly at random, independently for each dummy input. By @sec:st-merkle its leaf need not be in the tree, so its $pos$ and $sib$ are unconstrained. Every other relation applies: its transmission key is derived from the transaction's keys, and it publishes a nullifier, which is the $rho$ of the output with the same index. A repeated choice of its fields repeats that nullifier, which validators reject (@sec:consensus).
- A *dummy output* has $v^new = 0$, any address, and $rseed^new$ chosen as for any note (@sec:notes).
- A transaction that spends no note has two dummy inputs. It MAY use any spending key for which the relations of @sec:st-auth and @sec:st-ivk hold, including one generated for that transaction alone.

= Authorization <sec:auth>

The proof takes the place of Ironwood's spend authorization signatures and binding signature. This section states what a proof authorizes and what a prover MUST do before making one.

== Sighash <sec:sighash>

The sighash appears in no relation. The proving system binds a proof to it with the rest of the public input string (@sec:prelim). This makes the proof a signature of knowledge of the witness on the sighash @PQZcash.

The sighash is the signature digest of the transaction: a hash of its effecting data, the fields that determine what the transaction does. Its byte encoding belongs to the transaction format, which is out of scope. For a proof to authorize one transaction and no other (property 2 of @sec:claims), that encoding MUST make the sighash a collision-resistant function of at least:

- $nf_i$ for both inputs, and $cmxn(j)$ and all note-encryption data for both outputs;
- $vbal$;
- every header field, and the effecting data of the transparent part and of every other pool, as in the signature digest of @ZIP244 and @ZIP229.

It MUST NOT depend on the proof or on $anchor$. As for Ironwood in version 6 transactions @ZIP229, the anchor belongs to the authorizing data, so a prover can prove again against a newer anchor without changing the sighash or the transaction identifier. The proof still binds the anchor, which is a public input.

== Prover requirements <sec:prover>

A proof for a sighash authorizes the transaction with that sighash to spend both inputs. Before proving, the prover MUST:

+ *Compute the commitments and nullifiers.* $nf_i$ and $cmxn(j)$ are functions of the private inputs (@sec:st-auth to @sec:st-new), and the sighash covers them. If a commitment is $bot$, the note cannot be an input or an output of the statement. For an output this can happen only if the recipient's address was constructed to cause it, by someone who can find discrete logarithms @PQZcash.
+ *Check the transaction's effects:* the recipient and value of each output, $vbal$, and what $vbal$ joins outside the pool, which is the fee, the transparent part and the value balances of other pools.
+ *Compute the sighash itself* from the full effecting data.

The prover MUST keep $sk$ secret, and the proving system MUST be zero knowledge (property 9 of @sec:claims). Whoever learns $sk$ can spend every note of its addresses.

= Validation <sec:consensus>

This section states what the statement relies on validators to do with a transaction's public values, outside the proof. The sources define no transaction format and no consensus rules for a Recovery JoinSplit (@sec:open). A protocol that deploys the statement MUST make a validator reject a transaction for which any check below fails and, when a block containing the transaction is accepted, apply every state update below. The properties of @sec:claims rest on these checks.

A validator keeps the state of the Ironwood pool: its note commitment tree, its nullifier set and its chain value pool balance. It also keeps the rehashed tree (@sec:tree), which has a leaf for every commitment of the note commitment tree, including those that Ironwood Actions and the ToIronwood statements create, and the roots that the rehashed tree had at each earlier block boundary of the same chain.

#tbl(
  columns: (auto, 1.4fr, 1fr),
  header: ([Value], [Check], [State update]),
  $sighash$, [None. The validator computes it from the transaction as the transaction format defines (@sec:sighash) and uses that value as the public input.], [None.],
  [Proof], [The proof verifies for the public input string of @sec:prelim.], [None.],
  $anchor$, [It equals the root the rehashed tree had at an earlier block boundary of the same chain.], [None.],
  $nf_i$, [It is not in the nullifier set, and it does not repeat within the transaction or in another transaction of the block. In particular $nf_1 != nf_2$.], [It is added to the nullifier set. This includes the nullifier of a dummy input.],
  $cmxn(j)$, [The block does not take the tree past $2^32$ commitments.], [It is appended to the note commitment tree as the next leaf. Its leaf, with $rho = nf_j$ (@sec:tree), is appended to the rehashed tree at the same position.],
  $vbal$, [It enters the transaction's balance and the chain value pool balance as the value balance of an Ironwood bundle does @ZcashSpec @ZIP209.], [The chain value pool balance decreases by $vbal$.],
)

The nullifier set is the Ironwood pool's own. A note has the same nullifier whether an Ironwood Action or a Recovery JoinSplit spends it, so one set prevents both from spending it. The statement does not prevent its two inputs from being the same note. The nullifier check does.

= Security properties <sec:claims>

The statement is intended to give the following properties against an adversary who can find discrete logarithms on the Pallas curve, whether classical or quantum. None is proved here. ZIP 2005 argues properties 1 to 6 of its Recovery Statement in the random oracle model @ZIP2005, and those arguments have not been redone for this statement. Each property is stated with what it should rest on.

Two assumptions recur. The _random-oracle assumption_: $PRF$ behaves as a random oracle, and its uses are independent of one another because their inputs differ in the first byte after the key (@app:hashing). The _creation assumption_: every commitment in the tree was made in one of three ways @PQZcash: by this statement; by a ToIronwood statement, which derives an output's $psi$ and $rcm$ as @sec:st-new does; or by an Ironwood Action while discrete logarithms were hard to find.

#tbl(
  columns: (auto, 1fr, 1fr),
  header: ([\#], [Property], [Rests on]),
  [1], [*Balance.* No Recovery JoinSplit creates value.], [Properties 3 and 5; collision resistance of the tree hash; knowledge soundness of the proof system, with extraction from every proof in the chain; the anchor, nullifier and value balance checks of @sec:consensus; the creation assumption.],
  [2], [*Spend authority.* Spending a note requires the spending key from which its address is derived, and a proof authorizes one sighash.], [An address determines its $ivk$, because $ivk < r$ and $gd != OO$; property 4; the random-oracle assumption, under which finding a spending key for a given $ivk$ is a preimage search; properties 8 and 9.],
  [3], [*Commitment binding.* A leaf of the tree opens to one note $(gd, pkd, v, rho, rseed)$.], [The random-oracle assumption on the derivations of $psi$ and $rcm$ @ZIP2005. Sinsemilla alone does not bind against this adversary.],
  [4], [*Key binding.* An incoming viewing key determines the spending key's $ak$, $nk$ and scope.], [The random-oracle assumption on the derivations of @sec:st-auth @ZIP2005.],
  [5], [*One nullifier per note.* A leaf of the tree determines the nullifier that spends it.], [Properties 3 and 4.],
  [6], [*No nullifier collisions.* No two distinct notes have the same nullifier, so spending one note cannot make another unspendable.], [The random-oracle assumption on the derivation of $rcm$; property 4 @ZIP2005.],
  [7], [*Spendability.* A note its recipient accepted can be spent by the holder of its spending key, while the tree has room for the commitments of the spending transaction.], [Property 6; completeness of the proof system; the anchor rule of @sec:consensus; no exceptional message in the note's commitment or in the keys. A note made by this statement or a ToIronwood statement had the same commitment computed when it was made, a note made by an Ironwood Action falls under the creation assumption, and nobody but the spender chooses the keys @PQZcash. No two notes in the tree share $rho$: it is a nullifier, which validators keep unique, or, for a note made by a ToIronwood statement, a hash that is no nullifier @PQZcashRho.],
  [8], [*Non-malleability.* A proof for one public input string cannot be turned into a proof for another, including one with a different $sighash$, without the witness.], [Simulation extractability of the proof system. Knowledge soundness is not enough.],
  [9], [*Witness privacy.* A proof reveals nothing about $sk$, the notes spent and their positions, the values, or the recipients.], [Zero knowledge of the proof system.],
  [10], [*Spend unlinkability.* A nullifier is unlinkable to its note without $nk$, including by the note's sender.], [Property 9; PRF security of $Poseidon$ keyed by $nk$.],
)

*Not claimed.* Privacy of addresses and note contents against this adversary. Whoever can find discrete logarithms computes an address's incoming viewing key from the address alone, as the logarithm of $pkd$ to base $gd$, and Ironwood note encryption uses key agreement on the same curve.

= Status <sec:open>

Version 0 is the statement of @sec:statement as written. It is the IronwoodJoinSplit of @PQZcash at revision `7073418` with the three decisions below made. Any other outcome changes the statement. @app:vector gives one test vector. Vectors for a dummy input and for rejected witnesses are to follow.

#block(sticky: true)[*Decisions to confirm.*]

+ *An exceptional Sinsemilla message has no witness* (@sec:hash). This is the condition $ivk in.not {0, bot}$ and $cm != bot$ of @ZIP2005, the rule of @PQZcash since its revision of 9 December 2026, and what the recovery gadgets do @Halo2. The revision of @PQZcash before that, `a838768`, evaluated the hash with complete additions and gave an exceptional message a point. The two rules agree on every message that is not exceptional.
+ *A commitment's randomness is added with the group addition* (@sec:notes, @sec:st-ivk). This is $sans("SinsemillaCommit")$ of @ZcashSpec, and what the recovery gadgets do @Halo2. The rationale of @PQZcash describes this addition, too, as incomplete with a check. That reading would also leave no witness when the hash is $plus.minus [z] R$, for the randomness $z$ and its base $R$, which is $Rcm$ or $Rivk$, and it needs a rule for $z = 0$, where $[z] R = OO$.
+ *The tree hash is keyed by height and position* (@sec:hash), as in revision `7073418` of @PQZcash @PQZcashTree, with two choices that it leaves open. The ZIP number in the key is not yet assigned, and this statement takes 2005. An unfilled node is the 32 zero bytes (@sec:tree): a node hashed from its children under a key that depends on its position would make an empty subtree of height $h$ cost $2^h$ hashes. The pinned implementation @Orchard still hashes with `derive_key`, with a context for the leaf and one for each height, so its anchors differ from those of @app:vector.

#block(sticky: true)[*Not in version 0.* Each of these would change the statement.]

+ Keys of the $sans("use_qsk")$ branch of @ZIP2005, whose $rivke$ is derived from a separate quantum spending key. This statement cannot spend a note of such a key.
+ A route for hardware wallets, by which a device authorizes a spend with a hash-based signature that the host's proof verifies @PQZcash.
+ More than two inputs or outputs, and inputs under more than one spending key.

#block(sticky: true)[*Open.*]

+ The transaction format and the consensus rules for a Recovery JoinSplit (@sec:consensus), including the byte encoding of the sighash (@sec:sighash).
+ What an output's memo and ciphertext need @PQZcash. The statement says nothing about note encryption.
+ Privacy against an adversary who can find discrete logarithms (@sec:claims).

// ---------- Appendix ----------
#counter(heading).update(0)
#set heading(numbering: "A.1", supplement: [Appendix])

= Hash calls and curve operations <app:hashing>

// The four numeric columns have the same widths in each table of hash calls.
#let countcols = (16.9mm, 20.2mm, 15.9mm, 17.7mm)

This appendix is informative. It lists every hash call and every curve operation in the statement.

*Expansion PRF.* The BLAKE2b message is $k cat t$. A message of $b$ bytes takes $ceil(b \/ 128)$ compressions. The first byte of $t$ separates the uses.

#tbl(
  columns: (auto, auto, 1fr, ..countcols),
  align: (left, left, left, right, right, right, right),
  header: ([Value], [Key $k$], [Input $t$], [Bytes], [Blocks], [Calls], [Count]),
  group(7)[Per transaction],
  $ask$, $sk$, [`0x06`], [33], [1], [1], [1],
  $nk$, $sk$, [`0x07`], [33], [1], [1], [1],
  $rivke$, $sk$, [`0x08`], [33], [1], [1], [1],
  $rivki$, $LE_32 (rivke)$, [`0x83` $cat LE_32 (ak) cat LE_32 (nk)$], [97], [1], [1], [1],
  table.hline(stroke: 0.5pt),
  group(7)[Per note, for two spent notes and two new notes],
  $psi$, $rseed$, [`0x09` $cat LE_32 (rho)$], [65], [1], [4], [4],
  $rcm$, $rseed$, [`0x0B` $cat LE_32 (rep(gd)) cat LE_32 (rep(pkd)) cat LE_8 (v) cat LE_32 (rho) cat LE_32 (psi)$], [169], [2], [4], [8],
  [*Total*], [], [], [], [], [], [*16*],
)

Each of the 12 outputs of $PRF$ is reduced once: seven to a scalar and five to a field element.

*Sinsemilla.* A message is an integer, and the table gives the bit at which each field starts and the field's width in bits.

#tbl(
  columns: (auto, auto, 1fr, ..countcols),
  align: (left, left, left, right, right, right, right),
  header: ([Hash], [Base], [Fields: first bit, width], [Bits], [Chunks], [Calls], [Count]),
  [$H$ (@sec:st-ivk)], $Qivk$, [$ak$: 0, 255. #h(0.4em) $nk$: 255, 255.], [510], [51], [1], [51],
  [In $cm$ (@sec:notes)], $Qcm$, [$rep(gd)$: 0, 256. #h(0.4em) $rep(pkd)$: 256, 256. #h(0.4em) $v$: 512, 64. #h(0.4em) $rho$: 576, 255. #h(0.4em) $psi$: 831, 255.], [1,086], [109], [4], [436],
  [*Total*], [], [], [], [], [], [*487*],
)

The last chunk of a note commitment holds 6 bits of the message, and its 4 high bits are zero. The two incoming viewing keys share $H$.

*Tree hash.* Every call is on a 64-byte message, which is one block and one compression.

#tbl(
  breakable: false,
  columns: (auto, auto, 1fr, ..countcols),
  align: (left, left, left, right, right, right, right),
  header: ([Call], [Key], [Message], [Bytes], [Blocks], [Calls], [Count]),
  [Leaf], $Kt(255, pos)$, [$LE_32 (cmx) cat LE_32 (rho)$], [64], [1], [2], [2],
  [Tree node, height $l + 1$], $Kt(l, p_l)$, [left $cat$ right], [64], [1], [64], [64],
  [*Total*], [], [], [], [], [], [*66*],
)

*All operations.* A _fixed-base_ multiplication is by a constant point, and a _variable-base_ multiplication by a private one. A _group addition_ is one outside Sinsemilla and scalar multiplication: one in each incoming viewing key, each note commitment and each nullifier.

#tbl(
  columns: (auto, 1fr, 1fr, 1fr, 1fr),
  align: (left, right, right, right, right),
  breakable: false,
  header: ([Operation], [Keys], [Per input], [Per output], [Total]),
  [BLAKE2b compressions], [4], [3], [3], [16],
  [Reductions modulo $q$ or $r$], [4], [2], [2], [12],
  [Sinsemilla chunks], [51], [109], [109], [487],
  [Fixed-base multiplications], [3], [2], [1], [9],
  [Variable-base multiplications], [0], [1], [0], [2],
  [Group additions], [2], [2], [1], [8],
  [Poseidon permutations], [0], [1], [0], [2],
  [BLAKE3 compressions], [0], [33], [0], [66],
)

= Changes from the Recovery Statement <app:changes>

This appendix is informative. It lists what the statement changes from the Recovery Statement of @ZIP2005, which spends one note. Anything not listed is carried over. The first six rows are those of @PQZcash.

#tbl(
  columns: (34mm, 1.25fr, 1fr),
  header: ([Change], [In this statement], [Reason]),
  [Keys from $sk$ only], [The statement derives $ak$, $nk$ and $rivke$ from $sk$ (@sec:st-auth). This is $sans("BindKeys")^sans("sk")$ of @ZIP2005 taken into the statement. There is no quantum intermediate key $sans("qk")$, and no proof $sans("SoK")^sans("qsk")$ of knowledge of a quantum spending key.], [Only $sans("use_qsk") = sans("false")$ is modelled for the time being @PQZcash. The other branch is not in version 0 (@sec:open).],
  [No spend authorization signature], [Knowledge of $sk$ authorizes the spend. There is no randomized validating key $sans("rk")$ and no randomizer $alpha$.], [RedDSA rests on discrete logarithms.],
  [Two inputs under one set of keys], [The inputs share $ak$, $nk$ and $rivke$, and the statement derives both incoming viewing keys. A bit for each input selects its scope (@sec:st-address).], [One proof makes a payment with its change, and leaks less about values than one input and one output would. Sharing one incoming viewing key would force both inputs to one scope, so that a received note could not be spent together with the wallet's own change. The inputs share much of the circuit.],
  [Dummy inputs], [An input of value zero needs no Merkle path (@sec:st-merkle).], [As in Sprout and Orchard. Without it a wallet might be unable to spend its last note.],
  [Outputs in the statement], [Each output is a new note's commitment, with $rho$ an input's nullifier, and with $psi$ and $rcm$ derived from its seed (@sec:st-new).], [The Recovery Statement has no outputs: it takes notes to be made while discrete logarithms are hard, by a circuit that leaves $rcm$ free. This statement makes notes when they may not be hard.],
  [Balance in the statement], [The statement has the notes' values and one public value (@sec:st-value). There are no value commitments and no binding signature.], [Value commitments and the binding signature rest on discrete logarithms.],
  [Sighash bound by the proof], [The sighash is a public input and appears in no relation (@sec:sighash). The Recovery Statement verifies a signature of knowledge of $sk$ on it.], [With the key derivations inside the statement, the proof is itself that signature of knowledge.],
  [Rehashed tree fixed], [BLAKE3 in `keyed_hash` mode, with a key for each leaf and node from its height and position (@sec:tree). The Recovery Statement leaves the hash of the rehashed tree abstract.], [As @PQZcashTree. No two hashes in the tree share a key, so a leaf cannot be taken for a node, nor one node for another. The ZIP number in the key is to confirm (@sec:open).],
  [Unfilled nodes zero], [Every unfilled node and leaf is the 32 zero bytes (@sec:tree).], [@PQZcashTree leaves them open. Under keys that depend on position, an empty subtree of height $h$ would otherwise cost $2^h$ hashes.],
  [Exceptional messages rejected], [An exceptional Sinsemilla message leaves the statement without a witness (@sec:hash).], [An adversary who can find discrete logarithms can find such messages, so the statement has to give them a meaning. Rejecting them matches the conditions $ivk in.not {0, bot}$ and $cm != bot$ of the Recovery Statement. To confirm (@sec:open).],
)

= Constants <app:constants>

This appendix gives the values of the constants of @sec:constants. Coordinates and field elements are integers in hexadecimal.

#block(breakable: false)[
  *Generators.*
  #tbl(
    columns: (labelcol - 9mm, 9mm, 1fr),
    header: ([Point], [], [Coordinate]),
    ..data.generators.map(g => (g.at(0), [$x$], raw(g.at(1)), [], [$y$], raw(g.at(2)))).flatten(),
  )
]

*Sinsemilla table.* With $S(u) = (x_u, y_u)$, the SHA-256 digest of $LE_32 (x_0) cat LE_32 (y_0) cat dots.c cat LE_32 (x_1023) cat LE_32 (y_1023)$ is

#align(center, raw(data.sinsemilla-digest))

#tbl(
  columns: (labelcol - 9mm, 9mm, 1fr),
  header: ([Point], [], [Coordinate]),
  ..data.sinsemilla-spot.map(g => (g.at(0), [$x$], raw(g.at(1)), [], [$y$], raw(g.at(2)))).flatten(),
)

*Poseidon.* The SHA-256 digest of the $LE_32$ encodings of $RC_(0,0), RC_(0,1), dots, RC_(63,2)$ followed by $MDS_(0,0), MDS_(0,1), dots, MDS_(2,2)$ is

#align(center, raw(data.poseidon-digest))

#hextbl(..data.poseidon-spot)

*Tree hash.* The tree hash has no constants: its keys are given byte by byte in @sec:hash, and an unfilled node is zero. A hash of a 64-byte $m$ is one compression of $m$ with the key as chaining value, counter 0, block length 64 and flags `CHUNK_START`, `CHUNK_END`, `ROOT` and `KEYED_HASH` @BLAKE3. The key's eight 32-bit words are little-endian. For example, in byte order,

#hextbl(
  header: ([Key], [Hexadecimal]),
  ($Kt(255, 0)$, data.tree-key-leaf-0),
)

= Test vector <app:vector>

This appendix is informative. The keys and notes are those of a transfer exported from the pinned implementation @Orchard. Its leaves and $anchor$ are computed with the tree hash of @sec:tree, which that implementation does not use yet (@sec:open). Its inputs have values 9 and 5, its outputs 7 and 6, and $vbal = 1$. Input 1 is of the external scope and input 2 of the internal scope. Field elements and scalars are integers in hexadecimal. Byte strings are in byte order.

The tree holds the two spent notes, at positions 0 and 1, and nothing else. So $sib_0$ of each input is the leaf of the other, and $sib_l = E$, the 32 zero bytes, for $1 <= l < 32$ (@sec:tree). The private inputs below, with these paths, determine every other value. For input 2 and output 2 only the private inputs and the results are listed.

#hextbl(
  ([Keys],),
  ..data.vector-keys,
  ([Input 1, with $internal = 0$, $v^old = 9$ and $pos = 0$],),
  ..data.vector-input,
  ([Input 2, with $internal = 1$, $v^old = 5$ and $pos = 1$],),
  ..data.vector-input-2,
  ([Output 1, with $v^new = 7$ and $rho^new = nf_1$],),
  ..data.vector-output,
  ([Output 2, with $v^new = 6$ and $rho^new = nf_2$],),
  ..data.vector-output-2,
  ([Other public inputs, with $vbal = 1$],),
  ..data.vector-public,
)

The public input string is 200 bytes with SHA-256 digest

#align(center, raw(data.public-digest))

= Notes for circuits <app:circuit>

This appendix is informative. Each item follows from @sec:definitions and @sec:statement. A circuit that omits one accepts a witness that does not satisfy the statement, or rejects one that does.

+ *Reductions.* $ToBase$ and $ToScalar$ return the remainder. For the modulus $n = q$ or $n = r$, the circuit has to show $toint(X) = k dot n + e$ over the integers, for a quotient $k$ and the result $e$ in $[0, n)$. A congruence alone is not enough.
+ *Canonical field elements.* Wherever a field element is hashed or compared, its bits are those of its representative below $q$. This covers $ak$, $nk$, $rho$, $psi$ and $cmx$, both coordinates of a point in $rep$, and the four field elements of the public input string, whose 256 bits are all compared.
+ *Private points.* $gd^old$ and $gd^new$ satisfy the curve equation. $pkd^new$ satisfies it or is $OO$. No point has a zero coordinate, so a pair of zeros can stand for $OO$.
+ *Parity.* Bit 255 of $rep((x, y))$ is the low bit of the representative of $y$ below $q$.
+ *Sinsemilla.* Both additions of every chunk carry the check that the $x$-coordinates differ. No separate check that an operand is the identity is needed. A circuit with complete additions, as in revision `a838768` of @PQZcash, accepts a witness with an exceptional message (decision 1 of @sec:open). The vector of @app:vector has none.
+ *Scalars.* $ask$, $rivke$, $rivki$ and $rcm$ range over $[0, r)$, $ivk$ over $[1, q)$ and the scalar of a nullifier over $[0, q)$. Each multiplication has to equal $[k] P$ over its whole range, including $k = 0$. Incomplete additions inside a multiplication are sound where the range of the scalar rules out their exceptional cases @PQZcash.
+ *Identities.* $akP = OO$ and $ivk = 0$ are rejected. A note commitment, and the sum in a nullifier, may be $OO$, and its extraction is then 0.
+ *Nullifier.* $Poseidon(nk, rho) + psi$ is reduced modulo $q$, not modulo $r$.
+ *Dummy inputs.* The test $v^old = 0$ is on all 64 bits, and it waives only @sec:st-merkle.
+ *Path.* $pos$ has exactly 32 bits. Bit $l$ orders the children at height $l$, under the key of `node.`$l$.
+ *Balance.* The two sides of @sec:st-value differ by less than $2^66$ in absolute value, so equality modulo $2^66$, with $vbal$ sign-extended, is equivalent. Equality modulo $2^64$ is not.

#bibliography("refs.yml", title: [References], style: "ieee")
