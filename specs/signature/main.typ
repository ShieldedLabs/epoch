// Hash-based spend authorization signature.
// Build: typst compile main.typ   (or open in VS Code with Tinymist for live preview)

#import "notation.typ": *

// ---------- Document setup ----------
#set document(title: "Hash-based spend authorization signature")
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
  #text(17pt, weight: "bold")[Hash-based spend authorization signature] \
  #v(0.3em)
  #text(11pt)[Version 0 (draft)]
]

#outline(depth: 2)

= Introduction <sec:intro>

This document specifies a stateless hash-based signature scheme in the style of SPHINCS+, standardized as SLH-DSA @FIPS205, with BLAKE3 @BLAKE3 as its only primitive. It is the spend authorization signature of the hash-based shielded transaction statement @TxStatement, which verifies it inside a proof. It defines three functions:

#tbl(
  columns: (auto, 1fr),
  header: ([Function], [Properties]),
  [$KeyGen(sk) -> ak$], [Once per key. $sk$ is a 32-byte secret and $ak$ is 32 bytes.],
  [$Sign(sk, m) -> sigma$], [Stateless: signatures share no state except a count of them (@sec:sign). $m$ is 32 bytes and $sigma$ is 5,912 bytes. At most $2^20$ signatures per key.],
  [$Verify(ak, m, sigma)$], [Accepts or rejects, with the same 248 compressions for every signature (@sec:hashing).],
)

A few-time signature (FORS, forest of random subsets) signs the message. A two-layer tree of one-time signatures (WOTS, Winternitz one-time signatures) certifies the FORS key up to the public root.

This scheme was chosen for the cost of $Verify$ inside a proof. It may change for other reasons, such as support in hardware wallets. Inside the proof the signature is a private witness, so its size is not minimized. The parameters keep the number of hash calls in $Verify$ low and the same for every signature, subject to the cap and a key generation of bounded cost (@sec:alternatives). Four features differ from SLH-DSA (@sec:fips):

- *Target-sum one-time signatures* (WOTS+C @SPHINCSC). The signer searches for a counter that makes the message digits sum to a fixed $S$. There are no checksum chains, and $Verify$ walks exactly $ell(w - 1) - S$ chain steps per layer. A sum above the mean moves work from the verifier to the signer @KN25.
- *A forced FORS tree* (FORS+C @SPHINCSC). The signer searches for a randomizer that makes the last FORS index zero. That tree is omitted.
- *A cap of $2^20$ signatures per key, with two unequal layers.* The top tree is built once per key. A bottom tree is built per signature.
- *Trees of four children.* A tree node hashes up to four 16-byte children, one BLAKE3 block.

Version 0 fixes the parameters of @sec:params. Test vectors are to follow.

*Conventions.* The key words MUST, MUST NOT, SHOULD and MAY are to be interpreted as described in @RFC2119.

= Definitions <sec:definitions>

== Notation <sec:notation>

- $BB^b$ is the set of byte strings of length $b$. $cat$ is concatenation.
- Integers are little-endian. For an integer $0 <= x < 2^(8b)$, $LE_b (x)$ is its $b$-byte encoding.
- Bit $i$ of a byte string is bit $i mod 8$, least significant first, of byte $floor(i\/8)$. Bit $i$ of an integer $x$ is $floor(x \/ 2^i) mod 2$. Indices and digits are therefore read least significant bit first.
- $bits(X, i, c) = sum_(u=0)^(c-1) 2^u dot "bit"_(i+u)(X)$.
- $trunc_b (X)$ is the first $b$ bytes of $X$.

== Hashing <sec:hash>

$Bk(K, m)$ is the `keyed_hash` mode of @BLAKE3 with a 32-byte key and a 32-byte output. A _compression_ is one evaluation of the BLAKE3 compression function, the unit in which hashing work is counted below.

For a domain name $D$, an ASCII string, the domain key is
$ K_D = "BLAKE3"(mono("pqzcash.v0.") cat D) in BB^32 $
with BLAKE3 in its default mode and a 32-byte output. Its input is the 11 ASCII bytes `pqzcash.v0.` followed by the ASCII bytes of $D$, with no length prefix or terminator. The domain-separated hash is $Hd("D")(m) = Bk(K_D, m)$. This is the same construction as in @TxStatement.

The scheme uses the domains `sig.seed`, `sig.prf` and `sig.pkseed`. None of their keys ends in two zero bytes, and every key of the tweakable hash does (@sec:tweak), so no tweakable-hash key equals one of them, whatever public seed $P$ is. The secret keys $skseed$ and $skprf$ (@sec:keygen) are also $Bk$ keys. They are pseudorandom 32-byte values, so either equals a domain key or a tweakable-hash key only with negligible probability. An application that uses the same construction for other domains MUST NOT use a domain key that ends in two zero bytes.

= Parameters <sec:params>

#tbl(
  columns: (auto, auto, 1fr),
  align: (left, right, left),
  header: ([Symbol], [Value], [Meaning]),
  [$n$], [16], [Bytes per hash value],
  [$q_s$], [$2^20$], [Signature cap per key],
  [$k$], [12], [FORS trees. The last is forced and omitted.],
  [$t$], [12], [FORS tree height],
  [$h_0$], [8], [Height of a bottom tree (layer 0)],
  [$h_1$], [13], [Height of the top tree (layer 1)],
  [$w$], [4], [Chain positions, 0 to 3],
  [$ell$], [64], [Chains per one-time key],
  [$S$], [131], [Required digit sum],
)

There is one top tree with $2^13$ leaves. Each top leaf certifies one bottom tree. Each of the $2^21$ bottom leaves certifies one FORS key.
$Verify$ walks $ell(w - 1) - S = 61$ chain steps per layer.

= Tweakable hash <sec:tweak>

Every call of $Th$ and $Thw$ is keyed by the key's public seed $P in BB^16$ (@sec:keygen) and a hash address $"adrs" in BB^16$ (the ADRS of @FIPS205, unrelated to payment addresses), which is distinct for every call position within a key:
$ Thw(P, "adrs", m) = Bk(P cat "adrs", m), quad Th(P, "adrs", m) = trunc_16(Thw(P, "adrs", m)). $
A hash address encodes six fields:
$ "adrs" = LE_1("type") cat LE_1("layer") cat LE_4("tree") cat LE_2("keypair") cat LE_2(a) cat LE_4(b) cat mono("0x0000"). $
We write $[mono("TYPE"), "layer", "tree", "keypair", a, b]$ and omit trailing zero fields.

#tbl(
  columns: (auto, auto, 1fr, auto, 1fr),
  align: (right, left, left, left, left),
  header: ([Type], [Name], [Use], [$a$], [$b$]),
  [0], [`MSG`], [Message digest], [0], [0],
  [1], [`FORS_TREE`], [FORS leaf or node], [height], [index at that height, across all trees],
  [2], [`FORS_ROOTS`], [Compression of FORS roots], [0], [0],
  [3], [`WOTS_DIGEST`], [One-time signature digest], [0], [0],
  [4], [`WOTS_CHAIN`], [Chain step], [chain], [position],
  [5], [`WOTS_PK`], [Compression of chain ends], [0], [0],
  [6], [`TREE`], [Tree node], [height], [index at that height],
  [7], [`FORS_PRF`], [Secret FORS value], [0], [leaf index, across all trees],
  [8], [`WOTS_PRF`], [Secret chain start], [chain], [0],
)


= Key generation <sec:keygen>

$KeyGen(sk)$ returns $ak = P cat rt$, where
$ skseed = Hd("sig.seed")(sk), quad skprf = Hd("sig.prf")(sk), quad P = trunc_16(Hd("sig.pkseed")(sk)) $
with $Hd("D")$ as in @sec:hash, and $rt$ is the root of the top tree, defined as follows.

- *Chain start.* For layer $L$, tree $tau$, leaf $lambda$ and chain $i$:
  $x_0 = trunc_16(Bk(skseed, P cat ad("WOTS_PRF", L, tau, lambda, i)))$.
- *Chain.* $x_(j+1) = Th(P, ad("WOTS_CHAIN", L, tau, lambda, i, j), x_j)$ for $j = 0, 1, 2$. Write $x^((i))_j$ for position $j$ of chain $i$.
- *One-time public key.* $opk_(L,tau,lambda) = Th(P, ad("WOTS_PK", L, tau, lambda), x^((0))_3 cat dots cat x^((63))_3)$.
- *Tree.* In tree $(L, tau)$, the node at height 0 and index $lambda$ is $opk_(L,tau,lambda)$. For $z = 0, 2, dots$ with $z + 2 <= h_L$, the node at height $z + 2$ and index $u$ is $Th(P, ad("TREE", L, tau, 0, z + 2, u), v_0 cat v_1 cat v_2 cat v_3)$, where $v_c$ is the node at height $z$ with index $4u + c$. If $h_L$ is odd, the node at height $h_L$ and index 0 is $Th(P, ad("TREE", L, tau, 0, h_L, 0), v_0 cat v_1)$, where $v_c$ is the node at height $h_L - 1$ with index $c$. The root is the node at height $h_L$.
- *FORS secret.* For bottom leaf $(tau, lambda)$, tree $i < 11$ and leaf $j$:
  $f_(i,j) = trunc_16(Bk(skseed, P cat ad("FORS_PRF", 0, tau, lambda, 0, i dot 2^12 + j)))$.
- *FORS tree.* For bottom leaf $(tau, lambda)$ and tree $i < 11$, the node at height 0 and index $j$ is $Th(P, ad("FORS_TREE", 0, tau, lambda, 0, i dot 2^12 + j), f_(i,j))$. For $z = 0, 2, dots, 10$, the node at height $z + 2$ and index $u$ is $Th(P, ad("FORS_TREE", 0, tau, lambda, z + 2, i dot 2^(10-z) + u), v_0 cat v_1 cat v_2 cat v_3)$, where $v_c$ is the node of tree $i$ at height $z$ with index $4u + c$. The root $r_i$ is the node at height 12. The FORS public key of the bottom leaf is $Th(P, ad("FORS_ROOTS", 0, tau, lambda), r_0 cat dots cat r_10)$.
- *Authentication path.* In any of these trees, of height $h$, the authentication path of the leaf with index $j$ lists, for $z = 0, 2, dots$ with $z + 2 <= h$ in increasing order, three nodes at height $z$: the node whose index is $floor(j \/ 2^z)$ with its lowest bit flipped, then the nodes with indices $2v$ and $2v + 1$, where $v$ is $floor(j \/ 2^(z+1))$ with its lowest bit flipped. If $h$ is odd, it ends with the node at height $h - 1$ whose index is $floor(j \/ 2^(h-1))$ with its lowest bit flipped.
- *Root.* $rt$ is the root of tree $(L, tau) = (1, 0)$.

= Signature format <sec:format>

A signature on $m in BB^32$ is
$ sigma = (R, (s_i, fpath_i)_(i=0)^10, (ctr_L, (y^((i))_L)_(i=0)^63, path_L)_(L=0,1)). $

#tbl(
  columns: (auto, auto, 1fr),
  align: (left, right, left),
  header: ([Part], [Bytes], [Meaning]),
  [$R$], [16], [Message randomizer],
  [$s_i$], [16 each], [Revealed FORS secret in tree $i$],
  [$fpath_i$], [$18 dot 16$ each], [Its authentication path],
  [$ctr_L$], [4 each], [Counter of the one-time signature at layer $L$],
  [$y^((i))_L$], [16 each], [Value of chain $i$ at layer $L$],
  [$path_0$, $path_1$], [$12 dot 16$, $19 dot 16$], [Authentication paths in the bottom and top tree],
)

The total is 5,912 bytes. As a byte string,
$ sigma = & R cat s_0 cat fpath_0 cat dots cat s_10 cat fpath_10 \
  & cat LE_4(ctr_0) cat y^((0))_0 cat dots cat y^((63))_0 cat path_0 \
  & cat LE_4(ctr_1) cat y^((0))_1 cat dots cat y^((63))_1 cat path_1. $
An authentication path is its nodes concatenated in the order of @sec:keygen.

= Verification <sec:verify>

$Verify(ak, m, sigma)$ accepts if and only if every check below passes. Parse $ak = P cat rt$.

*Step 1: digest and indices.*
$ D_"msg" = Thw(P, ad("MSG"), R cat rt cat m). $
- FORS indices: $j_i = bits(D_"msg", 12 i, 12)$ for $i = 0, dots, 11$.
- Bottom leaf: $lambda = bits(D_"msg", 144, 8)$. Bottom tree: $tau = bits(D_"msg", 152, 13)$.
- *Check:* $j_11 = 0$.

*Step 2: FORS.* For each $i = 0, dots, 10$:
- $g_(i,0) = Th(P, ad("FORS_TREE", 0, tau, lambda, 0, i dot 2^12 + j_i), s_i)$.
- For $z = 0, 2, dots, 10$, let $u = floor(j_i \/ 2^(z+2))$ and let $p, p', p''$ be the next three nodes of $fpath_i$, all at height $z$. Then
  $g_(i,z+2) = Th(P, ad("FORS_TREE", 0, tau, lambda, z + 2, i dot 2^(10-z) + u), "quad")$,
  where $"pair" = g_(i,z) cat p$ if bit $z$ of $j_i$ is 0, and $p cat g_(i,z)$ otherwise, and $"quad" = "pair" cat p' cat p''$ if bit $z + 1$ of $j_i$ is 0, and $p' cat p'' cat "pair"$ otherwise.

The FORS public key is
$ M_0 = Th(P, ad("FORS_ROOTS", 0, tau, lambda), g_(0,12) cat dots cat g_(10,12)). $

*Step 3: one-time signature and tree, for $L = 0$ then $L = 1$.*
The position is $(tau_0, lambda_0) = (tau, lambda)$ at layer 0 and $(tau_1, lambda_1) = (0, tau)$ at layer 1.
- Digest: $delta = Th(P, ad("WOTS_DIGEST", L, tau_L, lambda_L), M_L cat LE_4(ctr_L))$.
- Digits: $a_i = bits(delta, 2 i, 2)$ for $i = 0, dots, 63$.
- *Check:* $sum_(i=0)^63 a_i = S$.
- Chains: for each $i$, set $x_(a_i) = y^((i))_L$ and compute $x_(j+1) = Th(P, ad("WOTS_CHAIN", L, tau_L, lambda_L, i, j), x_j)$ for $j = a_i, dots, 2$. Let $e_i = x_3$. A chain with $a_i = 3$ takes no step.
- Leaf: $c_0 = Th(P, ad("WOTS_PK", L, tau_L, lambda_L), e_0 cat dots cat e_63)$.
- Tree: for $z = 0, 2, dots$ with $z + 2 <= h_L$, let $u = floor(lambda_L \/ 2^(z+2))$ and let $p, p', p''$ be the next three nodes of $path_L$, all at height $z$. Then
  $c_(z+2) = Th(P, ad("TREE", L, tau_L, 0, z + 2, u), "quad")$,
  with pair and quad formed from $c_z$, $p$, $p'$, $p''$ and bits $z$ and $z + 1$ of $lambda_L$ as in Step 2. If $h_L$ is odd, let $p$ be the last node of $path_L$; then $c_(h_L) = Th(P, ad("TREE", L, tau_L, 0, h_L, 0), "pair")$, where $"pair" = c_(h_L - 1) cat p$ if bit $h_L - 1$ of $lambda_L$ is 0, and $p cat c_(h_L - 1)$ otherwise.
- $M_(L+1) = c_(h_L)$.

*Step 4.* *Check:* $M_2 = rt$.

= Signing <sec:sign>

$Sign(sk, m)$:

+ *Randomizer.* For $c = 0, 1, 2, dots$, compute $R_c = trunc_16(Bk(skprf, opt cat m cat LE_4(c)))$ and the digest $D_"msg"$ of Step 1 with $R = R_c$. Take the least $c$ for which $j_11 = 0$. $opt in BB^32$ is either 32 bytes chosen uniformly at random for this run, or $mono("0x00")^32$ for deterministic signing. A signer exposed to physical attack SHOULD use random $opt$, because deterministic signing lets an attacker repeat a computation exactly and so repeat a fault @Gen23.
+ *FORS.* Reveal $s_i = f_(i,j_i)$ with its authentication path for $i < 11$, and compute $M_0$.
+ *Layers.* For $L = 0, 1$: take $ctr_L$ to be the least non-negative integer for which the digits of Step 3 sum to $S$; set $y^((i))_L = x^((i))_(a_i)$; give the authentication path of leaf $lambda_L$ in tree $(L, tau_L)$; compute that tree's root, which is $M_(L+1)$.

*Requirements on the signer.* A signer that deviates from these can leak its key while producing valid signatures.

- $R$ and both counters MUST be computed by the signer as above. They MUST NOT be accepted from another party.
- $ctr_L$ MUST be the least valid counter, so that a one-time key signs only one digest.
- $rt$ MUST be a value the signer computed at key generation and has kept with integrity.
- The signer MAY take nodes of the top tree from an untrusted cache to form $path_1$. It MUST compute $M_0$ and $M_1$ itself.
- A computation fault can make a one-time key sign a second value, or reveal a chain value below the signed position, while the signature still verifies @CMP18 @Gen23. To prevent this, the signer MUST:
  + compute $M_0$ and $M_1$ each at least twice, independently, and compare the results before releasing any chain value that depends on them. A fault inside a tree can give a wrong root with a consistent authentication path, which verifies;
  + compute each $ctr_L$ at least twice, independently, and compare the results before releasing any chain value of layer $L$. A fault that makes the search pass over the least counter yields a larger counter that verifies, so the one-time key signs a second digest of the same $M_L$. Together with a fault-free signature on that $M_L$, this cuts the cost of a forgery under the one-time key to about $2^60$ hashes, and a forgery at the top layer forges for the whole key. Each top-layer key signs the same $M_1$ about $2^7$ times up to the cap, so the chances recur;
  + run $Verify(ak, m, sigma)$ on the complete signature and release nothing if it fails. This catches faults in digests, digits and revealed chain values.
  Neither duplicated computation detects a fault that repeats identically in both, and $Verify$ does not detect a fault that affects the signer and $Verify$ alike. The randomizer search needs no second computation: skipping the least $c$ gives another valid signature with a pseudorandom digest, as random $opt$ would, and it counts toward $q_s$.
- Every run of $Sign$ that releases any part of a signature counts toward $q_s$. The signer MUST count such runs for each key and MUST NOT knowingly exceed $q_s$. Approval of each run by the user limits the rate of signing, not the total. A count may be approximate after a restore from seed or across devices that share a key; security degrades gradually past $q_s$ (@sec:security).

= Security <sec:security>

The target is 128 bits against classical attacks, in the generic-attack convention of @KN25. Hash values are 16 bytes, so a generic quantum preimage search gives about 64 bits, which is NIST category 1, as for the 128-bit parameter sets of @FIPS205.

*Assumptions.* The scheme is intended to be unforgeable under chosen-message attack for up to $q_s$ signatures per key under the assumptions of the SPHINCS+C security theorem @SPHINCSC: PRF security of the secret-value and randomizer derivations, interleaved target-subset resilience of the message digest, the multi-target properties (SM-TCR, SM-PRE, SM-DSPR, SM-UD) of $Th$, and target collision resistance with a counter (S-TCR(+C)) of the one-time signature digest. The paper sketches the multi-instance WOTS+C step for layers of equal height, and does not analyse target-subset resilience with a forced index separately; the accounting below bounds it directly. Its trees are binary; its argument for a tree, a target collision of $Th$ at the first node where a forged path leaves the honest one, applies to nodes of four children. Two further assumptions are specific to this instantiation:
- The values $Hd("D")(sk)$ for $D$ in `sig.seed`, `sig.prf` and `sig.pkseed` are pseudorandom. Here $sk$ is the message under a public key, not the BLAKE3 key, so this is not the standard PRF assumption on keyed BLAKE3. An application that derives other values from $sk$ needs them to be jointly pseudorandom with its own derivations.
- $Th$ and $Thw$ put public, related keys $P cat "adrs"$ into BLAKE3's key input. Their properties need the BLAKE3 compression function to behave as an ideal function of that input, which is outside the claims @BLAKE3 makes for its keyed mode.

*Accounting.*

- *FORS.* After $q$ signatures, a fresh digest is a forgery if its bottom leaf was used $r$ times, its 11 indices are all among the revealed ones, and its forced index is zero. With $h = h_0 + h_1 = 21$:
  $ Pr["forgery per digest"] = 2^(-t) sum_(r >= 1) binom(q, r) 2^(-h r) (1 - 2^(-h))^(q - r) (1 - (1 - 2^(-t))^r)^(k-1). $
  This is $2^(-129.5)$ at $q = 2^20$.
- *One-time signatures.* All valid digit vectors have the same sum, so none dominates another. A forgery therefore needs a second preimage of the 128-bit digest $delta$ or a chain preimage.
- *Tweaks.* Every preimage or second-preimage target has its own $(P, "adrs")$ key.
- *Other terms.* The second-preimage terms of the tree, chain-end and FORS-root compressions, and the PRF terms, are each about $2^(-8n) = 2^(-128)$ per query. These set the level at 128 bits; the FORS term, $2^(-129.5)$, does not lower it.
- *Past the cap.* About 124.6 bits at $2^21$ signatures, 119.0 at $2^22$, 104.9 at $2^24$.
- *What counts.* Every signature released under the key, whether or not it is used. The cap does not matter for a key whose $sk$ is public, such as the key with $sk = mono("0x00")^32$ that the transaction statement allows for transactions that spend no note @TxStatement: its signatures protect nothing.

= Alternative parameters <sec:alternatives>

This section is informative. All options reach 128 bits with the same one-time signature. Counts are compressions. Sign is the expected cost of one computation, without the fault checks of @sec:sign, and Per key is the cost of key generation.

#tbl(
  columns: (auto, auto, auto, auto, auto, 1fr),
  align: (left, right, right, right, right, left),
  header: ([Option], [Cap], [Verify], [Sign], [Per key], [Structure]),
  [Version 0], [$2^20$], [248], [296k], [2.2M], [Layers 8 + 13, top cached; FORS 11+1 of height 12],
  [No cache], [$2^20$], [262], [524k], [140k], [Layers 9 + 9; FORS 13+1 of height 12],
  [Lowest verify], [$2^16$], [206], [79k], [8.9M], [One cached tree of height 15; FORS 19+1 of height 9],
  [Larger cap], [$2^24$], [264], [524k], [2.2M], [Layers 10 + 13, top cached; FORS 13+1 of height 12],
)

A lower digit sum moves work back to the verifier: $S = 124$ adds 14 compressions to $Verify$ and cuts the expected counter search from about 109k compressions to about 6k.
Reaching 230 compressions in $Verify$ at a cap of $2^20$ without a long key generation takes about 4 million compressions per signature.
For the structure without a cached top tree, a 192-bit security target costs about 2.3 times the compressions in $Verify$, and a 256-bit target about 3.3 times.

= Relation to FIPS 205 <sec:fips>

This section is informative. The scheme follows the structure of SLH-DSA @FIPS205: a few-time signature on the message, certified by a hypertree of one-time signatures, with Merkle authentication paths and a tweakable hash keyed by position. It differs as follows.

#tbl(
  columns: (1fr, 1.3fr),
  header: ([SLH-DSA], [This scheme]),
  [SHA-2 or SHAKE, with a 32-byte ADRS (22 bytes, compressed, for SHA-2)], [Keyed BLAKE3, keyed by $P cat "adrs"$ with a 16-byte ADRS (@sec:tweak)],
  [WOTS+, with checksum chains], [WOTS+C @SPHINCSC: the signer searches for a counter that fixes the digit sum at $S$, and there are no checksum chains],
  [FORS with $k$ trees], [FORS+C @SPHINCSC: the signer searches for a randomizer that makes the last index zero, and that tree is omitted],
  [A hypertree of several layers of equal height], [Two layers, of heights 8 and 13, with the top tree built once per key and cacheable],
  [Binary trees], [Trees of four children (@sec:keygen)],
  [Up to $2^64$ signatures per key], [A cap of $2^20$ (@sec:security)],
  [$sans("H")_"msg"$, a separate keyed hash], [One tweakable-hash call (`MSG`). The randomizer comes from $skprf$, with a counter searched for FORS+C],
  [A context string in the signed message], [None. The application separates messages: in @TxStatement a spending key signs only sighashes],
  [Indices read most significant bit first], [Indices and digits read least significant bit first (@sec:notation)],
)

The draft parameter sets of @SP800230, limited to $2^24$ signatures, were considered. They target small signatures and fast verification outside a proof, and their signing cost is impractical for a wallet.

// ---------- Appendix ----------
#counter(heading).update(0)
#set heading(numbering: "A.1", supplement: [Appendix])

= Hash calls in verification <sec:hashing>

This appendix is informative. It lists every hash call in $Verify$. Every call is a `keyed_hash` call of @BLAKE3 on a message of 1 to 1,024 bytes, which is a single chunk. A message of $b$ bytes is $ceil(b \/ 64)$ blocks, and each block is one compression. The key is $P cat "adrs"$, with the hash address type shown.

#tbl(
  columns: (auto, auto, 1fr, auto, auto, auto, auto),
  align: (left, left, left, right, right, right, right),
  header: ([Call], [Type], [Message], [Bytes], [Blocks], [Calls], [Count]),
  [Message digest], [`MSG`], [$R cat rt cat m$], [64], [1], [1], [1],
  [FORS leaf], [`FORS_TREE`], [$s_i$], [16], [1], [11], [11],
  [FORS node], [`FORS_TREE`], [quad], [64], [1], [66], [66],
  [FORS public key], [`FORS_ROOTS`], [11 roots], [176], [3], [1], [3],
  [One-time digest], [`WOTS_DIGEST`], [$M_L cat LE_4(ctr_L)$], [20], [1], [2], [2],
  [Chain step], [`WOTS_CHAIN`], [$x_j$], [16], [1], [122], [122],
  [One-time public key], [`WOTS_PK`], [64 chain ends], [1,024], [16], [2], [32],
  [Tree node], [`TREE`], [quad], [64], [1], [10], [10],
  [Top tree root], [`TREE`], [pair], [32], [1], [1], [1],
  [*Total*], [], [], [], [], [], [*248*],
)

#bibliography("refs.yml", title: [References], style: "ieee")
