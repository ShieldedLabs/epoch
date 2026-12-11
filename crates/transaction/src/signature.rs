//! The spend authorization signature scheme of its specification, computed natively: key
//! generation, signing and verification.
//!
//! The statement's Spend authority relation is tested against [`verify`]. [`SigningKey::sign`]
//! is a reference signer for tests. It recomputes and verifies the signature before returning
//! it, but does not implement the fault countermeasures that the specification requires of a
//! production signer (computing `M_0`, `M_1` and each layer's counter twice).
//!
//! Every hash is `keyed_hash` of BLAKE3. A tweakable hash is keyed by `P ‖ adrs`. Values are
//! 16 bytes.

use zeroize::Zeroize;

/// A hash value: 16 bytes.
pub type Hash = [u8; 16];

/// FORS trees with a revealed leaf. A twelfth is forced to index 0 and omitted.
pub const FORS_TREES: usize = 11;
/// Height of a FORS tree.
pub const FORS_HEIGHT: usize = 12;
/// Height of a bottom tree (layer 0) and of the top tree (layer 1).
pub const LAYER_HEIGHTS: [usize; 2] = [8, 13];
/// Chains per one-time key.
pub const CHAINS: usize = 64;
/// Positions in a chain are 0 to `CHAIN_END`.
pub const CHAIN_END: u8 = 3;
/// The required digit sum of a one-time signature digest.
const DIGIT_SUM: u32 = 131;
/// The address types of the tweakable hash (signature specification, "Tweakable hash").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum AddressType {
    /// Message digest.
    Msg = 0,
    /// FORS leaf or node.
    ForsTree = 1,
    /// Compression of FORS roots.
    ForsRoots = 2,
    /// One-time signature digest.
    WotsDigest = 3,
    /// Chain step.
    WotsChain = 4,
    /// Compression of chain ends.
    WotsPk = 5,
    /// Hypertree node.
    Tree = 6,
    /// Secret FORS value.
    ForsPrf = 7,
    /// Secret chain start.
    WotsPrf = 8,
}

/// `LE_1(type) ‖ LE_1(layer) ‖ LE_4(tree) ‖ LE_2(keypair) ‖ LE_2(a) ‖ LE_4(b) ‖ 0x0000`.
fn address(kind: AddressType, layer: u8, tree: u32, keypair: u16, a: u16, b: u32) -> [u8; 16] {
    let mut adrs = [0; 16];
    adrs[0] = kind as u8;
    adrs[1] = layer;
    adrs[2..6].copy_from_slice(&tree.to_le_bytes());
    adrs[6..8].copy_from_slice(&keypair.to_le_bytes());
    adrs[8..10].copy_from_slice(&a.to_le_bytes());
    adrs[10..14].copy_from_slice(&b.to_le_bytes());
    adrs
}

/// `Thw(P, adrs, m)`: keyed BLAKE3 under `P ‖ adrs`.
fn tweak_hash_wide(seed: &Hash, adrs: &[u8; 16], message: &[u8]) -> [u8; 32] {
    let mut key = [0; 32];
    key[..16].copy_from_slice(seed);
    key[16..].copy_from_slice(adrs);
    *blake3::keyed_hash(&key, message).as_bytes()
}

/// `Th(P, adrs, m)`: the first 16 bytes of `Thw`.
fn tweak_hash(seed: &Hash, adrs: &[u8; 16], message: &[u8]) -> Hash {
    truncate(&tweak_hash_wide(seed, adrs, message))
}

fn truncate(value: &[u8; 32]) -> Hash {
    value[..16].try_into().expect("16 of 32 bytes")
}

/// `H_D(m)`: keyed BLAKE3 under `BLAKE3("pqzcash.v0." ‖ D)`.
fn domain_hash(name: &str, message: &[u8]) -> [u8; 32] {
    let key = blake3::Hasher::new()
        .update(crate::domain::DOMAIN_PREFIX)
        .update(name.as_bytes())
        .finalize();
    *blake3::keyed_hash(key.as_bytes(), message).as_bytes()
}

/// `bits(X, start, count)`: bits `start` onward of `X`, bit 0 the low bit of byte 0.
fn bits(x: &[u8], start: usize, count: usize) -> u32 {
    (0..count).fold(0, |value, t| {
        let bit = start + t;
        value | (u32::from((x[bit / 8] >> (bit % 8)) & 1) << t)
    })
}

/// The 64 two-bit digits of a one-time signature digest.
fn digits(digest: &Hash) -> [u8; CHAINS] {
    core::array::from_fn(|i| u8::try_from(bits(digest, 2 * i, 2)).expect("two bits"))
}

fn digit_sum(digits: &[u8; CHAINS]) -> u32 {
    digits.iter().map(|&a| u32::from(a)).sum()
}

/// `D = Thw(P, [MSG], R ‖ rt ‖ m)`.
fn message_digest(seed: &Hash, root: &Hash, randomizer: &Hash, message: &[u8; 32]) -> [u8; 32] {
    let mut digest_message = [0; 64];
    digest_message[..16].copy_from_slice(randomizer);
    digest_message[16..32].copy_from_slice(root);
    digest_message[32..].copy_from_slice(message);
    tweak_hash_wide(
        seed,
        &address(AddressType::Msg, 0, 0, 0, 0, 0),
        &digest_message,
    )
}

/// The position `(τ_L, λ_L)` of layer `layer`: `(τ, λ)` at layer 0 and `(0, τ)` at layer 1.
fn position(layer: usize, bottom_tree: u32, bottom_leaf: u32) -> (u32, u32) {
    if layer == 0 {
        (bottom_tree, bottom_leaf)
    } else {
        (0, bottom_tree)
    }
}

/// The pair `child ‖ sibling`, or `sibling ‖ child` if `bit` is 1.
fn pair(child: &Hash, sibling: &Hash, bit: u32) -> [u8; 32] {
    let (left, right) = if bit == 0 {
        (child, sibling)
    } else {
        (sibling, child)
    };
    let mut message = [0; 32];
    message[..16].copy_from_slice(left);
    message[16..].copy_from_slice(right);
    message
}

/// One layer of a signature: the one-time signature and the authentication path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerSignature {
    /// `ctr_L`.
    pub counter: u32,
    /// `y^(i)_L`: the value of each chain at its digit's position.
    pub chains: [Hash; CHAINS],
    /// The authentication path, from height 0 upward.
    pub path: Vec<Hash>,
}

/// A signature, in the parts of the signature specification's "Signature format".
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// `R`, the message randomizer.
    pub randomizer: Hash,
    /// For each FORS tree, the revealed secret `s_i` and its authentication path.
    pub fors: [(Hash, [Hash; FORS_HEIGHT]); FORS_TREES],
    /// Layers 0 and 1.
    pub layers: [LayerSignature; 2],
}

impl Zeroize for Signature {
    fn zeroize(&mut self) {
        self.randomizer.zeroize();
        for (secret, path) in &mut self.fors {
            secret.zeroize();
            path.zeroize();
        }
        for layer in &mut self.layers {
            layer.counter.zeroize();
            layer.chains.zeroize();
            layer.path.zeroize();
        }
    }
}

/// The values verification derives from a signature, whether or not it is valid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// `D`, the message digest.
    pub digest: [u8; 32],
    /// `j_0, …, j_11`.
    pub fors_indices: [u32; FORS_TREES + 1],
    /// `λ`, the bottom leaf.
    pub bottom_leaf: u32,
    /// `τ`, the bottom tree.
    pub bottom_tree: u32,
    /// `M_0`, `M_1`, `M_2`.
    pub roots: [Hash; 3],
    /// The digits of each layer's one-time signature digest.
    pub digits: [[u8; CHAINS]; 2],
}

impl Trace {
    /// The position `(τ_L, λ_L)` of layer `layer`.
    pub fn position(&self, layer: usize) -> (u32, u32) {
        position(layer, self.bottom_tree, self.bottom_leaf)
    }

    /// Whether every check of verification passes, given the public root `rt`.
    pub fn accepts(&self, root: &Hash) -> bool {
        self.fors_indices[FORS_TREES] == 0
            && self
                .digits
                .iter()
                .all(|layer| digit_sum(layer) == DIGIT_SUM)
            && &self.roots[2] == root
    }
}

/// Splits `ak` into the public seed `P` and the root `rt`.
fn split_key(verifying_key: &[u8; 32]) -> (Hash, Hash) {
    (
        verifying_key[..16].try_into().expect("16 bytes"),
        verifying_key[16..].try_into().expect("16 bytes"),
    )
}

/// The one-time signature digest of layer `layer` at `(τ_L, λ_L)` for root `root`.
fn wots_digest(seed: &Hash, layer: u8, tree: u32, leaf: u32, root: &Hash, counter: u32) -> Hash {
    let mut message = [0; 20];
    message[..16].copy_from_slice(root);
    message[16..].copy_from_slice(&counter.to_le_bytes());
    let adrs = address(AddressType::WotsDigest, layer, tree, keypair(leaf), 0, 0);
    tweak_hash(seed, &adrs, &message)
}

fn keypair(leaf: u32) -> u16 {
    u16::try_from(leaf).expect("a leaf index fits in 16 bits")
}

pub(crate) fn chain_step(
    seed: &Hash,
    layer: u8,
    tree: u32,
    leaf: u32,
    chain: usize,
    position: u8,
    value: &Hash,
) -> Hash {
    let adrs = address(
        AddressType::WotsChain,
        layer,
        tree,
        keypair(leaf),
        u16::try_from(chain).expect("64 chains"),
        u32::from(position),
    );
    tweak_hash(seed, &adrs, value)
}

fn wots_public_key(seed: &Hash, layer: u8, tree: u32, leaf: u32, ends: &[Hash; CHAINS]) -> Hash {
    let adrs = address(AddressType::WotsPk, layer, tree, keypair(leaf), 0, 0);
    tweak_hash(seed, &adrs, &ends.concat())
}

fn tree_node(
    seed: &Hash,
    layer: u8,
    tree: u32,
    height: usize,
    index: u32,
    message: &[u8; 32],
) -> Hash {
    let adrs = address(
        AddressType::Tree,
        layer,
        tree,
        0,
        u16::try_from(height).expect("small height"),
        index,
    );
    tweak_hash(seed, &adrs, message)
}

fn fors_node(seed: &Hash, tree: u32, leaf: u32, height: usize, index: u32, message: &[u8]) -> Hash {
    let adrs = address(
        AddressType::ForsTree,
        0,
        tree,
        keypair(leaf),
        u16::try_from(height).expect("small height"),
        index,
    );
    tweak_hash(seed, &adrs, message)
}

/// The bottom tree and leaf `(τ, λ)` that a message digest selects.
pub(crate) fn placement(digest: &[u8; 32]) -> (u32, u32) {
    (bits(digest, 152, 13), bits(digest, 144, 8))
}

/// Computes what verification derives from `signature` on `message` under `ak`.
pub fn trace(verifying_key: &[u8; 32], message: &[u8; 32], signature: &Signature) -> Trace {
    trace_at(verifying_key, message, signature, placement)
}

/// [`trace`], with `(τ, λ)` taken from the digest by `place` rather than by
/// [`placement`]. A test uses it to follow a signature made at another position.
pub(crate) fn trace_at(
    verifying_key: &[u8; 32],
    message: &[u8; 32],
    signature: &Signature,
    place: impl Fn(&[u8; 32]) -> (u32, u32),
) -> Trace {
    let (seed, root) = split_key(verifying_key);
    // Step 1.
    let digest = message_digest(&seed, &root, &signature.randomizer, message);
    let fors_indices: [u32; FORS_TREES + 1] = core::array::from_fn(|i| bits(&digest, 12 * i, 12));
    let (bottom_tree, bottom_leaf) = place(&digest);

    // Step 2.
    let fors_roots: Vec<Hash> = signature
        .fors
        .iter()
        .enumerate()
        .map(|(i, (secret, path))| {
            let tree_index = u32::try_from(i).expect("11 trees");
            let j = fors_indices[i];
            let mut node = fors_node(
                &seed,
                bottom_tree,
                bottom_leaf,
                0,
                (tree_index << 12) + j,
                secret,
            );
            for (z, sibling) in path.iter().enumerate() {
                let u = j >> (z + 1);
                let index = (tree_index << (11 - z)) + u;
                node = fors_node(
                    &seed,
                    bottom_tree,
                    bottom_leaf,
                    z + 1,
                    index,
                    &pair(&node, sibling, (j >> z) & 1),
                );
            }
            node
        })
        .collect();
    let roots_adrs = address(
        AddressType::ForsRoots,
        0,
        bottom_tree,
        keypair(bottom_leaf),
        0,
        0,
    );
    let mut roots = [[0; 16]; 3];
    roots[0] = tweak_hash(&seed, &roots_adrs, &fors_roots.concat());

    // Step 3.
    let mut layer_digits = [[0; CHAINS]; 2];
    for (layer, part) in signature.layers.iter().enumerate() {
        let (tree, leaf) = position(layer, bottom_tree, bottom_leaf);
        let layer_byte = u8::try_from(layer).expect("two layers");
        let d = wots_digest(&seed, layer_byte, tree, leaf, &roots[layer], part.counter);
        let a = digits(&d);
        let ends: [Hash; CHAINS] = core::array::from_fn(|i| {
            (a[i]..CHAIN_END).fold(part.chains[i], |value, position| {
                chain_step(&seed, layer_byte, tree, leaf, i, position, &value)
            })
        });
        let mut node = wots_public_key(&seed, layer_byte, tree, leaf, &ends);
        for (z, sibling) in part.path.iter().enumerate() {
            let u = leaf >> (z + 1);
            node = tree_node(
                &seed,
                layer_byte,
                tree,
                z + 1,
                u,
                &pair(&node, sibling, (leaf >> z) & 1),
            );
        }
        layer_digits[layer] = a;
        roots[layer + 1] = node;
    }
    Trace {
        digest,
        fors_indices,
        bottom_leaf,
        bottom_tree,
        roots,
        digits: layer_digits,
    }
}

/// `Verify(ak, m, σ)`. A path of the wrong length is not a signature.
pub fn verify(verifying_key: &[u8; 32], message: &[u8; 32], signature: &Signature) -> bool {
    let (_, root) = split_key(verifying_key);
    signature
        .layers
        .iter()
        .zip(LAYER_HEIGHTS)
        .all(|(layer, height)| layer.path.len() == height)
        && trace(verifying_key, message, signature).accepts(&root)
}

/// A signing key with its top tree, which key generation builds once. A reference signer for
/// tests, which makes witnesses: it does not implement the fault countermeasures the
/// specification requires of a production signer.
pub struct SigningKey {
    seed_secret: [u8; 32],
    prf_secret: [u8; 32],
    public_seed: Hash,
    /// The top tree's nodes, by height from the leaves up.
    top_tree: Vec<Vec<Hash>>,
}

impl Drop for SigningKey {
    fn drop(&mut self) {
        self.seed_secret.zeroize();
        self.prf_secret.zeroize();
    }
}

impl SigningKey {
    /// `KeyGen(sk)`. About 2.2 million compressions.
    pub fn generate(secret: &[u8; 32]) -> Self {
        let mut key = Self {
            seed_secret: domain_hash("sig.seed", secret),
            prf_secret: domain_hash("sig.prf", secret),
            public_seed: truncate(&domain_hash("sig.pkseed", secret)),
            top_tree: Vec::new(),
        };
        key.top_tree = key.tree(1, 0);
        key
    }

    /// `ak = P ‖ rt`.
    pub fn verifying_key(&self) -> [u8; 32] {
        let mut key = [0; 32];
        key[..16].copy_from_slice(&self.public_seed);
        key[16..].copy_from_slice(&self.top_tree[LAYER_HEIGHTS[1]][0]);
        key
    }

    fn secret_hash(&self, adrs: &[u8; 16]) -> Hash {
        let mut message = [0; 32];
        message[..16].copy_from_slice(&self.public_seed);
        message[16..].copy_from_slice(adrs);
        truncate(blake3::keyed_hash(&self.seed_secret, &message).as_bytes())
    }

    /// Chain `chain` of the one-time key at `(layer, tree, leaf)`, positions 0 to 3.
    fn chain(&self, layer: u8, tree: u32, leaf: u32, chain: usize) -> [Hash; 4] {
        let chain_index = u16::try_from(chain).expect("64 chains");
        let start = self.secret_hash(&address(
            AddressType::WotsPrf,
            layer,
            tree,
            keypair(leaf),
            chain_index,
            0,
        ));
        let mut values = [start; 4];
        for position in 0..CHAIN_END {
            let p = usize::from(position);
            values[p + 1] = chain_step(
                &self.public_seed,
                layer,
                tree,
                leaf,
                chain,
                position,
                &values[p],
            );
        }
        values
    }

    /// The nodes of tree `(layer, tree)`, by height from the leaves up. A leaf is a
    /// one-time public key.
    fn tree(&self, layer: u8, tree: u32) -> Vec<Vec<Hash>> {
        let height = LAYER_HEIGHTS[usize::from(layer)];
        let leaves: Vec<Hash> = (0..1_u32 << height)
            .map(|leaf| {
                let ends: [Hash; CHAINS] = core::array::from_fn(|i| {
                    self.chain(layer, tree, leaf, i)[usize::from(CHAIN_END)]
                });
                wots_public_key(&self.public_seed, layer, tree, leaf, &ends)
            })
            .collect();
        build_levels(leaves, height, |z, u, message| {
            tree_node(&self.public_seed, layer, tree, z + 1, u, message)
        })
    }

    /// The nodes of FORS tree `i` of bottom leaf `(tree, leaf)`, by height, and its secrets.
    fn fors_tree(&self, tree: u32, leaf: u32, i: usize) -> (Vec<Hash>, Vec<Vec<Hash>>) {
        let tree_index = u32::try_from(i).expect("11 trees");
        let secrets: Vec<Hash> = (0..1_u32 << FORS_HEIGHT)
            .map(|j| {
                let b = (tree_index << 12) + j;
                self.secret_hash(&address(AddressType::ForsPrf, 0, tree, keypair(leaf), 0, b))
            })
            .collect();
        let leaves = secrets
            .iter()
            .zip(0_u32..)
            .map(|(secret, j)| {
                fors_node(
                    &self.public_seed,
                    tree,
                    leaf,
                    0,
                    (tree_index << 12) + j,
                    secret,
                )
            })
            .collect();
        let levels = build_levels(leaves, FORS_HEIGHT, |z, u, message| {
            fors_node(
                &self.public_seed,
                tree,
                leaf,
                z + 1,
                (tree_index << (11 - z)) + u,
                message,
            )
        });
        (secrets, levels)
    }

    /// `Sign(sk, m)`, with randomness `extra` (`opt`; zero bytes sign deterministically).
    ///
    /// # Panics
    ///
    /// Panics if the signature it produces does not verify, which would be a bug.
    pub fn sign(&self, message: &[u8; 32], extra: &[u8; 32]) -> Signature {
        let signature = self.sign_with(
            message,
            extra,
            |digest| bits(digest, 12 * FORS_TREES, 12) == 0,
            |sum| sum == DIGIT_SUM,
            placement,
        );
        assert!(
            verify(&self.verifying_key(), message, &signature),
            "the signature verifies"
        );
        signature
    }

    /// Signing, with the rules as parameters: the first randomizer whose digest `D`
    /// satisfies `accept_digest`, in each layer the first counter whose digit sum satisfies
    /// `accept_sum`, and the position `(τ, λ) = place(D)`. [`sign`](Self::sign) passes the
    /// specification's rules; a test can pass others to make signatures that break them.
    pub(crate) fn sign_with(
        &self,
        message: &[u8; 32],
        extra: &[u8; 32],
        accept_digest: impl Fn(&[u8; 32]) -> bool,
        accept_sum: impl Fn(u32) -> bool,
        place: impl Fn(&[u8; 32]) -> (u32, u32),
    ) -> Signature {
        let seed = self.public_seed;
        let root = self.top_tree[LAYER_HEIGHTS[1]][0];
        // 1. The randomizer.
        let (randomizer, digest) = (0_u32..)
            .map(|c| {
                let mut prf_message = Vec::with_capacity(68);
                prf_message.extend_from_slice(extra);
                prf_message.extend_from_slice(message);
                prf_message.extend_from_slice(&c.to_le_bytes());
                let randomizer =
                    truncate(blake3::keyed_hash(&self.prf_secret, &prf_message).as_bytes());
                (
                    randomizer,
                    message_digest(&seed, &root, &randomizer, message),
                )
            })
            .find(|(_, digest)| accept_digest(digest))
            .expect("some counter gives an accepted digest");
        let (bottom_tree, bottom_leaf) = place(&digest);

        // 2. FORS.
        let mut fors_roots = Vec::with_capacity(FORS_TREES);
        let fors = core::array::from_fn(|i| {
            let j = bits(&digest, 12 * i, 12);
            let (secrets, levels) = self.fors_tree(bottom_tree, bottom_leaf, i);
            fors_roots.push(levels[FORS_HEIGHT][0]);
            let path =
                core::array::from_fn(|z| levels[z][usize::try_from((j >> z) ^ 1).expect("index")]);
            (secrets[usize::try_from(j).expect("index")], path)
        });
        let roots_adrs = address(
            AddressType::ForsRoots,
            0,
            bottom_tree,
            keypair(bottom_leaf),
            0,
            0,
        );
        let mut layer_root = tweak_hash(&seed, &roots_adrs, &fors_roots.concat());

        // 3. The two layers.
        let bottom = self.tree(0, bottom_tree);
        let layers = core::array::from_fn(|layer| {
            let (tree, leaf) = position(layer, bottom_tree, bottom_leaf);
            let layer_byte = u8::try_from(layer).expect("two layers");
            let digest_at = |c| digits(&wots_digest(&seed, layer_byte, tree, leaf, &layer_root, c));
            let counter = (0_u32..)
                .find(|&c| accept_sum(digit_sum(&digest_at(c))))
                .expect("some counter gives an accepted digit sum");
            let a = digest_at(counter);
            let chains =
                core::array::from_fn(|i| self.chain(layer_byte, tree, leaf, i)[usize::from(a[i])]);
            let levels = if layer == 0 { &bottom } else { &self.top_tree };
            let path = (0..LAYER_HEIGHTS[layer])
                .map(|z| levels[z][usize::try_from((leaf >> z) ^ 1).expect("index")])
                .collect();
            layer_root = levels[LAYER_HEIGHTS[layer]][0];
            LayerSignature {
                counter,
                chains,
                path,
            }
        });
        Signature {
            randomizer,
            fors,
            layers,
        }
    }
}

/// The levels of a binary tree above `leaves`, with `node(z, u, left ‖ right)` the node at
/// height `z + 1` and index `u`.
fn build_levels(
    leaves: Vec<Hash>,
    height: usize,
    node: impl Fn(usize, u32, &[u8; 32]) -> Hash,
) -> Vec<Vec<Hash>> {
    let mut levels = vec![leaves];
    for z in 0..height {
        let next = levels[z]
            .chunks_exact(2)
            .zip(0_u32..)
            .map(|(children, u)| node(z, u, &pair(&children[0], &children[1], 0)))
            .collect();
        levels.push(next);
    }
    levels
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Signatures consistent in every hash but breaking one rule: a last FORS index that is
    /// not 0, or a digit sum of 130 or 132. Verification rejects each.
    #[test]
    fn signatures_that_break_a_rule_are_rejected() {
        let key = SigningKey::generate(&[8; 32]);
        let message = [1; 32];
        let forced = |digest: &[u8; 32]| bits(digest, 12 * FORS_TREES, 12) == 0;
        for signature in [
            key.sign_with(
                &message,
                &[0; 32],
                |d| !forced(d),
                |sum| sum == DIGIT_SUM,
                placement,
            ),
            key.sign_with(
                &message,
                &[0; 32],
                forced,
                |sum| sum == DIGIT_SUM - 1,
                placement,
            ),
            key.sign_with(
                &message,
                &[0; 32],
                forced,
                |sum| sum == DIGIT_SUM + 1,
                placement,
            ),
        ] {
            assert!(!verify(&key.verifying_key(), &message, &signature));
        }
    }
}
