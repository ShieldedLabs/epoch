//! Writes the chip system of a note commitment tree path of a given depth as JSON, for the Lean
//! proof, which checks it equals the system it proves sound. The statement's tree has depth 32.
//!
//! The leaf, the siblings and the position bits are private inputs and the root is public.
//! Layer `l` hashes under the key of domain `node.l`, as in the transaction statement.
//!
//! With a second path, it also writes a test vector: a leaf and path, the root the `blake3`
//! crate computes for them, and the public words and witness Rust generates. Lean checks its
//! specification gives the same root, its public input encoding gives the same words, and the
//! witness satisfies its system on them, so the system is satisfiable.

use epoch_arithmetization::statement::{StatementBuilder, Value};
use epoch_arithmetization::witness::{StatementInputs, StatementWitness};
use epoch_arithmetization_gadgets::blake3::Blake3;

/// The key of domain `node.{layer}`.
fn node_key(layer: usize) -> [u8; 32] {
    *blake3::hash(format!("pqzcash.v0.node.{layer}").as_bytes()).as_bytes()
}

/// The 8 little-endian words of 32 bytes.
fn words(bytes: &[u8; 32]) -> [u32; 8] {
    core::array::from_fn(|i| {
        u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().expect("4 bytes"))
    })
}

fn json_words<T: ToString>(words: &[T]) -> String {
    let items: Vec<String> = words.iter().map(T::to_string).collect();
    format!("[{}]", items.join(","))
}

fn main() -> std::io::Result<()> {
    let mut arguments = std::env::args().skip(1);
    let usage = "usage: export_merkle_path <depth> <chip system path> [<test vector path>]";
    let depth: usize = arguments.next().and_then(|d| d.parse().ok()).expect(usage);
    let system_path = arguments.next().expect(usage);
    let vector_path = arguments.next();

    let mut builder = StatementBuilder::new();
    let blake3 = Blake3::new(&mut builder);
    let keys: Vec<[Value; 8]> = (0..depth)
        .map(|layer| words(&node_key(layer)).map(|word| builder.constant(32, u64::from(word))))
        .collect();
    let leaf: [Value; 8] = builder.private_input(32);
    let path: Vec<([Value; 8], Value)> = (0..depth)
        .map(|_| (builder.private_input(32), builder.private_input::<1>(1)[0]))
        .collect();
    let root = blake3.merkle_root(&mut builder, &keys, leaf, &path);
    let root_ids = builder.public_output(&root);
    let statement = builder.finish();
    std::fs::write(system_path, statement.chip_system().to_json())?;

    let Some(vector_path) = vector_path else {
        return Ok(());
    };
    let mut bytes = vec![0_u8; 32 * (depth + 1)];
    blake3::Hasher::new()
        .update(b"merkle path test vector")
        .finalize_xof()
        .fill(&mut bytes);
    let node = |i: usize| -> [u8; 32] { bytes[32 * i..32 * i + 32].try_into().expect("32 bytes") };
    let leaf_bytes = node(0);
    let bits: Vec<bool> = (0..depth).map(|layer| layer % 3 != 1).collect();
    let mut inputs = StatementInputs::new(&statement);
    for (&value, word) in leaf.iter().zip(words(&leaf_bytes)) {
        inputs.set(value, u64::from(word));
    }
    let mut native = leaf_bytes;
    for (layer, &(sibling, bit)) in path.iter().enumerate() {
        let sibling_bytes = node(layer + 1);
        for (&value, word) in sibling.iter().zip(words(&sibling_bytes)) {
            inputs.set(value, u64::from(word));
        }
        inputs.set(bit, u64::from(bits[layer]));
        let message = if bits[layer] {
            [sibling_bytes, native].concat()
        } else {
            [native, sibling_bytes].concat()
        };
        native = *blake3::keyed_hash(&node_key(layer), &message).as_bytes();
    }
    let (witness, public) =
        StatementWitness::generate(&statement, &inputs).expect("the inputs are complete");
    statement
        .chip_system()
        .check(public.words(), witness.words())
        .expect("the witness satisfies the system");
    let public_words: Vec<String> = root_ids
        .iter()
        .map(|&id| public.value(id).to_string())
        .collect();
    let siblings: Vec<String> = (1..=depth).map(|i| json_words(&words(&node(i)))).collect();
    let bit_values: Vec<&str> = bits
        .iter()
        .map(|&bit| if bit { "true" } else { "false" })
        .collect();
    std::fs::write(
        vector_path,
        format!(
            "{{\"leaf\":{},\"bits\":[{}],\"siblings\":[{}],\"root\":{},\"publicWords\":[{}],\
             \"witness\":{}}}",
            json_words(&words(&leaf_bytes)),
            bit_values.join(","),
            siblings.join(","),
            json_words(&words(&native)),
            public_words.join(","),
            json_words(witness.words())
        ),
    )
}
