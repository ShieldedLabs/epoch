//! Proves and verifies a circuit exported by `lake exe export-circuit`, with the prover and
//! verifier of ShieldedLabs/epoch-joinsplit.
//!
//! `reference-prove DIR/NAME KEY PACKED OTHER [WORKERS [REPS [UNREAD]]]` reads the circuit from
//! `DIR/NAME.iwk`, the public words from `DIR/NAME.wit` and the private inputs from
//! `DIR/NAME.priv`. `KEY` and `PACKED` are BLAKE3 digests in hex, known beforehand and not
//! taken from the files. `KEY` is the circuit's identity: the digest of `DIR/NAME.vk`, which
//! `lake exe check-vk` checks. `PACKED` is the digest of
//! `DIR/NAME.iwk`, which `lake exe pack-iwk1` makes of those two: their verifier is pinned to
//! that, as the one file their loader reads, until it reads the key itself. That the packed file
//! has the key's constraints is for `reference-constraints` to test, and not checked here.
//!
//! `reference-prove digests DIR/NAME` prints the two digests of the files, for a circuit whose
//! digests are not committed: a measurement, which checks nothing of the circuit's identity.
//!
//! It fails unless a proof is made and verifies, the verifier rejects it for each public word
//! with a bit flipped and for bytes of the proof flipped, and `OTHER.iwk`, another circuit that
//! their prover takes under its own digest, is refused under `PACKED`.
//!
//! With `UNREAD`, the public words that no constraint reads, counted from 0 and separated by
//! commas, it also proves false statements: for each public word with a bit flipped, a proof is
//! made for the changed words, from the same private inputs. The prover or the verifier must
//! refuse it, but for the words of `UNREAD`, whose proofs must verify. The rejections above are of
//! an honest proof, and the transcript alone makes them, whatever the constraints are.
//!
//! The reference prover is pinned to one circuit. `setup.sh` applies `any-circuit.patch`, which
//! adds a constructor that takes the digest to pin and removes their verifier's check that a
//! proof's length is their circuit's modulo 32 (a proof's length depends on the circuit's
//! number of packets, so ours are refused by it). So this is not their verifier as published,
//! and nothing is claimed here of that prover's security on a circuit it was not made for:
//! this demonstrates that what is exported is a circuit their prover runs. Their outer argument
//! commits a domain of `2 ^ 21` words and takes a public prefix of whole pairs of words, so
//! export with `EPOCH_EXPORT_FOR_PROVER=1`; and their loader packs copies only for a circuit of
//! at least 4,096 checks. The times printed are of this machine; nothing is asserted of them.

use epoch_joinsplit::composition::{RecoveryCircuit, RecoveryKey};
use epoch_joinsplit::r1cs::KernelCircuit;
use std::time::Instant;

/// The digest of a packed file, in hex, as `PACKED` is given.
fn digest(kernel: &KernelCircuit) -> String {
    blake3::Hash::from_bytes(*kernel.digest())
        .to_hex()
        .to_string()
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    // `reference-prove digests DIR/NAME` prints the two digests of a circuit, to measure one
    // whose digests are not committed (`tools/measure.sh`).
    if let [mode, stem] = args.as_slice()
        && mode == "digests"
    {
        let key = std::fs::read(format!("{stem}.vk")).map_err(|e| format!("{stem}.vk: {e}"))?;
        let packed = digest(&KernelCircuit::load(format!("{stem}.iwk"))?);
        println!("{} {packed}", blake3::hash(&key).to_hex());
        return Ok(());
    }
    let [stem, key_digest, packed_digest, other, ..] = args.as_slice() else {
        return Err("usage: reference-prove DIR/NAME KEY PACKED OTHER [WORKERS [REPS [UNREAD]]]"
            .into());
    };
    let number = |i: usize, default: usize| match args.get(i) {
        Some(n) => n
            .parse::<usize>()
            .map(|n| n.max(1))
            .map_err(|_| format!("{n} is not a number")),
        None => Ok(default),
    };
    let (workers, reps) = (number(4, 1)?, number(5, 1)?);
    let unread = match args.get(6) {
        Some(list) => Some(
            list.split(',')
                .map(|n| n.parse().map_err(|_| format!("{n} is not a number")))
                .collect::<Result<Vec<usize>, _>>()?,
        ),
        None => None,
    };
    let read = |ext: &str| {
        std::fs::read(format!("{stem}.{ext}")).map_err(|e| format!("{stem}.{ext}: {e}"))
    };
    let identity = blake3::hash(&read("vk")?);
    if identity.to_hex().as_str() != key_digest {
        return Err(format!(
            "{stem}.vk has the digest {identity}, not the key's"
        ));
    }
    let kernel = KernelCircuit::load(format!("{stem}.iwk"))?;
    let public_words = kernel.layout().public_words;
    let witness = read("wit")?;
    let (chunks, rest) = witness.as_chunks::<8>();
    if !rest.is_empty() || chunks.len() != kernel.layout().num_words() {
        return Err(format!(
            "{stem}.wit has {} bytes, not the {} words of the circuit",
            witness.len(),
            kernel.layout().num_words()
        ));
    }
    let public: Vec<u64> = chunks[..public_words]
        .iter()
        .map(|&w| u64::from_le_bytes(w))
        .collect();
    let private = read("priv")?;
    let found = digest(&kernel);
    let circuit = RecoveryCircuit::compile_with(kernel, packed_digest)
        .map_err(|e| format!("{stem}.iwk, whose digest is {found}: {e}"))?;
    // Their prover takes the kernel it compiles, so the refusal loads `OTHER.iwk` again.
    let load_other = || KernelCircuit::load(format!("{other}.iwk"));
    let other_kernel = load_other()?;
    let own = digest(&other_kernel);
    RecoveryCircuit::compile_with(other_kernel, &own)
        .map_err(|e| format!("{other}.iwk is to be a circuit their prover takes: {e}"))?;
    if RecoveryCircuit::compile_with(load_other()?, packed_digest).is_ok() {
        return Err(format!(
            "{other}.iwk is taken under the digest of {stem}.iwk"
        ));
    }
    let key = RecoveryKey::new(&circuit);
    let prover = key.prover(workers)?;

    let mut proof = Vec::new();
    let (mut prove, mut verify) = (f64::MAX, f64::MAX);
    for _ in 0..reps {
        let start = Instant::now();
        proof = prover.prove(&public, &private)?;
        prove = prove.min(start.elapsed().as_secs_f64() * 1e3);
        let start = Instant::now();
        key.verify(&public, &proof)?;
        verify = verify.min(start.elapsed().as_secs_f64() * 1e3);
    }
    println!(
        "{stem}: proved and verified: {} bytes; {workers} workers, best of {reps}: prove \
         {prove:.1} ms, verify {verify:.2} ms",
        proof.len()
    );

    // The unit is not a public word of the circuit's: the public words follow it. Their verifier
    // refuses a unit that is not set.
    let mut wrong = public.clone();
    wrong[0] ^= 1;
    // Any other error would be the transcript's, which refuses every change of the words.
    match key.verify(&wrong, &proof) {
        Err(e) if e == "invalid public statement" => {}
        other => return Err(format!("the unit not set is not refused as such: {other:?}")),
    }
    wrong[0] = public[0];
    for word in 1..public_words {
        wrong[word] ^= 1 << (word % 64);
        if key.verify(&wrong, &proof).is_ok() {
            return Err(format!(
                "the proof verifies with public word {} changed",
                word - 1
            ));
        }
        wrong[word] = public[word];
    }
    if let Some(unread) = &unread {
        for word in 1..public_words {
            wrong[word] ^= 1 << (word % 64);
            let accepted = prover
                .prove(&wrong, &private)
                .is_ok_and(|proof| key.verify(&wrong, &proof).is_ok());
            if accepted != unread.contains(&(word - 1)) {
                return Err(format!(
                    "a proof made with public word {} changed: accepted={accepted}",
                    word - 1
                ));
            }
            wrong[word] = public[word];
        }
        println!("  false statements: a proof for each changed public word is refused, but for {unread:?}");
    }
    let step = (proof.len() / 64).max(1);
    let mut flipped = 0;
    for at in (0..proof.len()).step_by(step) {
        proof[at] ^= 1;
        if key.verify(&public, &proof).is_ok() {
            return Err(format!("the proof verifies with byte {at} changed"));
        }
        proof[at] ^= 1;
        flipped += 1;
    }
    println!("  refused under its digest: {other}.iwk");
    println!(
        "  rejected: the unit not set, each of {} public words with a bit flipped, and {flipped} bytes of the \
         proof flipped",
        public_words - 1
    );
    Ok(())
}
