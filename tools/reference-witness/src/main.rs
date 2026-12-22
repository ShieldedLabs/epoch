//! Runs the witness generator of ShieldedLabs/epoch-joinsplit on a circuit exported by
//! `lake exe export-circuit`, and checks the export against it.
//!
//! `reference-witness [--native] [--padded] DIR/NAME [REPS]` reads `DIR/NAME.iwk` (the circuit, with each
//! chip's witness program), `DIR/NAME.wit` (the Lean witness, public words first) and
//! `DIR/NAME.priv` (the private inputs, as the bytes the generator takes). It fails unless:
//!
//! - the reference's witness equals the Lean one word for word and satisfies the circuit by
//!   the reference's own check;
//! - that check rejects the witness with a public bit flipped, with a set bit of a frame
//!   flipped, and with one frame replaced by another honest frame of the same chip. An export
//!   that lost constraints or copies accepts one of these. With `--padded`, the export is one
//!   made for the prover, whose last public word is padding: no constraint reads it, a
//!   verifier's caller gives it as zero, and it is not flipped;
//! - with `--native`, the witness filled by the native writers of `native.rs`, through the
//!   walk of `walk.rs`, is the same again, and at least one frame was a native writer's.
//!
//! A development tool: the times printed are medians of `REPS` runs on this machine, and
//! nothing is asserted of them.

mod native;
mod walk;

use epoch_joinsplit::r1cs::{CircuitLayout, KernelCircuit, WitnessGenerator};
use std::time::Instant;

/// The most mutations of one kind tried on one circuit: the reference's check is run for each.
const MUTATIONS: usize = 192;

fn median(mut times: Vec<f64>) -> f64 {
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

/// The mutations of an honest witness that a sound export rejects, each as a description and
/// the words it changes. Evenly spaced samples, at most `MUTATIONS` of each kind.
fn mutations(
    circuit: &CircuitLayout,
    honest: &[u64],
    padding: usize,
) -> Vec<(String, Vec<(usize, u64)>)> {
    let mut all = Vec::new();
    let spaced = |count: usize| {
        let step = count.div_ceil(MUTATIONS).max(1);
        (0..count).step_by(step)
    };
    // The unit is not the circuit's to constrain: the public words follow it.
    for bit in spaced(64 * (circuit.public_words - 1 - padding)) {
        let word = 1 + bit / 64;
        all.push((
            format!("bit {} of public word {}", bit % 64, word - 1),
            vec![(word, honest[word] ^ 1 << (bit % 64))],
        ));
    }
    for group in &circuit.groups {
        let chip = &circuit.defs[group.chip_idx];
        let stride = 1usize << chip.word_stride_log;
        let frame = |i: usize| group.word_base + i * stride;
        // A set bit is a bit of a vector the chip commits.
        let set: Vec<usize> = (0..64 * chip.used_words)
            .filter(|bit| honest[frame(0) + bit / 64] >> (bit % 64) & 1 == 1)
            .collect();
        for &bit in spaced(set.len()).map(|i| &set[i]) {
            let word = frame(0) + bit / 64;
            all.push((
                format!("bit {bit} of the first frame of {}", chip.name),
                vec![(word, honest[word] ^ 1 << (bit % 64))],
            ));
        }
        // Another honest frame in a frame's place satisfies the chip, and breaks its copies.
        let words = |i: usize| &honest[frame(i)..frame(i) + chip.used_words];
        if let Some(other) = (1..group.invocations).find(|&i| words(i) != words(0)) {
            all.push((
                format!("frame {other} of {} in place of its first", chip.name),
                (0..chip.used_words).map(|k| (frame(0) + k, honest[frame(other) + k])).collect(),
            ));
        }
    }
    all
}

fn main() -> Result<(), String> {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    let native = args.iter().any(|a| a == "--native");
    let padding = usize::from(args.iter().any(|a| a == "--padded"));
    args.retain(|a| a != "--native" && a != "--padded");
    let Some(stem) = args.first() else {
        return Err("usage: reference-witness [--native] [--padded] DIR/NAME [REPS]".into());
    };
    let reps: usize = match args.get(1) {
        Some(n) => n.parse().map_err(|_| "REPS is not a number")?,
        None => 1,
    };
    let reps = reps.max(1);
    let read = |ext: &str| {
        std::fs::read(format!("{stem}.{ext}")).map_err(|e| format!("{stem}.{ext}: {e}"))
    };
    let kernel = KernelCircuit::load(format!("{stem}.iwk"))?;
    let circuit = kernel.layout();
    let lean: Vec<u64> = read("wit")?
        .chunks_exact(8)
        .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
        .collect();
    let private = read("priv")?;
    if lean.len() != circuit.num_words() {
        return Err(format!(
            "the Lean witness has {} words, the circuit {}",
            lean.len(),
            circuit.num_words()
        ));
    }
    let public = &lean[..circuit.public_words];
    let differs = |words: &[u64], whose: &str| match (0..words.len()).find(|&i| words[i] != lean[i]) {
        Some(at) => Err(format!(
            "word {at} differs: {whose} {:#018x}, Lean {:#018x}",
            words[at], lean[at]
        )),
        None => Ok(()),
    };

    let mut words = vec![0u64; circuit.num_words()];
    let mut times = Vec::with_capacity(reps);
    for _ in 0..reps {
        let start = Instant::now();
        kernel.fill(public, &private, &mut words)?;
        times.push(start.elapsed().as_secs_f64() * 1e3);
    }
    circuit.check_satisfies(public, &words)?;
    differs(&words, "the reference computes")?;
    println!(
        "{stem}: {} frames, {} words: the reference's witness is the Lean witness and satisfies \
         the circuit; fill {:.4} ms (median of {reps})",
        circuit.nodes.len(),
        words.len(),
        median(times)
    );

    if padding > 0 && lean[circuit.public_words - 1] != 0 {
        return Err("the last public word is not zero: it is not padding".into());
    }
    let mutations = mutations(circuit, &lean, padding);
    for (what, changes) in &mutations {
        for &(word, value) in changes {
            words[word] = value;
        }
        if circuit.check_satisfies(&words[..circuit.public_words], &words).is_ok() {
            return Err(format!("the circuit accepts a witness with {what} changed"));
        }
        for &(word, _) in changes {
            words[word] = lean[word];
        }
    }
    println!("  {} mutations of the witness: all rejected", mutations.len());

    if native {
        let writers: Vec<_> = circuit.defs.iter().map(native::writer).collect();
        let mut frames = 0;
        for group in &circuit.groups {
            let chip = &circuit.defs[group.chip_idx];
            match writers[group.chip_idx] {
                Some(_) => frames += group.invocations,
                None => println!(
                    "  {}: no native writer for fingerprint {}",
                    chip.name,
                    native::fingerprint(chip)
                ),
            }
        }
        let mut times = Vec::with_capacity(reps);
        for _ in 0..reps {
            let start = Instant::now();
            walk::fill(circuit, &writers, public, &private, &mut words)?;
            times.push(start.elapsed().as_secs_f64() * 1e3);
        }
        differs(&words, "the native writers compute")?;
        if frames == 0 {
            return Err("no chip of the circuit has a native writer".into());
        }
        println!(
            "  native writers: {frames} of {} frames; the witness is the Lean witness; \
             fill {:.4} ms",
            circuit.nodes.len(),
            median(times)
        );
    }
    Ok(())
}
