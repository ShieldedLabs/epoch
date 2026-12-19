//! The report `epoch-witness DIR` prints: generates the witness of the program `export-witness` wrote to `DIR`,
//! checks it, and reports where the time goes.
//!
//! It reads `DIR/program.bin` and `DIR/privates.bin`, takes from the latter the private inputs no
//! hint computes, and checks every hint against it. If `DIR/witness.bin` (Lean's witness) is
//! there, it checks the generated witness against it, word for word. Then it times each chip kind
//! alone, and generation at one thread and at eight, the median of seven runs.

use crate::chip::{Scratch, mask};
use crate::generate::{Timings, generate};
use crate::program::{Program, Region};

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .collect()
}

/// Microseconds per evaluation of `N` invocations of `region`, all with `inputs`.
fn time_lanes<const N: usize>(region: &Region, inputs: &[u64], runs: usize) -> f64 {
    let lanes: Vec<[u64; N]> = inputs.iter().map(|&v| [v; N]).collect();
    let (mut scratch, mut values) = (Scratch::<N>::default(), Vec::new());
    let t = std::time::Instant::now();
    for _ in 0..runs {
        region.evaluate::<N>(&lanes, &mut values, &mut scratch);
    }
    std::hint::black_box(&values);
    t.elapsed().as_secs_f64() * 1e6 / runs as f64
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

/// Generates the witness of the program in `dir`, checks it and reports its costs.
pub fn run(dir: &str) -> Result<(), String> {
    let read =
        |name: &str| std::fs::read(format!("{dir}/{name}")).map_err(|e| format!("{name}: {e}"));
    let mut program = Program::read(&read("program.bin")?)?;
    let prepare = std::time::Instant::now();
    program.prepare()?;
    if let Ok(bytes) = read("publics.bin") {
        let n = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize;
        program.public_values = (0..n)
            .map(|i| u64::from_le_bytes(bytes[4 + 32 * i..12 + 32 * i].try_into().unwrap()))
            .collect();
        println!("public values: {n} given");
    }
    let memoized = program.regions.iter().filter(|r| r.memo.is_some()).count();
    println!(
        "prepared: {memoized} chips memoized ({:.1} ms)",
        prepare.elapsed().as_secs_f64() * 1e3
    );
    let raw = read("privates.bin")?;
    let count = u32::from_le_bytes(raw[..4].try_into().unwrap()) as usize;
    // Each private value is four 64-bit words; private inputs are at most 64 bits wide.
    let lean_privates: Vec<u64> = (0..count)
        .map(|i| words(&raw[4 + 32 * i..4 + 32 * i + 8])[0])
        .collect();
    let invocations: usize = program.regions.iter().map(|r| r.invocations).sum();
    println!(
        "program: {} chips, {invocations} invocations, {} calls, {} private inputs, 2^{} words",
        program.regions.len(),
        program.calls.len(),
        program.private_widths.len(),
        program.word_log
    );

    let generated = crate::generate::generate_logged(&program, &lean_privates, true)?;
    // The generated witness, and each top-level hint's operation, arguments and value, for
    // checking in Lean (`export-joinsplit PART check DIR`).
    let mut out = Vec::with_capacity(generated.words.len() * 8);
    for w in &generated.words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    std::fs::write(format!("{dir}/generated.bin"), &out).map_err(|e| e.to_string())?;
    let mut log = Vec::new();
    log.extend_from_slice(&(generated.hint_log.len() as u32).to_le_bytes());
    for (id, args, value) in &generated.hint_log {
        log.extend_from_slice(&(*id as u32).to_le_bytes());
        program.private_hints[*id].as_ref().unwrap().op.encode(&mut log);
        log.extend_from_slice(&(args.len() as u32).to_le_bytes());
        for a in args {
            let d: Vec<u64> = a.iter_u64_digits().collect();
            for k in 0..8 {
                log.extend_from_slice(&d.get(k).copied().unwrap_or(0).to_le_bytes());
            }
        }
        for w in value {
            log.extend_from_slice(&w.to_le_bytes());
        }
    }
    std::fs::write(format!("{dir}/hints.bin"), &log).map_err(|e| e.to_string())?;
    let hinted = generated.hinted.iter().filter(|&&h| h).count();
    let wrong = (0..count)
        .filter(|&id| generated.hinted[id] && generated.privates[id] != Some(lean_privates[id]))
        .count();
    println!(
        "hints: {hinted} computed, {wrong} differ from Lean's; {} given",
        count - hinted
    );
    if let Ok(bytes) = read("witness.bin") {
        let lean = words(&bytes);
        let differ = lean
            .iter()
            .zip(&generated.words)
            .filter(|(a, b)| a != b)
            .count();
        println!("witness: {} words, {differ} differ from Lean's", lean.len());
        for region in &program.regions {
            let span = region.word_base..region.word_base + region.invocations * region.words();
            let n = span
                .filter(|&u| lean.get(u) != generated.words.get(u))
                .count();
            if n != 0 {
                println!("  chip {}: {n} words differ", region.name);
            }
        }
        if differ != 0 || lean.len() != generated.words.len() {
            return Err("the witness differs from Lean's".into());
        }
    } else {
        println!("witness: no witness.bin to check against");
    }
    println!("levels: {}", generated.levels);

    // Each chip kind's cost: one invocation alone, and eight in lockstep, with the inputs of its
    // first call. Table chips other than the first are the same kind.
    let mut single = vec![0.0f64; program.regions.len()];
    for (r, region) in program.regions.iter().enumerate() {
        if region.name.starts_with("table") && region.name != "table0" {
            continue;
        }
        let Some(call) = program.calls.iter().find(|c| c.region == r) else {
            continue;
        };
        let base = region.word_base + call.invocation * region.words();
        let frame = &generated.words[base..base + region.words()];
        let inputs: Vec<u64> = region
            .input_ids
            .iter()
            .map(|&id| {
                let (col, w) = (region.columns[id], region.widths[id]);
                let (word, bit) = (col / 64, col % 64);
                let mut v = frame[word] >> bit;
                if bit != 0 && bit + w as usize > 64 {
                    v |= frame[word + 1] << (64 - bit);
                }
                v & mask(w)
            })
            .collect();
        let one = time_lanes::<1>(region, &inputs, 200);
        single[r] = one;
        if region.memo.is_some() {
            continue;
        }
        let eight = time_lanes::<8>(region, &inputs, 50) / 8.0;
        let per = |us: f64| us * 1e3 / region.expressions.len() as f64;
        println!(
            "chip {}: {} expressions; one invocation {one:.1} us ({:.2} ns per expression), \
             eight in lockstep {eight:.1} us each ({:.2} ns)",
            region.name,
            region.expressions.len(),
            per(one),
            per(eight)
        );
    }
    // The levels' slowest calls, summed: what levels take with a thread for every call.
    if let Some(sch) = &program.schedule {
        let path: f64 = sch
            .by_level
            .iter()
            .map(|calls| {
                calls
                    .iter()
                    .map(|&i| single[program.calls[i].region])
                    .fold(0.0, f64::max)
            })
            .sum();
        println!("levels' slowest calls, summed: {:.2} ms", path / 1e3);
    }
    for threads in [1, 8] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .map_err(|e| e.to_string())?;
        let runs: Vec<Timings> = (0..7)
            .map(|_| {
                pool.install(|| generate(&program, &lean_privates))
                    .map(|g| g.timings)
            })
            .collect::<Result<_, _>>()?;
        let m = |f: fn(&Timings) -> f64| median(runs.iter().map(f).collect());
        println!(
            "threads {threads}: total {:.2} ms (setup {:.2}; walk: hints {:.2}, wiring {:.2}, chips {:.2}; fill after the walk {:.2}); {:.1} us per invocation",
            m(|t| t.total),
            m(|t| t.setup),
            m(|t| t.hints),
            m(|t| t.wiring),
            m(|t| t.chips),
            m(|t| t.fill),
            m(|t| t.total) * 1e3 / invocations as f64
        );
    }
    if wrong != 0 {
        return Err("hints differ from Lean's".into());
    }
    Ok(())
}
