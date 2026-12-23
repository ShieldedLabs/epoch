//! Compares the constraints the reference verifier holds for an exported circuit with those
//! Lean reads from its verifying key.
//!
//! `reference-constraints NAME.iwk LISTING` loads the circuit with the loader of
//! ShieldedLabs/epoch-joinsplit, lists its constraints, and fails unless the list is, byte for
//! byte, the one `lake exe check-vk list` wrote of `NAME.vk`. The Lean theorem is about the
//! system Lean reads from the key (`VK.readSystem`); this tests that `lake exe pack-iwk1` packed
//! that system into `NAME.iwk`, and that their loader reads it there.
//!
//! The rows listed are not the file's, but those of the compiled form their verifier
//! evaluates, found by evaluating it on one bit at a time. The copies are those of the packed
//! columns their verifier evaluates, where the circuit has the checks for them, and of the
//! table they are packed from. What is not compared is the verifier's own evaluation of either
//! at a random point, nor its moving of regions around its masks.

use epoch_joinsplit::r1cs::stored_matrix::StoredCsr;
use epoch_joinsplit::r1cs::{CircuitLayout, CopyColumn, KernelCircuit};

/// A copy check: its constant, and the bits it reads, each its lane, word and bit.
type Check = (u64, Vec<u64>);

fn push(out: &mut Vec<u8>, n: usize) {
    out.extend(
        u32::try_from(n)
            .expect("a number of the format")
            .to_le_bytes(),
    );
}

/// The pins of each row of one side of a chip.
///
/// The compiled form is evaluated on the unit alone, then on each word with a lane for each of
/// its bits, so once for each word: the words are shared out among threads, and each row is the
/// unit's pins followed by those of each thread's words in order.
fn rows(side: &StoredCsr, used: usize, packets: usize) -> Vec<Vec<usize>> {
    let mut rows = vec![Vec::new(); 64 * packets];
    side.forward()
        .emit_lanes(&vec![[0u64; 64]; used], 1, |packet, value| {
            for lane in (0..64).filter(|lane| value[0] >> lane & 1 == 1) {
                rows[64 * packet + lane].push(0);
            }
        });
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let share = used.div_ceil(threads).max(1);
    let parts: Vec<Vec<Vec<usize>>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..used)
            .step_by(share)
            .map(|first| {
                scope.spawn(move || {
                    let mut rows = vec![Vec::new(); 64 * packets];
                    let mut words = vec![[0u64; 64]; used];
                    for word in first..used.min(first + share) {
                        words[word] = std::array::from_fn(|bit| 1 << bit);
                        side.forward().emit_lanes(&words, 0, |packet, value| {
                            for (bit, value) in value.iter().enumerate() {
                                for lane in (0..64).filter(|lane| value >> lane & 1 == 1) {
                                    rows[64 * packet + lane].push(64 * word + bit + 1);
                                }
                            }
                        });
                        words[word] = [0; 64];
                    }
                    rows
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("a thread of rows"))
            .collect()
    });
    for part in parts {
        for (row, pins) in rows.iter_mut().zip(part) {
            row.extend(pins);
        }
    }
    rows
}

fn read(check: &mut Check, word: usize, source: usize, lane: usize, length: usize) {
    for i in 0..length {
        check
            .1
            .push(((lane + i) as u64) << 38 | (word as u64) << 6 | (source + i) as u64);
    }
}

/// The copy checks of the table the loader makes.
fn table(circuit: &CircuitLayout) -> Vec<Check> {
    let mut checks = Vec::new();
    for port in circuit.ports.iter() {
        let mut check = (port.const_mask, Vec::new());
        for &word in port.words {
            read(&mut check, word as usize, 0, 0, 64);
        }
        for run in port.runs.iter() {
            let [source, lane, length] = [run.src_bit, run.dst_lane, run.len].map(usize::from);
            read(&mut check, run.word as usize, source, lane, length);
        }
        checks.push(check);
    }
    checks
}

/// The copy checks of the packed columns, if the circuit has them.
fn packed(circuit: &CircuitLayout) -> Option<Vec<Check>> {
    let mut checks = vec![(0, Vec::new()); circuit.ports.len()];
    for (column, uses) in circuit.ports.columns()? {
        for (port, pair) in uses.pairs() {
            match column {
                CopyColumn::Unit(mask) => checks[port].0 ^= mask,
                CopyColumn::Run { source, lane, len } => {
                    let (source, lane, len) = (source as usize, lane as usize, len as usize);
                    read(
                        &mut checks[port],
                        2 * pair + source / 64,
                        source % 64,
                        lane,
                        len,
                    );
                }
            }
        }
    }
    Some(checks)
}

/// The constraints of the circuit without its copy checks, as Lean lists them.
fn constraints(circuit: &CircuitLayout) -> Vec<u8> {
    let mut out = Vec::new();
    for n in [
        circuit.public_words,
        circuit.word_log as usize,
        circuit.packet_log as usize,
        circuit.port_log as usize,
        circuit.groups.len(),
    ] {
        push(&mut out, n);
    }
    // Each chip's rows, found once however many groups invoke it.
    let mut chips: Vec<Option<Vec<u8>>> = vec![None; circuit.defs.len()];
    for group in &circuit.groups {
        let chip = &circuit.defs[group.chip_idx];
        for n in [
            chip.word_stride_log as usize,
            chip.packet_log as usize,
            group.invocations,
            group.word_base,
            group.packet_base,
        ] {
            push(&mut out, n);
        }
        let listed = chips[group.chip_idx].get_or_insert_with(|| {
            let mut listed = Vec::new();
            for side in [&chip.local_a, &chip.local_b, &chip.local_c] {
                for row in rows(side, chip.used_words, chip.packets()) {
                    push(&mut listed, row.len());
                    row.into_iter().for_each(|pin| push(&mut listed, pin));
                }
            }
            listed
        });
        out.extend_from_slice(listed);
    }
    out
}

/// The constraints of the circuit, listed by `constraints`, with the copy checks given, as Lean
/// lists them.
fn listing(constraints: &[u8], checks: Vec<Check>) -> Vec<u8> {
    let mut out = constraints.to_vec();
    push(&mut out, checks.len());
    for (constant, mut bits) in checks {
        bits.sort_unstable();
        // Two of one bit cancel.
        let mut kept: Vec<u64> = Vec::with_capacity(bits.len());
        for bit in bits {
            if kept.last() == Some(&bit) {
                kept.pop();
            } else {
                kept.push(bit);
            }
        }
        out.extend(constant.to_le_bytes());
        push(&mut out, kept.len());
        kept.iter().for_each(|bit| out.extend(bit.to_le_bytes()));
    }
    out
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [key, lean] = args.as_slice() else {
        return Err("usage: reference-constraints NAME.iwk LISTING".into());
    };
    let lean = std::fs::read(lean).map_err(|e| format!("{lean}: {e}"))?;
    let kernel = KernelCircuit::load(key)?;
    let circuit = kernel.layout();
    let constraints = constraints(circuit);
    let compare = |checks: Vec<Check>, whose: &str| {
        let ours = listing(&constraints, checks);
        if ours == lean {
            return Ok(());
        }
        let at = ours.iter().zip(&lean).take_while(|(x, y)| x == y).count();
        Err(format!(
            "{key}: the constraints with {whose} differ from Lean's at byte {at}"
        ))
    };
    compare(table(circuit), "the loader's copies")?;
    let columns = packed(circuit);
    let has_columns = columns.is_some();
    if let Some(columns) = columns {
        compare(columns, "the packed copies")?;
    }
    println!(
        "{key}: the loader's constraints are those Lean reads ({} bytes; packed copies: {})",
        lean.len(),
        if has_columns { "compared" } else { "none" }
    );
    Ok(())
}
