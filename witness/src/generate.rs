//! The witness of a program: each call's inputs wired from earlier calls' vectors and private
//! inputs, its chip evaluated, and its committed vectors written where lowering places them; and
//! the private inputs hints compute, from the values they read.
//!
//! Almost all of a chip's work makes values only its constraints read. So generation is split:
//!
//! - The walk, on one thread, follows the program's dependencies level by level (a call's level
//!   is one more than the greatest level of the calls and hints whose values its inputs read). It
//!   computes the hints and runs each call's forward plan, which makes only the vectors other
//!   calls' inputs or hints' arguments read. Calls nothing reads are not in the walk.
//! - The fill evaluates every call in full, in groups of up to 8 invocations of one chip in
//!   lockstep, each group writing its own part of the witness. A group starts, on another
//!   thread, as soon as the walk has made its inputs; it first computes the hints only its calls
//!   read.
//!
//! Values the walk makes are written once (`OnceLock`), so fill groups read them while the walk
//! goes on.

use crate::chip::{Scratch, mask};
use crate::hints::{has_hints, hints};
use crate::program::{Program, Term, Var};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;

/// Where the time went, in milliseconds.
#[derive(Clone, Copy, Debug, Default)]
pub struct Timings {
    pub setup: f64,
    /// The walk through the levels: hints, wiring and the chips' forward plans.
    pub hints: f64,
    pub wiring: f64,
    pub chips: f64,
    /// The fill, beyond the walk: what it took after the walk ended.
    pub fill: f64,
    pub total: f64,
}

pub struct Generated {
    /// All `2 ^ word_log` words of the witness.
    pub words: Vec<u64>,
    /// Every private input's value: given, or computed by a hint.
    pub privates: Vec<Option<u64>>,
    /// Which private inputs hints computed.
    pub hinted: Vec<bool>,
    /// Each private input a top-level hint computed: its id, the hint's arguments as numbers,
    /// and the low 512 bits of what the hint computed.
    pub hint_log: Vec<(usize, Vec<num_bigint::BigUint>, crate::hint::HintValue)>,
    pub levels: usize,
    pub timings: Timings,
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// A group's lanes, and its committed vectors, vector-major with the lanes inside.
type GroupValues = (usize, Vec<u64>);

/// The committed vectors of the calls the walk has evaluated: each call's group's values,
/// vector-major with its lanes inside, its lane, and, where only the region's external vectors
/// are kept, each vector's place among them. Written once by the walk, read by the walk and by
/// fill tasks running beside it.
struct Outputs<'a> {
    at: Vec<OnceLock<CallOutputs<'a>>>,
}

/// A call's outputs: its group's values, its lane, and the places of the kept vectors.
type CallOutputs<'a> = (Arc<GroupValues>, usize, Option<&'a [u32]>);

impl Outputs<'_> {
    fn get(&self, call: usize, vector: usize) -> u64 {
        let (group, lane, index) =
            self.at[call].get().expect("a call's outputs read before the walk made them");
        let (lanes, values) = &**group;
        let k = index.map_or(vector, |index| index[vector] as usize);
        values[k * lanes + lane]
    }
}

/// Each private input's value, written once: given, or computed by a hint.
type Privates = [OnceLock<u64>];

fn evaluate_term(
    term: &Term,
    outputs: &Outputs<'_>,
    position: &[usize],
    privates: &Privates,
    publics: &[u64],
) -> Option<u64> {
    let mut v = term.constant;
    for p in &term.placements {
        let source = match p.var {
            Var::Call { call, vector } => outputs.get(position[call], vector),
            Var::Private(id) => *privates[id].get()?,
            Var::Public(id) => publics.get(id).copied().unwrap_or(0),
        };
        let bits = if p.source_low >= 64 {
            0
        } else {
            (source >> p.source_low) & mask(p.length)
        };
        v ^= if p.destination_low >= 64 {
            0
        } else {
            bits << p.destination_low
        };
    }
    Some(v & mask(term.width))
}

/// The private input a term is, if it is all of one.
fn whole_private(term: &Term) -> Option<usize> {
    match term.placements.as_slice() {
        [p] if p.source_low == 0 && p.destination_low == 0 && term.constant == 0 => match p.var {
            Var::Private(id) => Some(id),
            _ => None,
        },
        _ => None,
    }
}

thread_local! {
    static SCRATCH_1: std::cell::RefCell<Scratch<1>> = Default::default();
    static SCRATCH_2: std::cell::RefCell<Scratch<2>> = Default::default();
    static SCRATCH_4: std::cell::RefCell<Scratch<4>> = Default::default();
    static SCRATCH_8: std::cell::RefCell<Scratch<8>> = Default::default();
}

/// Runs `f` with this thread's scratch for `N` lanes.
fn with_scratch<const N: usize, R>(f: impl FnOnce(&mut Scratch<N>) -> R) -> R {
    fn run<S: 'static, T: 'static, R>(
        cell: &std::cell::RefCell<S>,
        f: impl FnOnce(&mut T) -> R,
    ) -> R {
        let mut s = cell.borrow_mut();
        let any: &mut dyn std::any::Any = &mut *s;
        f(any
            .downcast_mut::<T>()
            .expect("scratch of the requested width"))
    }
    match N {
        1 => SCRATCH_1.with(|c| run(c, f)),
        2 => SCRATCH_2.with(|c| run(c, f)),
        4 => SCRATCH_4.with(|c| run(c, f)),
        8 => SCRATCH_8.with(|c| run(c, f)),
        _ => f(&mut Scratch::default()),
    }
}

/// Evaluates the calls `group` (all of one region) with `N` lanes, returning `N` and the
/// committed vectors, vector-major with the lanes inside.
fn evaluate_group<const N: usize>(
    program: &Program,
    group: &[usize],
    inputs: &[&Vec<u64>],
    forward: bool,
) -> GroupValues {
    let region = &program.regions[program.calls[group[0]].region];
    let lanes: Vec<[u64; N]> = (0..region.input_ids.len())
        .map(|k| std::array::from_fn(|l| inputs[l.min(group.len() - 1)][k]))
        .collect();
    with_scratch::<N, _>(|scratch| match (&region.forward, forward) {
        // The forward plan: only the external vectors are kept.
        (Some(plan), true) => {
            let mut values = std::mem::take(&mut scratch.values);
            region.evaluate_plan::<N>(plan, &lanes, &mut values, scratch);
            let kept = region.external_ids.iter().flat_map(|&v| values[v]).collect();
            scratch.values = values;
            (N, kept)
        }
        _ => {
            let mut values = Vec::new();
            region.evaluate::<N>(&lanes, &mut values, scratch);
            (N, values.into_flattened())
        }
    })
}

/// Evaluates `group`'s calls at the lockstep width their number needs.
fn evaluate_any(
    program: &Program,
    group: &[usize],
    inputs: &[&Vec<u64>],
    forward: bool,
) -> GroupValues {
    match group.len() {
        1 => evaluate_group::<1>(program, group, inputs, forward),
        2 => evaluate_group::<2>(program, group, inputs, forward),
        3 | 4 => evaluate_group::<4>(program, group, inputs, forward),
        _ => evaluate_group::<8>(program, group, inputs, forward),
    }
}

/// Call `i`'s input vectors, in the order of its chip's input vectors.
fn wire(
    program: &Program,
    i: usize,
    outputs: &Outputs<'_>,
    position: &[usize],
    privates: &Privates,
) -> Result<Vec<u64>, String> {
    let c = &program.calls[i];
    let region = &program.regions[c.region];
    let mut v = vec![0u64; region.input_ids.len()];
    for (id, term) in &c.inputs {
        let k = region.input_index[*id]
            .ok_or_else(|| format!("call {}: vector {id} is not an input", c.number))?;
        v[k] = evaluate_term(term, outputs, position, privates, &program.public_values)
            .ok_or_else(|| format!("call {}: an input's private input is not known", c.number))?;
    }
    Ok(v)
}

/// A fill task: invocations `first..` (up to 8) of region `r`, whose inputs are known: the
/// deferred hints they read computed here, then each call evaluated in full and written into
/// `chunk`, its part of the witness.
#[allow(clippy::too_many_arguments)]
fn fill_task(
    program: &Program,
    sch: &Schedule,
    r: usize,
    first: usize,
    chunk: &mut [u64],
    outputs: &Outputs<'_>,
    position: &[usize],
    privates: &Privates,
    log_hints: bool,
    task_log: &Mutex<Vec<(usize, Vec<num_bigint::BigUint>, crate::hint::HintValue)>>,
) -> Result<(), String> {
    let region = &program.regions[r];
    let group: Vec<usize> = (first..first + chunk.len() / region.words())
        .map(|inv| sch.invocation_calls[r][inv])
        .collect();
    // Deferred private inputs these calls read, by their hints' jobs, written where every
    // private input is: no hint reads them, so their jobs read only what the walk made. Another
    // task computing the same job writes the same values.
    for &i in &group {
        for (_, term) in &program.calls[i].inputs {
            for pl in &term.placements {
                let Var::Private(id) = pl.var else { continue };
                if privates[id].get().is_some() {
                    continue;
                }
                let job = sch.deferred_job_of[id];
                if job == u32::MAX {
                    return Err(format!("private input {id} is read before it is known"));
                }
                let ids = &sch.deferred_jobs[job as usize];
                let h = program.private_hints[ids[0]].as_ref().unwrap();
                let limbs = h
                    .argument_ids
                    .iter()
                    .map(|&a| {
                        program.hint_arguments[a]
                            .iter()
                            .map(|t| {
                                evaluate_term(t, outputs, position, privates, &program.public_values)
                                    .map(|v| (v, t.width))
                                    .ok_or_else(|| format!("hint argument {a} reads an unknown value"))
                            })
                            .collect::<Result<Vec<_>, String>>()
                    })
                    .collect::<Result<Vec<Vec<_>>, String>>()?;
                let limbs: Vec<&[(u64, u32)]> = limbs.iter().map(|l| &l[..]).collect();
                let (values, log) = hint_job(program, ids, &limbs, log_hints);
                for (id, v) in values {
                    let _ = privates[id].set(v);
                }
                if log_hints {
                    task_log.lock().unwrap().extend(log);
                }
            }
        }
    }
    let inputs: Vec<Vec<u64>> = group
        .iter()
        .map(|&i| wire(program, i, outputs, position, privates))
        .collect::<Result<_, String>>()?;
    let ins: Vec<&Vec<u64>> = inputs.iter().collect();
    let (lanes, values) = evaluate_any(program, &group, &ins, false);
    for (lane, frame) in chunk.chunks_mut(region.words()).enumerate() {
        region.write_frame(&values, lanes, lane, frame);
    }
    Ok(())
}

/// Runs one wave of the walk's hint jobs, after evaluating the arguments first needed there:
/// on the walk's thread.
#[allow(clippy::too_many_arguments)]
fn run_wave(
    program: &Program,
    jobs: &[Vec<usize>],
    new_arguments: &[usize],
    outputs: &Outputs<'_>,
    position: &[usize],
    privates: &Privates,
    argument_values: &mut [Vec<(u64, u32)>],
    hint_log: &mut Vec<(usize, Vec<num_bigint::BigUint>, crate::hint::HintValue)>,
    log_hints: bool,
) -> Result<(), String> {
    for &a in new_arguments {
        argument_values[a] = program.hint_arguments[a]
            .iter()
            .map(|t| {
                evaluate_term(t, outputs, position, privates, &program.public_values)
                    .map(|v| (v, t.width))
                    .ok_or_else(|| format!("hint argument {a} reads an unknown value"))
            })
            .collect::<Result<_, String>>()?;
    }
    let values: &[Vec<(u64, u32)>] = argument_values;
    for ids in jobs {
        let limbs: Vec<&[(u64, u32)]> = program.private_hints[ids[0]]
            .as_ref()
            .unwrap()
            .argument_ids
            .iter()
            .map(|&a| &values[a][..])
            .collect();
        let (computed, log) = hint_job(program, ids, &limbs, log_hints);
        for (id, v) in computed {
            let _ = privates[id].set(v);
        }
        hint_log.extend(log);
    }
    Ok(())
}

/// What a job of hinted private inputs computes: each one's value, and with `log_hints` its
/// hint's arguments and value.
type HintJob = (
    Vec<(usize, u64)>,
    Vec<(usize, Vec<num_bigint::BigUint>, crate::hint::HintValue)>,
);

/// The hinted private inputs `ids`, which have the same arguments, whose limbs are `limbs`: a
/// value two of them share computed once, and a value's three residues for one width together.
fn hint_job(
    program: &Program,
    ids: &[usize],
    limbs: &[&[(u64, u32)]],
    log_hints: bool,
) -> HintJob {
    use crate::program::HintOp;
    let mut values = Vec::with_capacity(ids.len());
    let mut log = Vec::new();
    let mut last: Option<(usize, crate::hint::HintValue)> = None;
    let mut fixed: Option<crate::field::U256> = None;
    let mut residues: Vec<(u32, [u64; 3])> = Vec::new();
    let mut point: Option<(crate::hint::HintValue, crate::hint::HintValue)> = None;
    for &id in ids {
        let h = program.private_hints[id].as_ref().unwrap();
        let value = match (&h.op, last) {
            (_, Some((prev, v))) if h.same_as_previous && prev + 1 == id => v,
            (HintOp::MultiplyPointX | HintOp::MultiplyPointY, _) => {
                let (x, y) = *point.get_or_insert_with(|| {
                    let narrow = limbs.iter().all(|l| l.iter().map(|&(_, w)| w).sum::<u32>() <= 256);
                    if narrow && limbs.len() == 3 {
                        let a: Vec<_> =
                            limbs.iter().map(|l| crate::hint::number_fixed(l.iter().copied())).collect();
                        let p = crate::hint::words(&crate::hints::prime());
                        let p = [p[0], p[1], p[2], p[3]];
                        let (x, y) = crate::field::multiply_point(&a[0], &a[1], &a[2], &p);
                        (crate::hint::widen(x), crate::hint::widen(y))
                    } else {
                        let a: Vec<_> =
                            limbs.iter().map(|l| crate::hint::number(l.iter().copied())).collect();
                        let (x, y) = crate::hint::multiply_point(&a[0], &a[1], &a[2]);
                        (crate::hint::words(&x), crate::hint::words(&y))
                    }
                });
                if h.op == HintOp::MultiplyPointX { x } else { y }
            }
            (HintOp::Fold(j) | HintOp::Cyclic(j) | HintOp::Negacyclic(j), _) if h.fast => {
                let triple = match residues.iter().find(|(k, _)| k == j) {
                    Some(&(_, t)) => t,
                    None => {
                        let x = *fixed.get_or_insert_with(|| {
                            crate::hint::number_fixed(limbs[0].iter().copied())
                        });
                        let t = crate::field::residues(&x, *j);
                        residues.push((*j, t));
                        t
                    }
                };
                let k = match h.op {
                    HintOp::Fold(_) => 0,
                    HintOp::Cyclic(_) => 1,
                    _ => 2,
                };
                crate::hint::widen([triple[k], 0, 0, 0])
            }
            _ => crate::hint::compute_prepared(&h.template, h.fast, limbs),
        };
        last = Some((id, value));
        values.push((id, crate::hint::bits(&value, h.low, program.private_widths[id])));
        if log_hints {
            let args = limbs.iter().map(|l| crate::hint::number(l.iter().copied())).collect();
            log.push((id, args, value));
        }
    }
    (values, log)
}

/// The level of private input `id`, which a hint computes: one more than every call its terms
/// read, and at least every hinted private input's they read. `reader` is the first call that
/// reads it: a call its hint reads must come before.
fn hinted_level(
    program: &Program,
    id: usize,
    reader: usize,
    level: &[usize],
    position: &[usize],
    private_level: &mut [Option<usize>],
) -> Result<usize, String> {
    if let Some(l) = private_level[id] {
        return Ok(l);
    }
    let h = program.private_hints[id].as_ref().unwrap();
    let mut l = 0;
    for t in h.arguments.iter().flatten() {
        for pl in &t.placements {
            match pl.var {
                Var::Call { call, .. } => {
                    let k = position[call];
                    if k >= reader {
                        return Err(format!("private input {id}: its hint reads call {call}, not before it"));
                    }
                    l = l.max(level[k] + 1);
                }
                Var::Private(j) if program.private_hints[j].is_some() => {
                    if j >= id {
                        return Err(format!("private input {id}: its hint reads private input {j}"));
                    }
                    l = l.max(hinted_level(program, j, reader, level, position, private_level)?);
                }
                _ => {}
            }
        }
    }
    private_level[id] = Some(l);
    Ok(l)
}

/// A wave of the walk's hint jobs, each the private inputs of one job, and the hint arguments
/// first needed in it.
pub type WalkWave = (Vec<Vec<usize>>, Vec<usize>);

/// What generation does in what order, which depends on the program alone: each call's position,
/// which call's chip hints compute each private input, and the calls and hinted private inputs
/// of each level. `Program::prepare` computes it once.
pub struct Schedule {
    pub position: Vec<usize>,
    pub producer: Vec<Option<usize>>,
    pub chip_hints: Vec<bool>,
    pub levels: usize,
    pub by_level: Vec<Vec<usize>>,
    /// Each level's hinted private inputs, in waves that may run in parallel (a wave reads no
    /// private input a later wave of its level computes), each wave in jobs: the private inputs
    /// with the same arguments, in order.
    pub privates_by_level: Vec<Vec<Vec<Vec<usize>>>>,
    /// For each region, the call of each invocation.
    pub invocation_calls: Vec<Vec<usize>>,
    /// Each level's waves of the walk's hint jobs (those with a private input not deferred), with
    /// the hint arguments first needed in each.
    pub walk_waves: Vec<Vec<WalkWave>>,
    /// Which private inputs a hint computes, and the others: the given ones.
    pub hinted: Vec<bool>,
    pub given: Vec<usize>,
    /// The fill's tasks, each up to 8 invocations of one region (region, first invocation),
    /// by the level after which their calls' inputs are known.
    pub fill_by_level: Vec<Vec<(usize, usize)>>,
    /// Hint jobs of only deferred private inputs, which fill tasks compute, and each such
    /// input's job.
    pub deferred_jobs: Vec<Vec<usize>>,
    pub deferred_job_of: Vec<u32>,
}

/// The schedule of `program`.
pub fn schedule(program: &Program) -> Result<Schedule, String> {
    let calls = &program.calls;
    let max_number = calls.iter().map(|c| c.number).max().unwrap_or(0);
    let mut position = vec![usize::MAX; max_number + 1];
    for (i, c) in calls.iter().enumerate() {
        position[c.number] = i;
    }
    // The call whose hints compute each private input: the first that reads it, if its chip
    // has hints.
    let chip_hints: Vec<bool> = program.regions.iter().map(|r| has_hints(&r.name)).collect();
    let mut producer = vec![None; program.private_widths.len()];
    let mut seen = vec![false; program.private_widths.len()];
    for (i, c) in calls.iter().enumerate() {
        for (_, term) in &c.inputs {
            for pl in &term.placements {
                if let Var::Private(id) = pl.var
                    && !seen[id]
                {
                    seen[id] = true;
                    if chip_hints[c.region] {
                        producer[id] = Some(i);
                    }
                }
            }
        }
    }
    let top_hinted = |id: usize| program.private_hints[id].is_some();
    // Levels. A private input a hint computes is computed at the start of the level after the
    // calls its terms read; a call comes at or after the levels of the private inputs it reads.
    let mut level = vec![0usize; calls.len()];
    let mut private_level: Vec<Option<usize>> = vec![None; program.private_widths.len()];
    for (i, c) in calls.iter().enumerate() {
        let mut l = 0;
        for (_, term) in &c.inputs {
            for pl in &term.placements {
                match pl.var {
                    Var::Call { call, .. } => l = l.max(level[position[call]] + 1),
                    Var::Private(id) => {
                        if let Some(j) = producer[id]
                            && j != i
                        {
                            l = l.max(level[j] + 1);
                        }
                        if top_hinted(id) {
                            let pl = hinted_level(program, id, i, &level, &position,
                                &mut private_level)?;
                            l = l.max(pl);
                        }
                    }
                    Var::Public(_) => {}
                }
            }
        }
        level[i] = l;
    }
    // Hinted private inputs no call reads: computed after every call they read.
    for id in 0..program.private_widths.len() {
        if top_hinted(id) && private_level[id].is_none() {
            hinted_level(program, id, calls.len(), &level, &position, &mut private_level)?;
        }
    }
    let levels = level
        .iter()
        .chain(private_level.iter().flatten())
        .max()
        .map_or(0, |l| l + 1);
    // Waves: a hinted private input after every one of its level it reads. Jobs: the inputs of
    // one wave with the same arguments, which read them once.
    let mut wave_of = vec![0usize; program.private_widths.len()];
    let mut privates_by_level: Vec<Vec<Vec<Vec<usize>>>> = vec![Vec::new(); levels];
    let mut job_of: Vec<std::collections::HashMap<(usize, Vec<usize>), usize>> =
        vec![Default::default(); levels];
    for (id, l) in private_level.iter().enumerate() {
        let Some(l) = *l else { continue };
        let h = program.private_hints[id].as_ref().unwrap();
        let wave = h
            .arguments
            .iter()
            .flatten()
            .flat_map(|t| &t.placements)
            .filter_map(|pl| match pl.var {
                Var::Private(j) if private_level[j] == Some(l) => Some(wave_of[j] + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        wave_of[id] = wave;
        let waves = &mut privates_by_level[l];
        if waves.len() <= wave {
            waves.resize(wave + 1, Vec::new());
        }
        let key = (wave, h.argument_ids.clone());
        match job_of[l].get(&key) {
            Some(&k) => waves[wave][k].push(id),
            None => {
                job_of[l].insert(key, waves[wave].len());
                waves[wave].push(vec![id]);
            }
        }
    }
    let mut invocation_calls: Vec<Vec<usize>> =
        program.regions.iter().map(|r| vec![usize::MAX; r.invocations]).collect();
    for (i, c) in calls.iter().enumerate() {
        invocation_calls[c.region][c.invocation] = i;
    }
    let mut by_level: Vec<Vec<usize>> = vec![Vec::new(); levels];
    for (i, &l) in level.iter().enumerate() {
        by_level[l].push(i);
    }
    let mut fill_by_level: Vec<Vec<(usize, usize)>> = vec![Vec::new(); levels];
    for (r, region) in program.regions.iter().enumerate() {
        for first in (0..region.invocations).step_by(8) {
            let last = (first + 8).min(region.invocations);
            let ready = (first..last).map(|inv| level[invocation_calls[r][inv]]).max().unwrap_or(0);
            fill_by_level[ready].push((r, first));
        }
    }
    let deferred = |id: usize| program.deferred_private.get(id).copied().unwrap_or(false);
    let mut deferred_jobs: Vec<Vec<usize>> = Vec::new();
    let mut deferred_job_of = vec![u32::MAX; program.private_widths.len()];
    for ids in privates_by_level.iter().flatten().flatten() {
        if ids.iter().all(|&id| deferred(id)) {
            for &id in ids {
                deferred_job_of[id] = deferred_jobs.len() as u32;
            }
            deferred_jobs.push(ids.clone());
        }
    }
    let hinted: Vec<bool> = (0..program.private_widths.len())
        .map(|id| producer[id].is_some() || program.private_hints[id].is_some())
        .collect();
    let mut seen_argument = vec![false; program.hint_arguments.len()];
    let walk_waves: Vec<Vec<WalkWave>> = privates_by_level
        .iter()
        .map(|waves| {
            waves
                .iter()
                .map(|wave| {
                    let jobs: Vec<Vec<usize>> =
                        wave.iter().filter(|ids| ids.iter().any(|&id| !deferred(id))).cloned().collect();
                    let mut first = Vec::new();
                    for ids in &jobs {
                        for &a in &program.private_hints[ids[0]].as_ref().unwrap().argument_ids {
                            if !seen_argument[a] {
                                seen_argument[a] = true;
                                first.push(a);
                            }
                        }
                    }
                    (jobs, first)
                })
                .collect()
        })
        .collect();
    let given: Vec<usize> = (0..hinted.len()).filter(|&id| !hinted[id]).collect();
    Ok(Schedule {
        position,
        producer,
        chip_hints,
        levels,
        by_level,
        privates_by_level,
        invocation_calls,
        walk_waves,
        hinted,
        given,
        fill_by_level,
        deferred_jobs,
        deferred_job_of,
    })
}

/// The witness of `program`, with the private inputs that no hint computes taken from `given`.
pub fn generate(program: &Program, given: &[u64]) -> Result<Generated, String> {
    generate_logged(program, given, false)
}

/// `generate`, with every top-level hint's arguments and value recorded if `log_hints`.
pub fn generate_logged(
    program: &Program,
    given: &[u64],
    log_hints: bool,
) -> Result<Generated, String> {
    let mut hint_log: Vec<(usize, Vec<num_bigint::BigUint>, crate::hint::HintValue)> = Vec::new();
    let start = Instant::now();
    let p = crate::hints::prime();
    let computed;
    let sch = match &program.schedule {
        Some(sch) => sch,
        None => {
            computed = schedule(program)?;
            &computed
        }
    };
    let calls = &program.calls;
    let (position, chip_hints) = (&sch.position, &sch.chip_hints);
    let levels = sch.levels;
    let by_level = &sch.by_level;
    // Each hint argument's limbs, once evaluated.
    let mut argument_values: Vec<Vec<(u64, u32)>> = vec![Vec::new(); program.hint_arguments.len()];
    let privates: Vec<OnceLock<u64>> =
        (0..program.private_widths.len()).map(|_| OnceLock::new()).collect();
    for &id in &sch.given {
        let _ = privates[id].set(given.get(id).copied().unwrap_or(0));
    }
    let hinted = sch.hinted.clone();
    let outputs = Outputs {
        at: (0..calls.len()).map(|_| OnceLock::new()).collect(),
    };
    let mut words = vec![0u64; 1 << program.word_log];
    let mut t = Timings {
        setup: ms(start),
        ..Timings::default()
    };
    let deferred_call = |i: usize| program.deferred_call.get(i).copied().unwrap_or(false);
    // Each fill task's part of the witness, given to the task when it starts.
    let mut chunks: std::collections::HashMap<(usize, usize), &mut [u64]> = Default::default();
    {
        let mut order: Vec<usize> = (0..program.regions.len()).collect();
        order.sort_by_key(|&r| program.regions[r].word_base);
        let mut rest: &mut [u64] = &mut words;
        let mut at = 0usize;
        for &r in &order {
            let region = &program.regions[r];
            let size = region.invocations * region.words();
            let (_, after) = std::mem::take(&mut rest).split_at_mut(region.word_base - at);
            let (mine, after) = after.split_at_mut(size);
            rest = after;
            at = region.word_base + size;
            for (k, chunk) in mine.chunks_mut(8 * region.words()).enumerate() {
                chunks.insert((r, 8 * k), chunk);
            }
        }
    }
    let failure: Mutex<Option<String>> = Mutex::new(None);
    let task_log: Mutex<Vec<(usize, Vec<num_bigint::BigUint>, crate::hint::HintValue)>> =
        Mutex::new(Vec::new());
    let (outputs, privates) = (&outputs, &privates[..]);
    let walk_start = Instant::now();
    let mut walk_end = 0.0;
    rayon::scope(|scope| -> Result<(), String> {
        // The walk, on this thread: each level's hints and calls that later work waits for,
        // each call by its forward plan, which computes only what other calls and hints read.
        // After each level, the fill tasks whose inputs are now known start on other threads.
        for ((members, waves), ready) in
            by_level.iter().zip(sch.walk_waves.iter()).zip(sch.fill_by_level.iter())
        {
            let clock = Instant::now();
            for (jobs, new_arguments) in waves {
                run_wave(
                    program,
                    jobs,
                    new_arguments,
                    outputs,
                    position,
                    privates,
                    &mut argument_values,
                    &mut hint_log,
                    log_hints,
                )?;
            }
            let members: Vec<usize> =
                members.iter().copied().filter(|&i| !deferred_call(i)).collect();
            // The chips' own hints, of the circuits that have them.
            for &i in &members {
                let c = &calls[i];
                if !chip_hints[c.region] {
                    continue;
                }
                let name = &program.regions[c.region].name;
                let known: Vec<Option<u64>> = c
                    .inputs
                    .iter()
                    .map(|(_, term)| {
                        evaluate_term(term, outputs, position, privates, &program.public_values)
                    })
                    .collect();
                if known.iter().all(Option::is_some) {
                    continue;
                }
                let values = hints(name, &known, &p).ok_or_else(|| {
                    format!("call {} of {name}: its hints' inputs are not known", c.number)
                })?;
                let missing: Vec<usize> =
                    (0..known.len()).filter(|&k| known[k].is_none()).collect();
                if values.len() != missing.len() {
                    return Err(format!(
                        "call {} of {name}: {} hints for {} inputs",
                        c.number,
                        values.len(),
                        missing.len()
                    ));
                }
                for (k, v) in missing.into_iter().zip(values) {
                    let id = whole_private(&c.inputs[k].1).ok_or_else(|| {
                        format!("call {}: input {k} is not a private input", c.number)
                    })?;
                    let _ = privates[id].set(v);
                }
            }
            t.hints += ms(clock);
            let clock = Instant::now();
            let inputs: Vec<Vec<u64>> = members
                .iter()
                .map(|&i| wire(program, i, outputs, position, privates))
                .collect::<Result<_, String>>()?;
            t.wiring += ms(clock);
            // Chips: groups of one region, up to 8 in lockstep.
            let clock = Instant::now();
            let mut by_region: std::collections::BTreeMap<usize, Vec<usize>> = Default::default();
            for (k, &i) in members.iter().enumerate() {
                by_region.entry(calls[i].region).or_default().push(k);
            }
            for ks in by_region.values() {
                for chunk in ks.chunks(8) {
                    let group: Vec<usize> = chunk.iter().map(|&k| members[k]).collect();
                    let ins: Vec<&Vec<u64>> = chunk.iter().map(|&k| &inputs[k]).collect();
                    let result = Arc::new(evaluate_any(program, &group, &ins, true));
                    let region = &program.regions[calls[group[0]].region];
                    let index = region.forward.is_some().then_some(&region.external_index[..]);
                    for (lane, &i) in group.iter().enumerate() {
                        let _ = outputs.at[i].set((result.clone(), lane, index));
                    }
                }
            }
            t.chips += ms(clock);
            for &(r, first) in ready {
                let chunk = chunks.remove(&(r, first)).expect("each fill task once");
                let (failure, task_log) = (&failure, &task_log);
                scope.spawn(move |_| {
                    if let Err(e) = fill_task(
                        program, sch, r, first, chunk, outputs, position, privates, log_hints,
                        task_log,
                    ) {
                        failure.lock().unwrap().get_or_insert(e);
                    }
                });
            }
        }
        walk_end = ms(walk_start);
        Ok(())
    })?;
    if let Some(e) = failure.into_inner().unwrap() {
        return Err(e);
    }
    hint_log.extend(task_log.into_inner().unwrap());
    // What the fill took beyond the walk.
    t.fill = ms(walk_start) - walk_end;
    let privates: Vec<Option<u64>> = privates.iter().map(|c| c.get().copied()).collect();
    t.total = ms(start);
    Ok(Generated {
        words,
        privates,
        hinted,
        hint_log,
        levels,
        timings: t,
    })
}
