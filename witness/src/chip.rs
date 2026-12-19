//! A chip's committed vectors from its inputs: each expression one operation on a 64-bit word,
//! as `Op.eval` and `WitnessSource.compute` define them (`Epoch/Arithmetization/IR.lean`).
//! Every vector is at most 64 bits wide. `Region::evaluate` evaluates `N` invocations of one chip
//! in lockstep, one dispatch per expression for all of them.

use crate::hint;
use crate::program::{Op, Region, Source};

/// The low `w` bits set.
pub fn mask(w: u32) -> u64 {
    if w >= 64 { u64::MAX } else { (1u64 << w) - 1 }
}

/// An expression compiled for evaluation: its operation with the expression's mask, and for a
/// committed vector whether this is its first read (which computes it).
#[derive(Clone, Copy, Debug)]
pub enum Instr {
    Compute(u32),
    Read(u32),
    Constant(u64),
    Xor(u32, u32, u64),
    RotateRight(u32, u32, u32, u64),
    ShiftLeft(u32, u32, u64),
    Broadcast(u32, u64),
    Slice(u32, u32, u64),
    Place(u32, u32, u64, u64),
    Linear(u32, u32, u64),
    Zero,
}

impl Instr {
    /// The instruction's kind: runs of one kind are evaluated by one loop.
    fn kind(&self) -> u8 {
        match self {
            Instr::Compute(_) => 0,
            Instr::Read(_) => 1,
            Instr::Constant(_) => 2,
            Instr::Xor(..) => 3,
            Instr::RotateRight(..) => 4,
            Instr::ShiftLeft(..) => 5,
            Instr::Broadcast(..) => 6,
            Instr::Slice(..) => 7,
            Instr::Place(..) => 8,
            Instr::Linear(..) => 9,
            Instr::Zero => 10,
        }
    }
}

/// An instruction and the slot it writes.
#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub slot: u32,
    pub instr: Instr,
}

/// A run of steps of one kind: `steps[start..end]`.
#[derive(Clone, Copy, Debug)]
pub struct Run {
    pub kind: u8,
    pub start: usize,
    pub end: usize,
}

/// The positions source `source` reads.
fn source_reads(source: &Source, hints: &[crate::program::Hint]) -> Vec<usize> {
    match *source {
        Source::Input => vec![],
        Source::And(x, y) => vec![x, y],
        Source::Sum(x, y, k) => [x, y].into_iter().chain(k).collect(),
        Source::SumWithCarry(x, y, c) | Source::CarryOut(x, y, c, _) => vec![x, y, c],
        Source::Expression(x) => vec![x],
        Source::AndXor(x, y, z) => vec![x, y, z],
        Source::Hint(k) => hints[k].arguments.iter().flatten().map(|&(x, _)| x).collect(),
    }
}

/// A chip's evaluation plan: its steps in order, in runs of one kind; the number of slots they
/// use; and every committed vector's source and every hint's arguments with expression positions
/// replaced by the slots that hold them when the source is computed.
pub struct Plan {
    pub steps: Vec<Step>,
    pub runs: Vec<Run>,
    pub slots: usize,
    pub sources: Vec<Source>,
    pub hint_arguments: Vec<Vec<crate::program::Argument>>,
    /// The vectors no expression reads that the plan computes, after its steps.
    pub unread: Vec<usize>,
}

/// The positions an instruction's operands read.
fn operands(ins: &Instr) -> Vec<usize> {
    match *ins {
        Instr::Xor(a, b, _) => vec![a as usize, b as usize],
        Instr::RotateRight(x, ..)
        | Instr::ShiftLeft(x, ..)
        | Instr::Broadcast(x, _)
        | Instr::Slice(x, ..)
        | Instr::Place(x, ..)
        | Instr::Linear(x, ..) => vec![x as usize],
        _ => vec![],
    }
}

/// `source` with its positions mapped by `at`.
fn map_source(source: &Source, at: &dyn Fn(usize) -> usize) -> Source {
    match *source {
        Source::Input => Source::Input,
        Source::And(x, y) => Source::And(at(x), at(y)),
        Source::Sum(x, y, k) => Source::Sum(at(x), at(y), k.map(at)),
        Source::SumWithCarry(x, y, c) => Source::SumWithCarry(at(x), at(y), at(c)),
        Source::CarryOut(x, y, c, w) => Source::CarryOut(at(x), at(y), at(c), w),
        Source::Expression(x) => Source::Expression(at(x)),
        Source::AndXor(x, y, z) => Source::AndXor(at(x), at(y), at(z)),
        Source::Hint(k) => Source::Hint(k),
    }
}

/// The chip's plan. Steps are ordered by depth in the chip's dependencies, then by kind, so that
/// steps of one kind run together: steps of one depth read only earlier depths, so any order
/// among them is the same computation. Slots are reused once the value they hold is read for the
/// last time, so that the values live at once, not all of them, take memory.
pub fn plan(
    code: &[Instr],
    sources: &[Source],
    hints: &[crate::program::Hint],
    unread: &[usize],
    roots: Option<&[bool]>,
) -> Plan {
    // The vectors the plan computes: `roots`, or every one, and what they read.
    let root = |id: usize| roots.is_none_or(|r| r[id]);
    let unread: Vec<usize> = unread.iter().copied().filter(|&id| root(id)).collect();
    let unread = unread.as_slice();
    let mut first_at = vec![usize::MAX; sources.len()];
    for (e, ins) in code.iter().enumerate() {
        if let Instr::Compute(id) = ins {
            first_at[*id as usize] = e;
        }
    }
    // The positions each step reads, as slots; a committed read reads `values`, not a slot.
    let reads = |e: usize| -> Vec<usize> {
        match code[e] {
            Instr::Compute(id) => source_reads(&sources[id as usize], hints),
            _ => operands(&code[e]),
        }
    };
    let mut depth = vec![0u32; code.len()];
    for e in 0..code.len() {
        let mut d = reads(e).iter().map(|&r| depth[r] + 1).max().unwrap_or(0);
        if let Instr::Read(id) = code[e] {
            d = d.max(depth[first_at[id as usize]] + 1);
        }
        depth[e] = d;
    }
    // Only what the committed vectors need: their sources' reads, transitively. Expressions only
    // the constraints read are not evaluated.
    let mut live = vec![false; code.len()];
    let mut stack: Vec<usize> = (0..code.len())
        .filter(|&e| matches!(code[e], Instr::Compute(id) if root(id as usize)))
        .collect();
    for &id in unread {
        stack.extend(source_reads(&sources[id], hints));
    }
    while let Some(e) = stack.pop() {
        if live[e] {
            continue;
        }
        live[e] = true;
        stack.extend(reads(e));
        if let Instr::Read(id) = code[e] {
            stack.push(first_at[id as usize]);
        }
    }
    let mut order: Vec<usize> = (0..code.len()).filter(|&e| live[e]).collect();
    order.sort_by_key(|&e| (depth[e], code[e].kind(), e));
    // Each position's last read, in step order; read by an unread vector's source, never.
    let mut last = vec![None::<usize>; code.len()];
    for (i, &e) in order.iter().enumerate() {
        for r in reads(e) {
            last[r] = Some(i);
        }
    }
    for &id in unread {
        for r in source_reads(&sources[id], hints) {
            last[r] = Some(usize::MAX);
        }
    }
    let mut slot_of = vec![usize::MAX; code.len()];
    let mut free: Vec<usize> = Vec::new();
    let mut count = 0usize;
    let mut steps = Vec::with_capacity(code.len());
    let mut mapped_sources = sources.to_vec();
    let mut hint_arguments: Vec<Vec<crate::program::Argument>> =
        hints.iter().map(|h| h.arguments.clone()).collect();
    for (i, &e) in order.iter().enumerate() {
        let read = reads(e);
        let instr = match code[e] {
            Instr::Compute(id) => {
                let at = |x: usize| slot_of[x];
                mapped_sources[id as usize] = map_source(&sources[id as usize], &at);
                if let Source::Hint(k) = sources[id as usize] {
                    hint_arguments[k] = hints[k]
                        .arguments
                        .iter()
                        .map(|limbs| limbs.iter().map(|&(x, w)| (slot_of[x], w)).collect())
                        .collect();
                }
                Instr::Compute(id)
            }
            Instr::Xor(a, b, m) => Instr::Xor(slot_of[a as usize] as u32, slot_of[b as usize] as u32, m),
            Instr::RotateRight(x, n, w, m) => Instr::RotateRight(slot_of[x as usize] as u32, n, w, m),
            Instr::ShiftLeft(x, n, m) => Instr::ShiftLeft(slot_of[x as usize] as u32, n, m),
            Instr::Broadcast(x, m) => Instr::Broadcast(slot_of[x as usize] as u32, m),
            Instr::Slice(x, low, m) => Instr::Slice(slot_of[x as usize] as u32, low, m),
            Instr::Place(x, low, wm, m) => Instr::Place(slot_of[x as usize] as u32, low, wm, m),
            Instr::Linear(x, k, m) => Instr::Linear(slot_of[x as usize] as u32, k, m),
            other => other,
        };
        // Operands read for the last time free their slots, which this step may then write:
        // a step reads all its operands before it writes.
        let mut dying: Vec<usize> = read.iter().copied().filter(|&r| last[r] == Some(i)).collect();
        dying.sort_unstable();
        dying.dedup();
        for r in dying {
            free.push(slot_of[r]);
        }
        let slot = free.pop().unwrap_or_else(|| {
            count += 1;
            count - 1
        });
        slot_of[e] = slot;
        if last[e].is_none() {
            free.push(slot);
        }
        steps.push(Step { slot: slot as u32, instr });
    }
    for &id in unread {
        let at = |x: usize| slot_of[x];
        mapped_sources[id] = map_source(&sources[id], &at);
        if let Source::Hint(k) = sources[id] {
            hint_arguments[k] = hints[k]
                .arguments
                .iter()
                .map(|limbs| limbs.iter().map(|&(x, w)| (slot_of[x], w)).collect())
                .collect();
        }
    }
    let mut runs: Vec<Run> = Vec::new();
    for (i, st) in steps.iter().enumerate() {
        let kind = st.instr.kind();
        match runs.last_mut() {
            Some(run) if run.kind == kind => run.end = i + 1,
            _ => runs.push(Run { kind, start: i, end: i + 1 }),
        }
    }
    Plan {
        steps,
        runs,
        slots: count,
        sources: mapped_sources,
        hint_arguments,
        unread: unread.to_vec(),
    }
}

/// The expressions of a chip compiled, and the linear maps' masks they refer to.
pub fn compile(expressions: &[(u32, Op)], first_reads: &[bool]) -> (Vec<Instr>, Vec<Vec<u64>>) {
    let mut linear = Vec::new();
    let code = expressions
        .iter()
        .zip(first_reads)
        .map(|((w, op), &first)| {
            let (w, m) = (*w, mask(*w));
            match op {
                Op::Committed(id) if first => Instr::Compute(*id as u32),
                Op::Committed(id) => Instr::Read(*id as u32),
                Op::Constant(c) => Instr::Constant(c & m),
                Op::Xor(a, b) => Instr::Xor(*a as u32, *b as u32, m),
                Op::RotateRight(x, n) => {
                    let n = if w == 0 { 0 } else { n % w };
                    Instr::RotateRight(*x as u32, n, w, m)
                }
                Op::ShiftLeft(x, n) if *n >= 64 => Instr::Zero,
                Op::ShiftLeft(x, n) => Instr::ShiftLeft(*x as u32, *n, m),
                Op::Broadcast(x) => Instr::Broadcast(*x as u32, m),
                Op::Slice(_, low) if *low >= 64 => Instr::Zero,
                Op::Slice(x, low) => Instr::Slice(*x as u32, *low, m),
                Op::Place(_, low, _) if *low >= 64 => Instr::Zero,
                Op::Place(x, low, width) => Instr::Place(*x as u32, *low, mask(*width), m),
                Op::Linear(x, masks) => {
                    linear.push(masks.clone());
                    Instr::Linear(*x as u32, (linear.len() - 1) as u32, m)
                }
            }
        })
        .collect();
    (code, linear)
}

/// Scratch reused across calls of `Region::evaluate` with `N` lanes.
pub struct Scratch<const N: usize> {
    /// The committed vectors of a forward plan's evaluation, kept for the next.
    pub values: Vec<[u64; N]>,
    slots: Vec<[u64; N]>,
    hints: Hints<N>,
}

impl<const N: usize> Default for Scratch<N> {
    fn default() -> Self {
        Scratch {
            values: Vec::new(),
            slots: Vec::new(),
            hints: Hints {
                values: Vec::new(),
                ready: Vec::new(),
            },
        }
    }
}

/// Each hint group's value in each lane, once computed in this evaluation.
struct Hints<const N: usize> {
    values: Vec<[hint::HintValue; N]>,
    ready: Vec<bool>,
}

impl Region {
    fn source<const N: usize>(
        &self,
        plan: &Plan,
        id: usize,
        slots: &[[u64; N]],
        inputs: &[[u64; N]],
        hints: &mut Hints<N>,
    ) -> [u64; N] {
        let w = self.widths[id];
        let m = mask(w);
        let mut out = [0u64; N];
        match plan.sources[id] {
            Source::Input => {
                let k = self.input_index[id].expect("an input vector");
                for l in 0..N {
                    out[l] = inputs[k][l] & m;
                }
            }
            Source::And(x, y) => {
                let (a, b) = (&slots[x], &slots[y]);
                for l in 0..N {
                    out[l] = a[l] & b[l] & m;
                }
            }
            Source::Sum(x, y, k) => {
                let (a, b) = (&slots[x], &slots[y]);
                for l in 0..N {
                    let k = k.map_or(0, |k| slots[k][l]);
                    out[l] = ((a[l] & m).wrapping_add(b[l] & m) ^ k) & m;
                }
            }
            Source::SumWithCarry(x, y, c) => {
                let (a, b, c) = (&slots[x], &slots[y], &slots[c]);
                for l in 0..N {
                    out[l] = (a[l] & m).wrapping_add(b[l] & m).wrapping_add(c[l] & 1) & m;
                }
            }
            Source::CarryOut(x, y, c, width) => {
                let mw = mask(width) as u128;
                let (a, b, c) = (&slots[x], &slots[y], &slots[c]);
                for l in 0..N {
                    let t = (a[l] as u128 & mw) + (b[l] as u128 & mw) + (c[l] as u128 & 1);
                    out[l] = ((t >> width) & 1) as u64;
                }
            }
            Source::Expression(x) => {
                for l in 0..N {
                    out[l] = slots[x][l] & m;
                }
            }
            Source::AndXor(x, y, z) => {
                let (a, b, c) = (&slots[x], &slots[y], &slots[z]);
                for l in 0..N {
                    out[l] = ((a[l] & b[l]) ^ c[l]) & m;
                }
            }
            Source::Hint(k) => {
                let h = &self.hints[k];
                if !hints.ready[h.group] && h.fast() {
                    for (l, value) in hints.values[h.group].iter_mut().enumerate() {
                        let arguments: Vec<_> = plan.hint_arguments[k]
                            .iter()
                            .map(|limbs| {
                                hint::number_fixed(
                                    limbs.iter().map(|&(x, lw)| (slots[x][l] & mask(lw), lw)),
                                )
                            })
                            .collect();
                        *value = h.eval_fixed(&arguments);
                    }
                    hints.ready[h.group] = true;
                }
                if !hints.ready[h.group] {
                    for (l, value) in hints.values[h.group].iter_mut().enumerate() {
                        let arguments: Vec<_> = plan.hint_arguments[k]
                            .iter()
                            .map(|limbs| {
                                hint::number(
                                    limbs.iter().map(|&(x, lw)| (slots[x][l] & mask(lw), lw)),
                                )
                            })
                            .collect();
                        *value = hint::words(&h.op.eval(&arguments));
                    }
                    hints.ready[h.group] = true;
                }
                for (o, r) in out.iter_mut().zip(&hints.values[h.group]) {
                    *o = hint::bits(r, h.low, w);
                }
            }
        }
        out
    }

    /// The input bits of the chip: its input vectors' widths, summed.
    pub fn input_bits(&self) -> u32 {
        self.input_ids.iter().map(|&id| self.widths[id]).sum()
    }

    /// The memo row of inputs `inputs` in lane `l`: their bits concatenated.
    fn memo_row<const N: usize>(&self, inputs: &[[u64; N]], l: usize) -> usize {
        let mut row = 0usize;
        let mut shift = 0;
        for (k, &id) in self.input_ids.iter().enumerate() {
            row |= ((inputs[k][l] & mask(self.widths[id])) as usize) << shift;
            shift += self.widths[id];
        }
        row
    }

    /// Computes every committed vector for every input once, if the chip has at most
    /// `max_bits` input bits and no hints: a table's chip, whose rows are a public table.
    pub fn memoize(&mut self, max_bits: u32) {
        let bits = self.input_bits();
        if bits > max_bits || !self.hints.is_empty() || self.input_ids.is_empty() {
            return;
        }
        let vectors = self.widths.len();
        let rows = 1usize << bits;
        let mut memo = vec![0u64; rows * vectors];
        let mut scratch = Scratch::<8>::default();
        let mut values = Vec::new();
        for first in (0..rows).step_by(8) {
            let inputs: Vec<[u64; 8]> = (0..self.input_ids.len())
                .map(|k| {
                    std::array::from_fn(|l| {
                        let row = (first + l).min(rows - 1);
                        let shift: u32 = self.input_ids[..k].iter().map(|&id| self.widths[id]).sum();
                        (row >> shift) as u64 & mask(self.widths[self.input_ids[k]])
                    })
                })
                .collect();
            self.evaluate::<8>(&inputs, &mut values, &mut scratch);
            for l in 0..8.min(rows - first) {
                for (id, v) in values.iter().enumerate() {
                    memo[(first + l) * vectors + id] = v[l];
                }
            }
        }
        self.memo = Some(memo);
    }

    /// The committed vectors of `N` invocations whose input vectors are `inputs` (in the order of
    /// `input_ids`), into `values`.
    pub fn evaluate<const N: usize>(
        &self,
        inputs: &[[u64; N]],
        values: &mut Vec<[u64; N]>,
        scratch: &mut Scratch<N>,
    ) {
        if let Some(memo) = &self.memo {
            let vectors = self.widths.len();
            values.resize(vectors, [0; N]);
            for l in 0..N {
                let row = &memo[self.memo_row(inputs, l) * vectors..][..vectors];
                for (v, &m) in values.iter_mut().zip(row) {
                    v[l] = m;
                }
            }
            return;
        }
        self.evaluate_plan(&self.plan, inputs, values, scratch);
    }

    /// The committed vectors plan `plan` computes, of `N` invocations whose input vectors are
    /// `inputs`, into `values`; the others are left as they were.
    pub fn evaluate_plan<const N: usize>(
        &self,
        plan: &Plan,
        inputs: &[[u64; N]],
        values: &mut Vec<[u64; N]>,
        scratch: &mut Scratch<N>,
    ) {
        // Every slot and value is written before it is read, so neither is cleared.
        let Scratch { slots, hints, .. } = scratch;
        slots.resize(plan.slots, [0; N]);
        hints.values.resize(self.hint_groups, [[0; hint::HINT_WORDS]; N]);
        hints.ready.clear();
        hints.ready.resize(self.hint_groups, false);
        values.resize(self.widths.len(), [0; N]);
        for run in &plan.runs {
            let steps = &plan.steps[run.start..run.end];
            macro_rules! each {
                ($pat:pat => $body:expr) => {
                    for st in steps {
                        let $pat = st.instr else { unreachable!() };
                        slots[st.slot as usize] = $body;
                    }
                };
            }
            match run.kind {
                0 => {
                    for st in steps {
                        let Instr::Compute(id) = st.instr else { unreachable!() };
                        let id = id as usize;
                        values[id] = self.source(plan, id, slots, inputs, hints);
                        slots[st.slot as usize] = values[id];
                    }
                }
                1 => each!(Instr::Read(id) => values[id as usize]),
                2 => each!(Instr::Constant(c) => [c; N]),
                3 => each!(Instr::Xor(a, b, m) => {
                    let (a, b) = (slots[a as usize], slots[b as usize]);
                    std::array::from_fn(|l| (a[l] ^ b[l]) & m)
                }),
                4 => each!(Instr::RotateRight(x, n, w, m) => {
                    let a = slots[x as usize];
                    if n == 0 { a.map(|v| v & m) } else { a.map(|v| ((v >> n) | (v << (w - n))) & m) }
                }),
                5 => each!(Instr::ShiftLeft(x, n, m) => slots[x as usize].map(|v| (v << n) & m)),
                6 => each!(Instr::Broadcast(x, m) =>
                    slots[x as usize].map(|v| 0u64.wrapping_sub(v & 1) & m)),
                7 => each!(Instr::Slice(x, low, m) => slots[x as usize].map(|v| (v >> low) & m)),
                8 => each!(Instr::Place(x, low, wm, m) =>
                    slots[x as usize].map(|v| ((v & wm) << low) & m)),
                9 => each!(Instr::Linear(x, k, m) => {
                    let a = slots[x as usize];
                    let mut out = [0u64; N];
                    for (i, mk) in self.linear[k as usize].iter().enumerate() {
                        for l in 0..N {
                            out[l] |= ((a[l] & mk).count_ones() as u64 & 1) << i;
                        }
                    }
                    out.map(|v| v & m)
                }),
                _ => each!(Instr::Zero => [0; N]),
            }
        }
        for &id in &plan.unread {
            values[id] = self.source(plan, id, slots, inputs, hints);
        }
    }

    /// Words an invocation takes.
    pub fn words(&self) -> usize {
        1 << self.word_log
    }

    /// Writes lane `lane` of committed vector values `values` (vector-major, `lanes` lanes inside)
    /// into the invocation's `frame`.
    pub fn write_frame(&self, values: &[u64], lanes: usize, lane: usize, frame: &mut [u64]) {
        for (id, (&col, &w)) in self.columns.iter().zip(&self.widths).enumerate() {
            let (word, bit) = (col / 64, col % 64);
            let v = values[id * lanes + lane] & mask(w);
            frame[word] |= v << bit;
            if bit != 0 && bit + w as usize > 64 {
                frame[word + 1] |= v >> (64 - bit);
            }
        }
    }
}
