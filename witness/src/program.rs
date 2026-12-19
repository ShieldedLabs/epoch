//! The witness program `export-witness` writes (`Epoch/Check/WitnessExport.lean`): each
//! region's chip, the private inputs' widths, and the calls of the program's log in order.

use num_bigint::BigUint;
use std::collections::HashMap;

/// An expression's operation (`Op` in `Epoch/Arithmetization/IR.lean`). Positions are of
/// earlier expressions.
#[derive(Clone, Debug)]
pub enum Op {
    Committed(usize),
    Constant(u64),
    Xor(usize, usize),
    RotateRight(usize, u32),
    ShiftLeft(usize, u32),
    Broadcast(usize),
    Slice(usize, u32),
    Place(usize, u32, u32),
    Linear(usize, Vec<u64>),
}

impl HintOp {
    /// The operation as the witness program encodes it: its tag, then its parameters.
    pub fn encode(&self, out: &mut Vec<u8>) {
        let u256 = |out: &mut Vec<u8>, n: &BigUint| {
            let d: Vec<u64> = n.iter_u64_digits().collect();
            for k in 0..4 {
                out.extend_from_slice(&d.get(k).copied().unwrap_or(0).to_le_bytes());
            }
        };
        let (tag, params): (u32, Vec<BigUint>) = match self {
            HintOp::ProductRemainder(p) => (0, vec![p.clone()]),
            HintOp::ProductQuotient(p) => (1, vec![p.clone()]),
            HintOp::Quotient(p) => (2, vec![p.clone()]),
            HintOp::Fold(j) => (3, vec![(*j).into()]),
            HintOp::Cyclic(j) => (4, vec![(*j).into()]),
            HintOp::Negacyclic(j) => (5, vec![(*j).into()]),
            HintOp::SumProductsRemainder(p) => (6, vec![p.clone()]),
            HintOp::SumProductsQuotient(p) => (7, vec![p.clone()]),
            HintOp::ScalarSplit(a, b) => (8, vec![a.clone(), b.clone()]),
            HintOp::MultiplyPointX => (9, vec![]),
            HintOp::MultiplyPointY => (10, vec![]),
        };
        out.extend_from_slice(&tag.to_le_bytes());
        for p in &params {
            u256(out, p);
        }
    }
}

/// An operation a hint computes on numbers (`HintOp` in `Epoch/Arithmetization/IR.lean`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum HintOp {
    /// `a * b` modulo `p`.
    ProductRemainder(BigUint),
    /// `a * b` divided by `p`, rounded down.
    ProductQuotient(BigUint),
    /// `a / b` in the field of prime `p`.
    Quotient(BigUint),
    /// The fold modulo `2^(2j) - 1`.
    Fold(u32),
    /// The fold folded once more, modulo `2^j - 1`.
    Cyclic(u32),
    /// The fold modulo `2^j + 1`.
    Negacyclic(u32),
    /// `a₁ b₁ + a₂ b₂ + …` modulo `p`.
    SumProductsRemainder(BigUint),
    /// `a₁ b₁ + a₂ b₂ + …` divided by `p`, rounded down.
    SumProductsQuotient(BigUint),
    /// The four packed sub-scalars of `k` over `a - b ω` (`shortSplit`, `packedSubScalars`).
    ScalarSplit(BigUint, BigUint),
    /// The `x` of `[k] (x, y)` on Pallas; `(0, 0)` is the point at infinity.
    MultiplyPointX,
    /// The `y` of `[k] (x, y)` on Pallas.
    MultiplyPointY,
}

/// A number in limbs, least significant first: each an expression's position and width.
pub type Argument = Vec<(usize, u32)>;

/// A hinted committed vector: bits `low` on of what `op` computes from `arguments`. Vectors
/// whose hints have the same operation and arguments share a `group`, computed once.
#[derive(Clone, Debug)]
pub struct Hint {
    pub op: HintOp,
    pub arguments: Vec<Argument>,
    pub low: u32,
    pub group: usize,
}

/// How a committed vector is computed (`WitnessSource` in `Epoch/Arithmetization/IR.lean`).
#[derive(Clone, Copy, Debug)]
pub enum Source {
    Input,
    And(usize, usize),
    Sum(usize, usize, Option<usize>),
    SumWithCarry(usize, usize, usize),
    CarryOut(usize, usize, usize, u32),
    Expression(usize),
    AndXor(usize, usize, usize),
    /// The region's hint of this index.
    Hint(usize),
}

/// A region: one chip, its invocations and where they are placed.
pub struct Region {
    pub name: String,
    pub invocations: usize,
    pub word_base: usize,
    pub word_log: u32,
    pub widths: Vec<u32>,
    pub columns: Vec<usize>,
    pub expressions: Vec<(u32, Op)>,
    pub sources: Vec<Source>,
    /// The hinted vectors' hints, in the order of their vectors.
    pub hints: Vec<Hint>,
    /// The number of hint groups.
    pub hint_groups: usize,
    /// For each expression, whether it is the first to read its committed vector, which it then
    /// computes.
    pub first_reads: Vec<bool>,
    /// The committed vectors no expression reads, computed after all expressions.
    pub unread: Vec<usize>,
    /// For each committed vector, its position among the input vectors, if it is one.
    pub input_index: Vec<Option<usize>>,
    /// The input vectors, by committed vector.
    pub input_ids: Vec<usize>,
    /// For a chip with few input bits, every committed vector for every input, computed once
    /// (`Region::memoize`): row `i` is for the inputs whose bits, concatenated in the order of
    /// `input_ids`, are `i`.
    pub memo: Option<Vec<u64>>,
    /// The expressions compiled (`chip::compile`), and the linear maps' masks.
    pub code: Vec<crate::chip::Instr>,
    pub linear: Vec<Vec<u64>>,
    /// How the compiled expressions are evaluated (`chip::plan`).
    pub plan: crate::chip::Plan,
    /// The plan of only the vectors that other calls' inputs or hints' arguments read, which
    /// is all of a call that later work waits for (`Program::prepare`).
    pub forward: Option<crate::chip::Plan>,
    /// The external vectors, which the forward plan keeps (in this order), and each vector's
    /// place among them.
    pub external_ids: Vec<usize>,
    pub external_index: Vec<u32>,
}

/// A variable of a term (`Var` in `Epoch/Arithmetization/Log.lean`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Var {
    Call { call: usize, vector: usize },
    Private(usize),
    Public(usize),
}

/// Bits `source_low` onward of `var`, `length` of them, at bits `destination_low` onward.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Placement {
    pub var: Var,
    pub source_low: u32,
    pub destination_low: u32,
    pub length: u32,
}

/// A value of up to 64 bits: the XOR of its placements and its constant.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Term {
    pub width: u32,
    pub placements: Vec<Placement>,
    pub constant: u64,
}

/// A call: its number in the log, its region and invocation, and each input vector's term, in
/// the order of the chip's interface.
pub struct Call {
    pub number: usize,
    pub region: usize,
    pub invocation: usize,
    pub inputs: Vec<(usize, Term)>,
}

/// A private input that a hint computes (`HintSource` in `Epoch/Arithmetization/Log.lean`):
/// bits `low` on of what `op` computes from its arguments, each a number in limbs, least
/// significant first, each limb a term of the program.
#[derive(Clone, Debug)]
pub struct PrivateHint {
    pub op: HintOp,
    pub arguments: Vec<Vec<Term>>,
    pub low: u32,
    /// The hint as the chips' hints are kept, its arguments' limb widths only: whether
    /// `field` computes it is decided once, here.
    pub template: Hint,
    pub fast: bool,
    /// Whether the private input just before has the same operation and arguments, so the same
    /// value (as the limbs of one number do).
    pub same_as_previous: bool,
    /// Whether the private input just before has the same arguments (as a value's residues do).
    pub same_arguments_as_previous: bool,
    /// Each argument's index in `Program::hint_arguments`, where equal arguments are one.
    pub argument_ids: Vec<usize>,
}

pub struct Program {
    pub word_log: u32,
    pub regions: Vec<Region>,
    pub private_widths: Vec<u32>,
    /// For each private input, the hint that computes it, if one does.
    pub private_hints: Vec<Option<PrivateHint>>,
    /// The distinct arguments of the private inputs' hints: each a number in limb terms.
    pub hint_arguments: Vec<Vec<Term>>,
    /// What generation does in what order, once `prepare` has computed it.
    pub schedule: Option<crate::generate::Schedule>,
    /// The calls nothing else reads, and the hinted private inputs only they read: computed
    /// after every call that later work waits for (`prepare`).
    pub deferred_call: Vec<bool>,
    pub deferred_private: Vec<bool>,
    /// The public values the program reads, by id (zero where none is given).
    pub public_values: Vec<u64>,
    pub calls: Vec<Call>,
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn u32(&mut self) -> Result<u32, String> {
        let bytes = self
            .bytes
            .get(self.at..self.at + 4)
            .ok_or("truncated program")?;
        self.at += 4;
        Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
    }
    fn usize(&mut self) -> Result<usize, String> {
        Ok(self.u32()? as usize)
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(self.u32()? as u64 | (self.u32()? as u64) << 32)
    }
    fn list<T>(
        &mut self,
        mut f: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        let n = self.usize()?;
        (0..n).map(|_| f(self)).collect()
    }
    fn u256(&mut self) -> Result<BigUint, String> {
        let digits = [self.u64()?, self.u64()?, self.u64()?, self.u64()?];
        Ok(BigUint::new(
            digits
                .iter()
                .flat_map(|&d| [d as u32, (d >> 32) as u32])
                .collect(),
        ))
    }
    fn small(&mut self) -> Result<u32, String> {
        u32::try_from(self.u256()?).map_err(|e| e.to_string())
    }
    fn hint_op(&mut self) -> Result<HintOp, String> {
        Ok(match self.u32()? {
            0 => HintOp::ProductRemainder(self.u256()?),
            1 => HintOp::ProductQuotient(self.u256()?),
            2 => HintOp::Quotient(self.u256()?),
            3 => HintOp::Fold(self.small()?),
            4 => HintOp::Cyclic(self.small()?),
            5 => HintOp::Negacyclic(self.small()?),
            6 => HintOp::SumProductsRemainder(self.u256()?),
            7 => HintOp::SumProductsQuotient(self.u256()?),
            8 => HintOp::ScalarSplit(self.u256()?, self.u256()?),
            9 => HintOp::MultiplyPointX,
            10 => HintOp::MultiplyPointY,
            tag => return Err(format!("unknown hint tag {tag}")),
        })
    }
    fn string(&mut self) -> Result<String, String> {
        let n = self.usize()?;
        let bytes = self
            .bytes
            .get(self.at..self.at + n)
            .ok_or("truncated program")?;
        self.at += n;
        String::from_utf8(bytes.to_vec()).map_err(|e| e.to_string())
    }
    fn op(&mut self) -> Result<Op, String> {
        Ok(match self.u32()? {
            0 => Op::Committed(self.usize()?),
            1 => Op::Constant(self.u64()?),
            2 => Op::Xor(self.usize()?, self.usize()?),
            3 => Op::RotateRight(self.usize()?, self.u32()?),
            4 => Op::ShiftLeft(self.usize()?, self.u32()?),
            5 => Op::Broadcast(self.usize()?),
            6 => Op::Slice(self.usize()?, self.u32()?),
            7 => Op::Place(self.usize()?, self.u32()?, self.u32()?),
            8 => Op::Linear(self.usize()?, self.list(|r| r.u64())?),
            tag => return Err(format!("unknown expression tag {tag}")),
        })
    }
    fn source(&mut self, hints: &mut Vec<Hint>) -> Result<Source, String> {
        Ok(match self.u32()? {
            0 => Source::Input,
            1 => Source::And(self.usize()?, self.usize()?),
            2 => {
                let (x, y, has, mask) = (self.usize()?, self.usize()?, self.u32()?, self.usize()?);
                Source::Sum(x, y, (has == 1).then_some(mask))
            }
            3 => Source::SumWithCarry(self.usize()?, self.usize()?, self.usize()?),
            4 => Source::CarryOut(self.usize()?, self.usize()?, self.usize()?, self.u32()?),
            5 => Source::Expression(self.usize()?),
            6 => Source::AndXor(self.usize()?, self.usize()?, self.usize()?),
            7 => {
                let op = self.hint_op()?;
                let arguments = self.list(|r| r.list(|r| Ok((r.usize()?, r.u32()?))))?;
                let low = self.u32()?;
                hints.push(Hint {
                    op,
                    arguments,
                    low,
                    group: 0,
                });
                Source::Hint(hints.len() - 1)
            }
            tag => return Err(format!("unknown witness source tag {tag}")),
        })
    }
    fn region(&mut self) -> Result<Region, String> {
        let name = self.string()?;
        let (invocations, word_base, word_log) = (self.usize()?, self.usize()?, self.u32()?);
        let widths = self.list(|r| r.u32())?;
        let columns = self.list(|r| r.usize())?;
        let expressions = self.list(|r| Ok((r.u32()?, r.op()?)))?;
        let mut hints = Vec::new();
        let sources = self.list(|r| r.source(&mut hints))?;
        let mut groups: HashMap<(HintOp, Vec<Argument>), usize> = HashMap::new();
        for hint in &mut hints {
            let next = groups.len();
            hint.group = *groups
                .entry((hint.op.clone(), hint.arguments.clone()))
                .or_insert(next);
        }
        let hint_groups = groups.len();
        if sources.len() != widths.len() || columns.len() != widths.len() {
            return Err(format!(
                "chip {name}: vectors, columns and sources differ in number"
            ));
        }
        let mut read = vec![false; widths.len()];
        let first_reads: Vec<bool> = expressions
            .iter()
            .map(|(_, op)| match op {
                Op::Committed(id) => {
                    let first = !read[*id];
                    read[*id] = true;
                    first
                }
                _ => false,
            })
            .collect();
        let unread: Vec<usize> = (0..widths.len()).filter(|&id| !read[id]).collect();
        let input_ids: Vec<usize> = (0..widths.len())
            .filter(|&id| matches!(sources[id], Source::Input))
            .collect();
        let (code, linear) = crate::chip::compile(&expressions, &first_reads);
        let plan = crate::chip::plan(&code, &sources, &hints, &unread, None);
        let mut input_index = vec![None; widths.len()];
        for (k, &id) in input_ids.iter().enumerate() {
            input_index[id] = Some(k);
        }
        Ok(Region {
            name,
            invocations,
            word_base,
            word_log,
            widths,
            columns,
            expressions,
            sources,
            hints,
            hint_groups,
            first_reads,
            unread,
            input_index,
            input_ids,
            memo: None,
            code,
            linear,
            plan,
            forward: None,
            external_ids: Vec::new(),
            external_index: Vec::new(),
        })
    }
    fn term(&mut self) -> Result<Term, String> {
        let width = self.u32()?;
        let placements = self.list(|r| {
            let var = match (r.u32()?, r.usize()?, r.usize()?) {
                (0, call, vector) => Var::Call { call, vector },
                (1, id, _) => Var::Private(id),
                (2, id, _) => Var::Public(id),
                (tag, _, _) => return Err(format!("unknown variable tag {tag}")),
            };
            Ok(Placement {
                var,
                source_low: r.u32()?,
                destination_low: r.u32()?,
                length: r.u32()?,
            })
        })?;
        Ok(Term {
            width,
            placements,
            constant: self.u64()?,
        })
    }
}

impl Program {
    /// Prepares the program for generating witnesses: every table's chip memoized (its rows
    /// for each of its at most 2^12 inputs computed once), and the schedule computed. Its time is
    /// setup, as a proving key's.
    pub fn prepare(&mut self) -> Result<(), String> {
        for region in &mut self.regions {
            region.memoize(12);
        }
        self.defer();
        self.schedule = Some(crate::generate::schedule(self)?);
        Ok(())
    }

    /// Splits the work into what later work waits for and what it does not. A vector some
    /// call's input or some hint's argument reads is external; each chip's forward plan computes
    /// its external vectors and what they need. A call whose chip has no external vector, and no
    /// chip hints, is deferred, and so is a hinted private input that only deferred calls read.
    fn defer(&mut self) {
        let position: HashMap<usize, usize> =
            self.calls.iter().enumerate().map(|(i, c)| (c.number, i)).collect();
        let mut external: Vec<Vec<bool>> =
            self.regions.iter().map(|r| vec![false; r.widths.len()]).collect();
        let terms = self
            .calls
            .iter()
            .flat_map(|c| c.inputs.iter().map(|(_, t)| t))
            .chain(self.hint_arguments.iter().flatten());
        for t in terms {
            for pl in &t.placements {
                if let Var::Call { call, vector } = pl.var {
                    external[self.calls[position[&call]].region][vector] = true;
                }
            }
        }
        for (region, external) in self.regions.iter_mut().zip(&external) {
            region.external_ids = (0..region.widths.len()).filter(|&v| external[v]).collect();
            region.external_index = vec![u32::MAX; region.widths.len()];
            for (k, &v) in region.external_ids.iter().enumerate() {
                region.external_index[v] = k as u32;
            }
            if region.memo.is_none() {
                region.forward = Some(crate::chip::plan(
                    &region.code,
                    &region.sources,
                    &region.hints,
                    &region.unread,
                    Some(external),
                ));
            }
        }
        self.deferred_call = self
            .calls
            .iter()
            .map(|c| {
                let region = &self.regions[c.region];
                !crate::hints::has_hints(&region.name)
                    && region.forward.as_ref().is_some_and(|f| f.steps.is_empty() && f.unread.is_empty())
            })
            .collect();
        // Private inputs that calls waited for, or any hint, read.
        let mut read_early = vec![false; self.private_widths.len()];
        let early_terms = self
            .calls
            .iter()
            .zip(&self.deferred_call)
            .filter(|(_, deferred)| !**deferred)
            .flat_map(|(c, _)| c.inputs.iter().map(|(_, t)| t))
            .chain(self.hint_arguments.iter().flatten());
        for t in early_terms {
            for pl in &t.placements {
                if let Var::Private(id) = pl.var {
                    read_early[id] = true;
                }
            }
        }
        self.deferred_private = (0..self.private_widths.len())
            .map(|id| self.private_hints[id].is_some() && !read_early[id])
            .collect();
    }

    pub fn read(bytes: &[u8]) -> Result<Self, String> {
        // Version 1 has no hints of private inputs.
        let version = match bytes.get(..4) {
            Some(b"EWP1") => 1,
            Some(b"EWP2") => 2,
            _ => return Err("not a witness program".into()),
        };
        let mut r = Reader { bytes, at: 4 };
        let word_log = r.u32()?;
        let regions = r.list(|r| r.region())?;
        let privates = r.list(|r| {
            let width = r.u32()?;
            let tag = if version == 1 { 0 } else { r.u32()? };
            let hint = match tag {
                0 => None,
                1 => {
                    let op = r.hint_op()?;
                    let arguments: Vec<Vec<Term>> = r.list(|r| r.list(|r| r.term()))?;
                    let template = Hint {
                        op: op.clone(),
                        arguments: arguments
                            .iter()
                            .map(|limbs| limbs.iter().map(|t| (0, t.width)).collect())
                            .collect(),
                        low: 0,
                        group: 0,
                    };
                    let fast = template.fast();
                    Some(PrivateHint {
                        op,
                        arguments,
                        low: r.u32()?,
                        template,
                        fast,
                        same_as_previous: false,
                        same_arguments_as_previous: false,
                        argument_ids: Vec::new(),
                    })
                }
                tag => return Err(format!("unknown private input tag {tag}")),
            };
            Ok((width, hint))
        })?;
        let (private_widths, mut private_hints): (Vec<u32>, Vec<Option<PrivateHint>>) =
            privates.into_iter().unzip();
        for id in 1..private_hints.len() {
            let (same_arguments, same) = match (&private_hints[id - 1], &private_hints[id]) {
                (Some(a), Some(b)) => {
                    let args = a.arguments == b.arguments;
                    (args, args && a.op == b.op)
                }
                _ => (false, false),
            };
            if let Some(h) = &mut private_hints[id] {
                h.same_as_previous = same;
                h.same_arguments_as_previous = same_arguments;
            }
        }
        let mut hint_arguments: Vec<Vec<Term>> = Vec::new();
        let mut index: HashMap<Vec<Term>, usize> = HashMap::new();
        for h in private_hints.iter_mut().flatten() {
            h.argument_ids = h
                .arguments
                .iter()
                .map(|a| {
                    *index.entry(a.clone()).or_insert_with(|| {
                        hint_arguments.push(a.clone());
                        hint_arguments.len() - 1
                    })
                })
                .collect();
        }
        let calls = r.list(|r| {
            let (number, region, invocation) = (r.usize()?, r.usize()?, r.usize()?);
            let inputs = r.list(|r| Ok((r.usize()?, r.term()?)))?;
            Ok(Call {
                number,
                region,
                invocation,
                inputs,
            })
        })?;
        if r.at != bytes.len() {
            return Err("trailing bytes in program".into());
        }
        Ok(Program {
            word_log,
            regions,
            private_widths,
            private_hints,
            hint_arguments,
            schedule: None,
            deferred_call: Vec::new(),
            deferred_private: Vec::new(),
            public_values: Vec::new(),
            calls,
        })
    }
}
