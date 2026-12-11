//! The 64-bit chip R1CS of the Lean specification (`Epoch/R1CS.lean`): its structures, the
//! conditions they must meet, satisfaction, and a JSON form.
//!
//! The types mirror the specification's: [`Chip`], [`Region`], [`ChipIoRef`], [`IoCheck`] and
//! [`ChipSystem`]. A [`Chip`] and a [`ChipSystem`] are valid by construction: their
//! constructors check the conditions the specification's structures carry and say which one
//! fails, so every value of either type meets them. [`ChipSystem::check`] tests a witness
//! against what the specification's `ChipSystem.satisfies_iff` equates with `Satisfies`: the
//! gates of every invocation ([`Chip::check`], the specification's `Chip.GatesHold`) and every
//! I/O check.
//!
//! This module depends on nothing else in the crate, so a verifier can use it alone.
//! [`lowering`](crate::lowering) builds a chip system from a statement.
//!
//! # The chip system as the verifying key
//!
//! A proof about a Lean `ChipSystem` says something about a deployed circuit only if the
//! verifier checks exactly that system. Nothing in this crate establishes that yet, because
//! there is no prover or verifier here. A proof system built on this crate must provide
//! three things:
//!
//! 1. The verifier reads the chip system itself. The values it needs, the multilinear
//!    extensions of the gate and copy-check matrices at random points, are computed from the
//!    system's chips, region bases and I/O checks, or from commitments to those matrices
//!    built from the system. Nothing re-derived from the IR may stand in for it.
//! 2. A Lean theorem that this structured evaluation equals the multilinear extension of the
//!    matrices of `ChipSystem.toSystem`, so that the protocol's soundness (acceptance implies
//!    a witness satisfying `toSystem`) holds for the verifier as implemented.
//! 3. A canonical encoding of the system, whose hash names the circuit: it binds proofs to
//!    the circuit through the Fiat–Shamir transcript, and Lean and Rust compare it. The JSON
//!    of [`ChipSystem::to_json`] is not canonical.
//!
//! With these, a proof accepted under a hash shows that a witness satisfies the system with
//! that hash, and a Lean proof about that system carries over to the circuit.

/// A `u32` position as an index.
fn to_index(value: u32) -> usize {
    usize::try_from(value).expect("a u32 index fits in usize")
}

/// A bit of a word array: one invocation's words, or the public input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BitRef {
    /// The word.
    pub word: u32,
    /// The bit, below 64.
    pub bit: u32,
}

/// A 64-bit affine operand, the specification's `LocalOperand`: lane `k` is the XOR of the
/// bits in `lanes[k]` and bit `k` of `constant`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operand {
    /// The bits of each lane.
    pub lanes: [Vec<BitRef>; 64],
    /// The constant.
    pub constant: u64,
}

impl Operand {
    /// The operand that is 0 on every lane.
    pub fn zero() -> Self {
        Self {
            lanes: core::array::from_fn(|_| Vec::new()),
            constant: 0,
        }
    }

    /// The operand's value on `words`.
    ///
    /// # Panics
    ///
    /// Panics if a bit is outside `words`.
    fn evaluate(&self, words: &[u64]) -> u64 {
        self.lanes
            .iter()
            .enumerate()
            .fold(self.constant, |value, (lane, bits)| {
                let bit = bits.iter().fold(0, |sum, reference| {
                    sum ^ (words[to_index(reference.word)] >> reference.bit) & 1
                });
                value ^ (bit << lane)
            })
    }

    /// Whether every bit is in a word array of `words` words.
    fn fits(&self, words: u64) -> bool {
        self.lanes
            .iter()
            .flatten()
            .all(|reference| u64::from(reference.word) < words && reference.bit < 64)
    }
}

/// Why parts do not make a [`Chip`] or a [`ChipSystem`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Malformed {
    /// A chip's name is empty or has a character other than an ASCII letter, digit, space,
    /// `_` or `-`.
    ChipName,
    /// A chip's A, B or C side does not have `2^gate_log` operands.
    GateCount,
    /// An operand reads a bit outside its word array.
    BitOutOfRange,
    /// The region at this position is not aligned to its chip's words and gates.
    RegionMisaligned(usize),
    /// The region at this position does not fit the witness or the gates.
    RegionTooLarge(usize),
    /// The regions at these positions overlap in the witness or the gates.
    RegionsOverlap(usize, usize),
    /// The I/O check at this position names a missing region, invocation or port, or reads
    /// a public bit outside the public input.
    MissingPort(usize),
    /// There are more than `2^copy_log` I/O checks.
    TooManyIoChecks,
}

impl core::fmt::Display for Malformed {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ChipName => formatter.write_str("a chip's name has a character it may not"),
            Self::GateCount => formatter.write_str("a chip does not have 2^gate_log gates"),
            Self::BitOutOfRange => formatter.write_str("an operand reads a bit outside its words"),
            Self::RegionMisaligned(region) => write!(formatter, "region {region} is not aligned"),
            Self::RegionTooLarge(region) => write!(formatter, "region {region} does not fit"),
            Self::RegionsOverlap(first, second) => {
                write!(formatter, "regions {first} and {second} overlap")
            }
            Self::MissingPort(check) => write!(formatter, "I/O check {check} reads nothing there"),
            Self::TooManyIoChecks => {
                formatter.write_str("there are more than 2^copy_log I/O checks")
            }
        }
    }
}

impl core::error::Error for Malformed {}

/// A chip as the specification represents it: `2^word_log` words and `2^gate_log` gates per
/// invocation, and the ports that I/O checks read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chip {
    name: String,
    word_log: u32,
    gate_log: u32,
    a: Vec<Operand>,
    b: Vec<Operand>,
    c: Vec<Operand>,
    io: Vec<Operand>,
}

impl Chip {
    /// A chip of these parts: gate `g` is `a[g] · b[g] = c[g]` on every lane, and `io` lists
    /// its ports.
    ///
    /// # Errors
    ///
    /// Returns which condition fails: the name has a character other than an ASCII letter,
    /// digit, space, `_` or `-`; a side does not have `2^gate_log` operands; or an operand
    /// reads a bit outside `2^word_log` words.
    pub fn new(
        name: String,
        word_log: u32,
        gate_log: u32,
        [a, b, c]: [Vec<Operand>; 3],
        io: Vec<Operand>,
    ) -> Result<Self, Malformed> {
        let name_is_plain = !name.is_empty()
            && name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, ' ' | '_' | '-'));
        if !name_is_plain {
            return Err(Malformed::ChipName);
        }
        let gates = 1_u64.checked_shl(gate_log).ok_or(Malformed::GateCount)?;
        if ![&a, &b, &c].iter().all(|side| side.len() as u64 == gates) {
            return Err(Malformed::GateCount);
        }
        let words = 1_u64
            .checked_shl(word_log)
            .ok_or(Malformed::BitOutOfRange)?;
        if ![&a, &b, &c, &io]
            .iter()
            .all(|operands| operands.iter().all(|operand| operand.fits(words)))
        {
            return Err(Malformed::BitOutOfRange);
        }
        Ok(Self {
            name,
            word_log,
            gate_log,
            a,
            b,
            c,
            io,
        })
    }

    /// A name for reading the system.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// log2 of the words of one invocation.
    pub fn word_log(&self) -> u32 {
        self.word_log
    }

    /// log2 of the gates of one invocation.
    pub fn gate_log(&self) -> u32 {
        self.gate_log
    }

    /// The A, B and C side of each gate.
    pub fn sides(&self) -> [&[Operand]; 3] {
        [&self.a, &self.b, &self.c]
    }

    /// The ports.
    pub fn io(&self) -> &[Operand] {
        &self.io
    }

    /// Checks every gate on one invocation's words: the specification's `Chip.GatesHold`.
    /// Returns the first gate that fails.
    ///
    /// # Panics
    ///
    /// Panics if `words` has fewer than `2^word_log` words.
    pub fn check(&self, words: &[u64]) -> Result<(), usize> {
        let mut gates = self.a.iter().zip(&self.b).zip(&self.c);
        match gates
            .position(|((a, b), c)| a.evaluate(words) & b.evaluate(words) != c.evaluate(words))
        {
            Some(gate) => Err(gate),
            None => Ok(()),
        }
    }
}

/// `invocations` instances of a chip, placed one after another from `word_base` in the
/// witness and from `gate_base` in the gates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    /// The chip.
    pub chip: Chip,
    /// The number of invocations.
    pub invocations: u32,
    /// The first word.
    pub word_base: u64,
    /// The first gate.
    pub gate_base: u64,
}

impl Region {
    /// The words of invocation `invocation`.
    fn words<'a>(&self, witness: &'a [u64], invocation: u32) -> &'a [u64] {
        let words = 1_usize << self.chip.word_log;
        let base = usize::try_from(self.word_base).expect("the witness fits in memory");
        let start = base + to_index(invocation) * words;
        &witness[start..start + words]
    }

    /// The words and the gates the region spans, as half-open ranges, or `None` if an end
    /// does not fit in `u64`.
    fn spans(&self) -> Option<[(u64, u64); 2]> {
        let count = u64::from(self.invocations);
        let words = count.checked_shl(self.chip.word_log)?;
        let gates = count.checked_shl(self.chip.gate_log)?;
        Some([
            (self.word_base, self.word_base.checked_add(words)?),
            (self.gate_base, self.gate_base.checked_add(gates)?),
        ])
    }
}

/// A port of one invocation: the specification's `ChipIORef`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChipIoRef {
    /// The region, by position.
    pub region: u32,
    /// The invocation in the region.
    pub invocation: u32,
    /// The port of the region's chip.
    pub port: u32,
}

/// The ports and the public operand XOR to zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IoCheck {
    /// The ports.
    pub chip_ports: Vec<ChipIoRef>,
    /// An operand over the public input.
    pub public: Operand,
}

/// A statement as the specification's `ChipSystem`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChipSystem {
    public_words: u32,
    word_log: u32,
    gate_log: u32,
    copy_log: u32,
    regions: Vec<Region>,
    io_checks: Vec<IoCheck>,
}

/// The first part of the system that a witness fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// A gate of one invocation.
    Gate {
        /// The region.
        region: usize,
        /// The invocation.
        invocation: u32,
        /// The gate.
        gate: usize,
    },
    /// An I/O check, by position.
    IoCheck(usize),
}

impl core::fmt::Display for Violation {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Gate {
                region,
                invocation,
                gate,
            } => write!(
                formatter,
                "region {region}, invocation {invocation}: gate {gate} fails"
            ),
            Self::IoCheck(index) => write!(formatter, "I/O check {index} fails"),
        }
    }
}

impl core::error::Error for Violation {}

impl ChipSystem {
    /// A chip system of these parts: `public_words` public words, `2^word_log` witness
    /// words, `2^gate_log` gates and room for `2^copy_log` I/O checks.
    ///
    /// # Errors
    ///
    /// Returns which condition of the specification's `ChipSystem` fails: a region is not
    /// aligned to its chip's words and gates, does not fit the witness or the gates, or
    /// overlaps another in either; an I/O check names a missing region, invocation or port, or
    /// reads a public bit outside the public input; or there are more than `2^copy_log` I/O
    /// checks.
    pub fn new(
        public_words: u32,
        word_log: u32,
        gate_log: u32,
        copy_log: u32,
        regions: Vec<Region>,
        io_checks: Vec<IoCheck>,
    ) -> Result<Self, Malformed> {
        let mut spans = Vec::with_capacity(regions.len());
        for (index, region) in regions.iter().enumerate() {
            let chip = &region.chip;
            let aligned = region.word_base.is_multiple_of(1 << chip.word_log)
                && region.gate_base.is_multiple_of(1 << chip.gate_log);
            if !aligned {
                return Err(Malformed::RegionMisaligned(index));
            }
            let span = region.spans().ok_or(Malformed::RegionTooLarge(index))?;
            let fits = |end: u64, log: u32| 1_u64.checked_shl(log).is_none_or(|size| end <= size);
            if !(fits(span[0].1, word_log) && fits(span[1].1, gate_log)) {
                return Err(Malformed::RegionTooLarge(index));
            }
            spans.push(span);
        }
        let apart = |(a, b): (u64, u64), (c, d): (u64, u64)| b <= c || d <= a;
        for (first, a) in spans.iter().enumerate() {
            for (offset, b) in spans[first + 1..].iter().enumerate() {
                if !(apart(a[0], b[0]) && apart(a[1], b[1])) {
                    return Err(Malformed::RegionsOverlap(first, first + 1 + offset));
                }
            }
        }
        for (index, check) in io_checks.iter().enumerate() {
            let ports_exist = check.chip_ports.iter().all(|port| {
                regions.get(to_index(port.region)).is_some_and(|region| {
                    port.invocation < region.invocations
                        && to_index(port.port) < region.chip.io.len()
                })
            });
            if !(ports_exist && check.public.fits(u64::from(public_words))) {
                return Err(Malformed::MissingPort(index));
            }
        }
        if 1_u64
            .checked_shl(copy_log)
            .is_some_and(|room| io_checks.len() as u64 > room)
        {
            return Err(Malformed::TooManyIoChecks);
        }
        Ok(Self {
            public_words,
            word_log,
            gate_log,
            copy_log,
            regions,
            io_checks,
        })
    }

    /// The number of public words.
    pub fn public_words(&self) -> u32 {
        self.public_words
    }

    /// log2 of the witness words.
    pub fn word_log(&self) -> u32 {
        self.word_log
    }

    /// log2 of the gates.
    pub fn gate_log(&self) -> u32 {
        self.gate_log
    }

    /// log2 of the room for I/O checks.
    pub fn copy_log(&self) -> u32 {
        self.copy_log
    }

    /// The regions.
    pub fn regions(&self) -> &[Region] {
        &self.regions
    }

    /// The I/O checks.
    pub fn io_checks(&self) -> &[IoCheck] {
        &self.io_checks
    }

    /// Checks `witness` on `public` against every gate of every invocation, then every I/O
    /// check.
    ///
    /// The specification's `PublicInput` is any words, and the I/O checks read only the bits
    /// below each public value's width, so whoever encodes public inputs for a proof system
    /// must bind the rest. A statement's public values fit their widths.
    ///
    /// # Panics
    ///
    /// Panics if `public` does not have `public_words` words or `witness` does not have
    /// `2^word_log` words.
    pub fn check(&self, public: &[u64], witness: &[u64]) -> Result<(), Violation> {
        assert_eq!(
            public.len(),
            to_index(self.public_words),
            "one word per public word"
        );
        assert_eq!(
            witness.len(),
            1 << self.word_log,
            "2^word_log witness words"
        );
        for (index, region) in self.regions.iter().enumerate() {
            for invocation in 0..region.invocations {
                region
                    .chip
                    .check(region.words(witness, invocation))
                    .map_err(|gate| Violation::Gate {
                        region: index,
                        invocation,
                        gate,
                    })?;
            }
        }
        for (index, check) in self.io_checks.iter().enumerate() {
            let value = check
                .chip_ports
                .iter()
                .fold(check.public.evaluate(public), |sum, port| {
                    let region = &self.regions[to_index(port.region)];
                    sum ^ region.chip.io[to_index(port.port)]
                        .evaluate(region.words(witness, port.invocation))
                });
            if value != 0 {
                return Err(Violation::IoCheck(index));
            }
        }
        Ok(())
    }

    /// The system as JSON, in the field names of the specification's structures. A bit
    /// reference is `{"word": w, "bit": b}`. An operand's constant is an integer up to
    /// 2^64 − 1: exact for readers with arbitrary-precision numbers, as Lean's are, but not
    /// for readers that use doubles.
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "{{\"publicWords\":{},\"wordLog\":{},\"gateLog\":{},\"copyLog\":{},\"regions\":[",
            self.public_words, self.word_log, self.gate_log, self.copy_log
        ));
        for (index, region) in self.regions.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            let chip = &region.chip;
            out.push_str(&format!(
                "{{\"chip\":{{\"name\":\"{}\",\"wordLog\":{},\"gateLog\":{},\"numIO\":{}",
                chip.name,
                chip.word_log,
                chip.gate_log,
                chip.io.len()
            ));
            for (name, operands) in [
                ("a", &chip.a),
                ("b", &chip.b),
                ("c", &chip.c),
                ("io", &chip.io),
            ] {
                out.push_str(&format!(",\"{name}\":"));
                push_operands(&mut out, operands);
            }
            out.push_str(&format!(
                "}},\"invocations\":{},\"wordBase\":{},\"gateBase\":{}}}",
                region.invocations, region.word_base, region.gate_base
            ));
        }
        out.push_str("],\"ioChecks\":[");
        for (index, check) in self.io_checks.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            out.push_str("{\"chipPorts\":[");
            for (position, port) in check.chip_ports.iter().enumerate() {
                if position > 0 {
                    out.push(',');
                }
                out.push_str(&format!(
                    "{{\"region\":{},\"inv\":{},\"port\":{}}}",
                    port.region, port.invocation, port.port
                ));
            }
            out.push_str("],\"pub\":");
            push_operand(&mut out, &check.public);
            out.push('}');
        }
        out.push_str("]}");
        out
    }
}

fn push_operands(out: &mut String, operands: &[Operand]) {
    out.push('[');
    for (index, operand) in operands.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        push_operand(out, operand);
    }
    out.push(']');
}

/// `{"lanes":[[{"word":w,"bit":b},…],…],"const":constant}`.
fn push_operand(out: &mut String, operand: &Operand) {
    out.push_str("{\"lanes\":[");
    for (lane, bits) in operand.lanes.iter().enumerate() {
        if lane > 0 {
            out.push(',');
        }
        out.push('[');
        for (index, reference) in bits.iter().enumerate() {
            if index > 0 {
                out.push(',');
            }
            out.push_str(&format!(
                "{{\"word\":{},\"bit\":{}}}",
                reference.word, reference.bit
            ));
        }
        out.push(']');
    }
    out.push_str(&format!("],\"const\":{}}}", operand.constant));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A chip of one gate reading word 0, and a system of two regions of it.
    fn region(word_base: u64, gate_base: u64) -> Region {
        let mut operand = Operand::zero();
        operand.lanes[0].push(BitRef { word: 0, bit: 0 });
        let side = vec![operand];
        let chip = Chip::new(
            "one".to_owned(),
            0,
            0,
            [side.clone(), side.clone(), side],
            Vec::new(),
        )
        .unwrap();
        Region {
            chip,
            invocations: 1,
            word_base,
            gate_base,
        }
    }

    /// The constructors refuse what the specification's structures rule out, naming the
    /// condition, so no malformed system reaches a check or an export.
    #[test]
    fn malformed_parts_are_refused() {
        assert_eq!(
            ChipSystem::new(0, 1, 1, 0, vec![region(0, 0), region(1, 1)], Vec::new()).map(|_| ()),
            Ok(())
        );
        assert_eq!(
            ChipSystem::new(0, 1, 1, 0, vec![region(0, 0), region(0, 1)], Vec::new()),
            Err(Malformed::RegionsOverlap(0, 1))
        );
        assert_eq!(
            ChipSystem::new(0, 0, 1, 0, vec![region(1, 0)], Vec::new()),
            Err(Malformed::RegionTooLarge(0))
        );
        let check = IoCheck {
            chip_ports: vec![ChipIoRef {
                region: 0,
                invocation: 0,
                port: 0,
            }],
            public: Operand::zero(),
        };
        assert_eq!(
            ChipSystem::new(0, 0, 0, 0, vec![region(0, 0)], vec![check]),
            Err(Malformed::MissingPort(0))
        );
        let mut far = Operand::zero();
        far.lanes[3].push(BitRef { word: 1, bit: 0 });
        assert_eq!(
            Chip::new(
                "far".to_owned(),
                0,
                0,
                [vec![far], vec![Operand::zero()], vec![Operand::zero()]],
                Vec::new()
            ),
            Err(Malformed::BitOutOfRange)
        );
    }

    /// The JSON parses, and keeps a constant of 64 set bits exactly.
    #[test]
    fn a_full_constant_survives_the_json() {
        let mut constant = Operand::zero();
        constant.constant = u64::MAX;
        let mut out = String::new();
        push_operand(&mut out, &constant);
        let parsed: serde_json::Value = serde_json::from_str(&out).unwrap();
        assert_eq!(parsed["const"].as_u64(), Some(u64::MAX));
        assert_eq!(parsed["lanes"].as_array().map(Vec::len), Some(64));
    }
}
