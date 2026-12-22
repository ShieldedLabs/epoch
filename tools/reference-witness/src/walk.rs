//! A walk of a circuit's frames that fills each frame with a native writer where one is
//! known for its chip, and otherwise runs the chip's witness steps a bit at a time.
//!
//! It reads the circuit as the reference loads it. It runs only the steps the circuits of
//! this repository need outside the hash chips, and fails on any other.

use crate::native::Writer;
use epoch_joinsplit::r1cs::CircuitLayout;
use epoch_joinsplit::r1cs::circuit::{ArgSpan, Bus, Step};

struct Walk<'a> {
    circuit: &'a CircuitLayout,
    writers: &'a [Option<Writer>],
    private: &'a [u8],
    unit: bool,
}

fn get(words: &[u64], base: usize, unit: bool, pin: u32) -> bool {
    if pin == 0 {
        return unit;
    }
    let bit = pin as usize - 1;
    words[base + bit / 64] >> (bit % 64) & 1 == 1
}

fn set(words: &mut [u64], base: usize, pin: u32, value: bool) {
    let bit = pin as usize - 1;
    let word = &mut words[base + bit / 64];
    *word = *word & !(1 << (bit % 64)) | u64::from(value) << (bit % 64);
}

/// `count` bits, at most 64, from pin `pin` of the frame at `base`.
fn read(words: &[u64], base: usize, pin: u32, count: u32) -> u64 {
    let bit = pin as usize - 1;
    let (word, shift) = (base + bit / 64, bit % 64);
    let mut value = words[word] >> shift;
    if shift + count as usize > 64 {
        value |= words[word + 1] << (64 - shift);
    }
    if count < 64 { value & ((1 << count) - 1) } else { value }
}

/// Writes the low `count` bits of `value`, at most 64, from pin `pin` of the frame at `base`.
fn write(words: &mut [u64], base: usize, pin: u32, count: u32, value: u64) {
    let bit = pin as usize - 1;
    let (word, shift) = (base + bit / 64, bit % 64);
    let mask = if count < 64 { (1u64 << count) - 1 } else { u64::MAX };
    words[word] = words[word] & !(mask << shift) | (value & mask) << shift;
    if shift + count as usize > 64 {
        let spill = 64 - shift;
        words[word + 1] = words[word + 1] & !(mask >> spill) | (value & mask) >> spill;
    }
}

fn copy(words: &mut [u64], from: (usize, u32), to: (usize, u32), count: u32) {
    let mut done = 0;
    while done < count {
        let n = (count - done).min(64);
        let value = read(words, from.0, from.1 + done, n);
        write(words, to.0, to.1 + done, n, value);
        done += n;
    }
}

/// Copies `count` bits of `bytes`, from bit `bit`, to pin `pin` of the frame at `base`.
fn copy_bytes(words: &mut [u64], bytes: &[u8], bit: usize, base: usize, pin: u32, count: u32) {
    let mut done = 0;
    while done < count {
        let n = (count - done).min(56);
        let at = bit + done as usize;
        let mut chunk = [0u8; 8];
        let end = bytes.len().min(at / 8 + 8);
        chunk[..end - at / 8].copy_from_slice(&bytes[at / 8..end]);
        write(words, base, pin + done, n, u64::from_le_bytes(chunk) >> (at % 8));
        done += n;
    }
}

impl<'a> Walk<'a> {
    fn base(&self, node: usize) -> usize {
        let node = self.circuit.nodes.frame(node);
        let group = &self.circuit.groups[self.circuit.group_of_chip[node.chip_idx].unwrap()];
        group.word_base + (node.inv_idx << self.circuit.defs[node.chip_idx].word_stride_log)
    }

    fn take(&mut self, bytes: usize) -> Result<&'a [u8], String> {
        let (taken, rest) = self.private.split_at_checked(bytes).ok_or("the private bytes run out")?;
        self.private = rest;
        Ok(taken)
    }

    fn form(&self, words: &[u64], base: usize, bus: &Bus, i: usize) -> bool {
        bus.form(i).iter().fold(false, |v, &pin| v ^ get(words, base, self.unit, pin))
    }

    fn frame(&mut self, node: usize, words: &mut [u64]) -> Result<(), String> {
        let circuit = self.circuit;
        let frame = circuit.nodes.frame(node);
        let chip = &circuit.defs[frame.chip_idx];
        let base = self.base(node);
        if let Some(writer) = self.writers[frame.chip_idx] {
            writer(&mut words[base..base + chip.used_words]);
            return Ok(());
        }
        let mut slots: Vec<Option<&[u8]>> = vec![None; chip.program.priv_slots];
        for step in &chip.program.steps {
            match step {
                Step::Priv { out_pin, bits } => {
                    let bytes = self.take((*bits as usize).div_ceil(8))?;
                    copy_bytes(words, bytes, 0, base, *out_pin, *bits);
                }
                Step::Affine { out_pin, vals } => {
                    for i in 0..vals.len() {
                        let value = self.form(words, base, vals, i);
                        set(words, base, out_pin + i as u32, value);
                    }
                }
                Step::Products { out_pin, a, b } => {
                    for i in 0..a.len() {
                        let value = self.form(words, base, a, i) & self.form(words, base, b, i);
                        set(words, base, out_pin + i as u32, value);
                    }
                }
                Step::Mux { out_pin, dir, x, y } => {
                    let second = dir.iter().fold(false, |v, &p| v ^ get(words, base, self.unit, p));
                    let chosen = if second { y } else { x };
                    for i in 0..chosen.len() {
                        let value = self.form(words, base, chosen, i);
                        set(words, base, out_pin + i as u32, value);
                    }
                }
                Step::PackedAdd { out_pin, chunks } => {
                    let unit = if self.unit { u64::MAX } else { 0 };
                    let (mut carry, mut pin) = (0u128, *out_pin);
                    for c in chunks {
                        let x = read(words, base, c.x_pin.max(1), c.bits) & mask_of(c.x_pin);
                        let y = read(words, base, c.y_pin.max(1), c.bits) & mask_of(c.y_pin);
                        let sum = u128::from(x ^ c.x_mask & unit) + u128::from(y ^ c.y_mask & unit) + carry;
                        write(words, base, pin, c.bits, sum as u64);
                        carry = sum >> c.bits;
                        pin += c.bits;
                    }
                }
                Step::AddMasked { out_pin, x, y, mask } => {
                    let mut carry = false;
                    for i in 0..x.len() {
                        let (a, b) = (self.form(words, base, x, i), self.form(words, base, y, i));
                        let masked = !mask.is_empty() && self.form(words, base, mask, i);
                        set(words, base, out_pin + i as u32, a ^ b ^ carry ^ masked);
                        carry = a & b | carry & (a ^ b);
                    }
                }
                Step::Call { site_idx } => {
                    let site = &chip.program.calls[*site_idx as usize];
                    let child = frame.child_nodes[*site_idx as usize] as usize;
                    let callee = self.base(child);
                    if site.ret_pin != 0 || site.ret_bits != 0 {
                        return Err(format!("{}: a call returns into its caller", chip.name));
                    }
                    let mut pin = 1u32;
                    for span in &site.arg_spans {
                        match span {
                            ArgSpan::Fill { one, len } => {
                                if *one {
                                    (0..*len).for_each(|i| set(words, callee, pin + i, true));
                                }
                                pin += len;
                            }
                            ArgSpan::Pins { start_pin, len } => {
                                copy(words, (base, *start_pin), (callee, pin), *len);
                                pin += len;
                            }
                            ArgSpan::Priv { slot, start_bit, len } => {
                                let slot = *slot as usize;
                                if slots[slot].is_none() {
                                    slots[slot] = Some(self.take(chip.program.priv_slot_bits[slot] / 8)?);
                                }
                                let bytes = slots[slot].unwrap();
                                copy_bytes(words, bytes, *start_bit as usize, callee, pin, *len);
                                pin += len;
                            }
                            ArgSpan::ChildOut { call_idx, start_bit, len } => {
                                let source = frame.child_nodes[*call_idx as usize] as usize;
                                let output = &circuit.defs[circuit.nodes.frame(source).chip_idx].program.output;
                                let from = self.base(source);
                                if let Bus::Span { first, .. } = output {
                                    copy(words, (from, first + start_bit), (callee, pin), *len);
                                } else {
                                    for i in 0..*len {
                                        let value = self.form(words, from, output, (start_bit + i) as usize);
                                        set(words, callee, pin + i, value);
                                    }
                                }
                                pin += len;
                            }
                            ArgSpan::Bus(bus) => {
                                for i in 0..bus.len() {
                                    let value = self.form(words, base, bus, i);
                                    set(words, callee, pin + i as u32, value);
                                }
                                pin += bus.len() as u32;
                            }
                        }
                    }
                    self.frame(child, words)?;
                }
                other => {
                    let text = format!("{other:?}");
                    let kind = text.split(|c: char| !c.is_alphanumeric()).next().unwrap_or("");
                    return Err(format!("{}: this walk does not run a {kind} step", chip.name));
                }
            }
        }
        Ok(())
    }
}

/// An operand at pin 0 is a constant, which the chunk's mask holds: it reads no bits.
fn mask_of(pin: u32) -> u64 {
    if pin == 0 { 0 } else { u64::MAX }
}

/// Fills `words` with the witness of `circuit`, as the reference's generator does, with the
/// frames of each chip that has a writer in `writers` written by it.
pub fn fill(
    circuit: &CircuitLayout,
    writers: &[Option<Writer>],
    public: &[u64],
    private: &[u8],
    words: &mut [u64],
) -> Result<(), String> {
    words.fill(0);
    let mut walk = Walk { circuit, writers, private, unit: public[0] & 1 == 1 };
    let root = walk.base(0);
    words[root..root + public.len() - 1].copy_from_slice(&public[1..]);
    walk.frame(0, words)?;
    if !walk.private.is_empty() {
        return Err(format!("{} private bytes are left over", walk.private.len()));
    }
    words[..public.len()].copy_from_slice(public);
    Ok(())
}
