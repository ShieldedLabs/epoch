//! Hints: the private inputs a call's chip takes that are not the program's own inputs (a slope,
//! quotients, residues), computed from the call's other inputs. Each is the computation of
//! `Epoch/Check/FieldHints.lean` and `Epoch/Check/HashCircuit.lean` for one chip, keyed by the
//! chip's name; it returns the hint inputs in the order of the chip's interface.

use num_bigint::BigUint;

/// The Pallas base field's modulus, as `Gadgets.FieldProduct.prime`.
pub fn prime() -> BigUint {
    (BigUint::from(1u8) << 254u32)
        + "45560315531419706090280762371685220353"
            .parse::<BigUint>()
            .unwrap()
}

/// The widths of the residue pairs, as `Gadgets.FieldProduct.pairWidths`.
const PAIR_WIDTHS: [u32; 10] = [16, 17, 19, 22, 23, 25, 26, 27, 29, 31];

/// A field value from its four limbs at `limbs[at..at + 4]`.
fn value(limbs: &[Option<u64>], at: usize) -> Option<BigUint> {
    let mut v = BigUint::ZERO;
    for k in (0..4).rev() {
        v = (v << 64u32) + limbs[at + k]?;
    }
    Some(v)
}

/// The four limbs of a value below `2^255`, least significant first (`limbsOf`).
fn push_limbs(x: &BigUint, out: &mut Vec<u64>) {
    let digits = x.to_u64_digits();
    for k in 0..4 {
        out.push(digits.get(k).copied().unwrap_or(0));
    }
}

/// `x` modulo `2^k - 1`, for `x` below `2^256` and `k` below 64, as end-around addition of its
/// `k`-bit chunks gives it (zero only for zero), which is `wrap x (2^k - 1)`.
fn fold(x: &[u64; 4], k: u32) -> u64 {
    let modulus = (1u64 << k) - 1;
    let mut acc: u128 = 0;
    let mut bit = 0u32;
    while bit < 256 {
        let (word, offset) = ((bit / 64) as usize, bit % 64);
        let mut chunk = x[word] >> offset;
        if offset + k > 64 && word + 1 < 4 {
            chunk |= x[word + 1] << (64 - offset);
        }
        acc += (chunk & modulus) as u128;
        bit += k;
    }
    while acc > modulus as u128 {
        acc = (acc & modulus as u128) + (acc >> k);
    }
    acc as u64
}

/// For each width, the fold and the two residues of each of `values` (`residuesOf`).
fn push_residues(values: &[&BigUint], out: &mut Vec<u64>) {
    let limbs: Vec<[u64; 4]> = values
        .iter()
        .map(|v| {
            let d = v.to_u64_digits();
            std::array::from_fn(|k| d.get(k).copied().unwrap_or(0))
        })
        .collect();
    for &j in &PAIR_WIDTHS {
        let cyclic = (1u64 << j) - 1;
        for x in &limbs {
            let f = fold(x, 2 * j);
            let sum = (f & cyclic) + (f >> j);
            let wrapped = if sum == 0 {
                0
            } else if sum.is_multiple_of(cyclic) {
                cyclic
            } else {
                sum % cyclic
            };
            out.push(f);
            out.push(wrapped);
            out.push(f % ((1u64 << j) + 1));
        }
    }
}

fn subtract(a: &BigUint, b: &BigUint, p: &BigUint) -> BigUint {
    (a + p - (b % p)) % p
}

/// The field product chip's hints, from `a` (inputs 0–3), `b` (4–7) and `r` (12–15): the
/// quotient's limbs, then the residues of `a`, `b`, the quotient and `r`.
fn field_product(inputs: &[Option<u64>], p: &BigUint) -> Option<Vec<u64>> {
    let (a, b, r) = (value(inputs, 0)?, value(inputs, 4)?, value(inputs, 12)?);
    let q = (&a * &b) / p;
    let mut out = Vec::new();
    push_limbs(&q, &mut out);
    push_residues(&[&a, &b, &q, &r], &mut out);
    Some(out)
}

/// The table step chip's hints, from the point (inputs 0–7) and the entry (8–15): the limbs of
/// the slope, the square's quotient and remainder, and the two products, then the residues of
/// the slope, the quotient and the square. Only the chord case: the point's and the entry's `x`
/// differ.
fn table_step(inputs: &[Option<u64>], p: &BigUint) -> Option<Vec<u64>> {
    let (x, y, u, v) = (
        value(inputs, 0)?,
        value(inputs, 4)?,
        value(inputs, 8)?,
        value(inputs, 12)?,
    );
    let run = subtract(&u, &x, p);
    let slope = subtract(&v, &y, p) * run.modpow(&(p - 2u8), p) % p;
    let squared = &slope * &slope;
    let (quotient, square) = (&squared / p, &squared % p);
    let sum_x = subtract(&subtract(&square, &x, p), &u, p);
    let step = subtract(&x, &sum_x, p);
    let mut out = Vec::new();
    for value in [
        &slope,
        &quotient,
        &square,
        &(&slope * &run % p),
        &(&slope * &step % p),
    ] {
        push_limbs(value, &mut out);
    }
    push_residues(&[&slope, &quotient, &square], &mut out);
    Some(out)
}

/// The hints of a call of chip `name` whose known inputs are `inputs` (in interface order, `None`
/// where a hint goes), or `None` if the chip has no hints or an input they need is missing.
pub fn hints(name: &str, inputs: &[Option<u64>], p: &BigUint) -> Option<Vec<u64>> {
    match name {
        "pallas field product" => field_product(inputs, p),
        "pallas table step" => table_step(inputs, p),
        _ => None,
    }
}

/// Whether chip `name` computes hints for its calls.
/// Unless `EPOCH_WITNESS_GIVEN_HINTS` is set, which takes every private input as given (for
/// timing a program whose private inputs are all supplied).
pub fn has_hints(name: &str) -> bool {
    std::env::var_os("EPOCH_WITNESS_GIVEN_HINTS").is_none()
        && matches!(name, "pallas field product" | "pallas table step")
}
