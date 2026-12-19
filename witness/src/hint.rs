//! What a hint computes (`HintOp.eval` in `Epoch/Arithmetization/IR.lean`), on numbers below
//! `2^256`: a hinted vector holds 64 bits or fewer of it from bit `low`, and every operation's
//! result on field values in limbs is below `2^256`.

use crate::field::{self, U256};
use crate::program::{Hint, HintOp};
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;

/// `value` reduced modulo `modulus` as end-around addition reduces it: zero only for zero, and
/// `modulus` for a nonzero multiple of it (`wrapModulo`).
fn wrap_modulo(value: &BigUint, modulus: &BigUint) -> BigUint {
    if *value == BigUint::ZERO {
        return BigUint::ZERO;
    }
    let r = value % modulus;
    if r == BigUint::ZERO { modulus.clone() } else { r }
}

fn fold(x: &BigUint, j: u32) -> BigUint {
    wrap_modulo(x, &((BigUint::from(1u32) << (2 * j)) - 1u32))
}

/// `a₁ b₁ + a₂ b₂ + …` of `[a₁, b₁, a₂, b₂, …]`; an unpaired last argument adds nothing.
fn sum_products(args: &[BigUint]) -> BigUint {
    args.chunks_exact(2).map(|p| &p[0] * &p[1]).sum()
}

/// What hint `op` computes from arguments in limbs `(value, width)`, least significant first:
/// by `field` where it applies, else on big numbers.
pub fn compute(op: &HintOp, arguments: &[Vec<(u64, u32)>]) -> HintValue {
    let hint = Hint {
        op: op.clone(),
        arguments: arguments
            .iter()
            .map(|limbs| limbs.iter().map(|&(_, w)| (0, w)).collect())
            .collect(),
        low: 0,
        group: 0,
    };
    if hint.fast() {
        let a: Vec<U256> = arguments.iter().map(|l| number_fixed(l.iter().copied())).collect();
        hint.eval_fixed(&a)
    } else {
        let a: Vec<BigUint> = arguments.iter().map(|l| number(l.iter().copied())).collect();
        words(&op.eval(&a))
    }
}

/// What `hint` computes from arguments in limbs `(value, width)`, by `field` if `fast`.
pub fn compute_prepared(hint: &Hint, fast: bool, arguments: &[&[(u64, u32)]]) -> HintValue {
    if fast {
        let a: Vec<U256> = arguments.iter().map(|l| number_fixed(l.iter().copied())).collect();
        hint.eval_fixed(&a)
    } else {
        let a: Vec<BigUint> = arguments.iter().map(|l| number(l.iter().copied())).collect();
        words(&hint.op.eval(&a))
    }
}

impl HintOp {
    /// What the operation computes from `arguments`; zero for the wrong number of them.
    pub fn eval(&self, arguments: &[BigUint]) -> BigUint {
        match (self, arguments) {
            (HintOp::ProductRemainder(p), [a, b]) => a * b % p,
            (HintOp::ProductQuotient(p), [a, b]) => a * b / p,
            (HintOp::Quotient(p), [a, b]) => a * b.modpow(&(p - 2u32), p) % p,
            (HintOp::Fold(j), [x]) => fold(x, *j),
            (HintOp::Cyclic(j), [x]) => {
                let f = fold(x, *j);
                let low = &f & ((BigUint::from(1u32) << *j) - 1u32);
                wrap_modulo(&(low + (&f >> *j)), &((BigUint::from(1u32) << *j) - 1u32))
            }
            (HintOp::Negacyclic(j), [x]) => fold(x, *j) % ((BigUint::from(1u32) << *j) + 1u32),
            (HintOp::SumProductsRemainder(p), args) => sum_products(args) % p,
            (HintOp::SumProductsQuotient(p), args) => sum_products(args) / p,
            (HintOp::ScalarSplit(a, b), [k]) => packed_sub_scalars(short_split(a, b, k)),
            (HintOp::MultiplyPointX, [x, y, k]) => multiply_point(x, y, k).0,
            (HintOp::MultiplyPointY, [x, y, k]) => multiply_point(x, y, k).1,
            _ => BigUint::ZERO,
        }
    }
}

/// The words a hint's value is kept in: 512 bits, enough for every operation's result (the
/// scalar split packs 264).
pub const HINT_WORDS: usize = 8;

/// A hint's value, least significant word first.
pub type HintValue = [u64; HINT_WORDS];

/// A 256-bit value as a hint's value.
pub fn widen(x: U256) -> HintValue {
    let mut out = [0u64; HINT_WORDS];
    out[..4].copy_from_slice(&x);
    out
}

/// The low 512 bits of `x` as a hint's value.
pub fn words(x: &BigUint) -> HintValue {
    let mut out = [0u64; HINT_WORDS];
    for (o, d) in out.iter_mut().zip(x.iter_u64_digits()) {
        *o = d;
    }
    out
}

/// The number whose limbs are `limbs` (value, width), least significant first.
pub fn number(limbs: impl Iterator<Item = (u64, u32)>) -> BigUint {
    let mut digits: Vec<u32> = Vec::new();
    let (mut acc, mut bits): (u128, u32) = (0, 0);
    for (v, w) in limbs {
        acc |= (v as u128) << bits;
        bits += w;
        while bits >= 32 {
            digits.push(acc as u32);
            acc >>= 32;
            bits -= 32;
        }
    }
    if bits > 0 {
        digits.push(acc as u32);
    }
    BigUint::new(digits)
}

/// Bits `low` to `low + w - 1` of the hint's value `r`.
pub fn bits(r: &HintValue, low: u32, w: u32) -> u64 {
    let (word, shift) = ((low / 64) as usize, low % 64);
    let mut v = r.get(word).copied().unwrap_or(0) >> shift;
    if shift > 0 {
        v |= r.get(word + 1).copied().unwrap_or(0) << (64 - shift);
    }
    v & crate::chip::mask(w)
}

/// The low 256 bits of `x` as four words.
fn u256(x: &BigUint) -> U256 {
    let mut out = [0u64; 4];
    for (o, d) in out.iter_mut().zip(x.iter_u64_digits()) {
        *o = d;
    }
    out
}

/// A modulus as four words, if it is below `2^256`.
fn fixed(p: &BigUint) -> Option<U256> {
    (p.iter_u64_digits().count() <= 4).then(|| u256(p))
}

impl Hint {
    /// Whether `field` computes this hint: every argument at most 256 bits, a product's modulus
    /// nonzero and below `2^256`, a quotient's odd and below `2^255`.
    pub fn fast(&self) -> bool {
        let narrow = self
            .arguments
            .iter()
            .all(|limbs| limbs.iter().map(|&(_, w)| w).sum::<u32>() <= 256);
        narrow
            && match &self.op {
                HintOp::ProductRemainder(p) | HintOp::ProductQuotient(p) => {
                    fixed(p).is_some_and(|p| p != [0; 4])
                }
                HintOp::Quotient(p) => {
                    fixed(p).is_some_and(|p| p[0] & 1 == 1 && p[3] >> 63 == 0 && p != [1, 0, 0, 0])
                }
                HintOp::Fold(j) | HintOp::Cyclic(j) | HintOp::Negacyclic(j) => (1..=31).contains(j),
                HintOp::SumProductsRemainder(p) | HintOp::SumProductsQuotient(p) => {
                    // Every argument within 256 bits and the sum below 2^512.
                    let widths: Vec<u32> = self
                        .arguments
                        .iter()
                        .map(|limbs| limbs.iter().map(|&(_, w)| w).sum())
                        .collect();
                    let pairs = widths.len() / 2;
                    let largest = widths.chunks_exact(2).map(|w| w[0] + w[1]).max().unwrap_or(0);
                    fixed(p).is_some_and(|p| p != [0; 4])
                        && widths.iter().all(|&w| w <= 256)
                        && largest + (usize::BITS - pairs.leading_zeros()) <= 511
                }
                HintOp::ScalarSplit(..)
                | HintOp::MultiplyPointX
                | HintOp::MultiplyPointY => false,
            }
    }

    /// What the hint computes from arguments `arguments`, each below `2^256`, by `field`; for a
    /// hint that is `fast`.
    /// What the hint computes from arguments `arguments`, each below `2^256`, by `field`; for a
    /// hint that is `fast`.
    pub fn eval_fixed(&self, arguments: &[U256]) -> HintValue {
        match &self.op {
            HintOp::SumProductsRemainder(p) => widen(field::sum_products(arguments, &u256(p)).1),
            HintOp::SumProductsQuotient(p) => field::sum_products(arguments, &u256(p)).0,
            _ => widen(self.eval_fast(arguments)),
        }
    }

    pub fn eval_fast(&self, arguments: &[U256]) -> U256 {
        let wide = |x: u64| [x, 0, 0, 0];
        match (&self.op, arguments) {
            (HintOp::ProductRemainder(p), [a, b]) => field::product(a, b, &u256(p)).1,
            (HintOp::ProductQuotient(p), [a, b]) => field::product(a, b, &u256(p)).0,
            (HintOp::Quotient(p), [a, b]) => field::quotient(a, b, &u256(p)),
            (HintOp::Fold(j), [x]) => wide(field::residues(x, *j)[0]),
            (HintOp::Cyclic(j), [x]) => wide(field::residues(x, *j)[1]),
            (HintOp::Negacyclic(j), [x]) => wide(field::residues(x, *j)[2]),
            _ => [0; 4],
        }
    }
}

/// The number whose limbs are `limbs` (value, width), least significant first, at most 256 bits.
pub fn number_fixed(limbs: impl Iterator<Item = (u64, u32)>) -> U256 {
    let mut out = [0u64; 4];
    let mut bit = 0u32;
    for (v, w) in limbs {
        let (word, shift) = ((bit / 64) as usize, bit % 64);
        if word < 4 {
            out[word] |= v << shift;
            if shift > 0 && word + 1 < 4 {
                out[word + 1] |= v >> (64 - shift);
            }
        }
        bit += w;
    }
    out
}

/// How many bits `n` has: zero for zero (`bitLength`).
fn bit_length(n: &BigInt) -> u64 {
    n.magnitude().bits()
}

type Eisenstein = (BigInt, BigInt);

/// The product of two Eisenstein integers `x₀ + x₁ ω`, with `ω² = -1 - ω` (`eisensteinProduct`).
fn eisenstein_product(x: &Eisenstein, y: &Eisenstein) -> Eisenstein {
    (&x.0 * &y.0 - &x.1 * &y.1, &x.0 * &y.1 + &x.1 * &y.0 - &x.1 * &y.1)
}

/// `shortSplit a b k` of `Epoch/Arithmetization/IR.lean`: the shortest remainder, with its
/// cofactor, of Euclid's algorithm on `a - b ω` and `k` reduced modulo `a² + ab + b²`, its
/// quotients rounded to nearest with halves up; `(0, 0, 1, 0)` if there is none.
fn short_split(a: &BigUint, b: &BigUint, k: &BigUint) -> [BigInt; 4] {
    let q = a * a + a * b + b * b;
    let reduced = BigInt::from(k % &q);
    let zero = || BigInt::from(0);
    let mut r0: Eisenstein = (BigInt::from(a.clone()), -BigInt::from(b.clone()));
    let mut r1: Eisenstein = (reduced.clone(), zero());
    let mut t0: Eisenstein = (zero(), zero());
    let mut t1: Eisenstein = (BigInt::from(1), zero());
    let mut best: Option<(u64, Eisenstein, Eisenstein)> = None;
    for _ in 0..5 * bit_length(&reduced) {
        if r1.0.sign() == Sign::NoSign && r1.1.sign() == Sign::NoSign {
            break;
        }
        let size = bit_length(&r1.0)
            .max(bit_length(&r1.1))
            .max(bit_length(&t1.0).max(bit_length(&t1.1)));
        let t_nonzero = t1.0.sign() != Sign::NoSign || t1.1.sign() != Sign::NoSign;
        if t_nonzero && best.as_ref().is_none_or(|b| size < b.0) {
            best = Some((size, r1.clone(), t1.clone()));
        }
        let norm = &r1.0 * &r1.0 - &r1.0 * &r1.1 + &r1.1 * &r1.1;
        let scaled = eisenstein_product(&r0, &(&r1.0 - &r1.1, -r1.1.clone()));
        let two_norm = &norm * 2;
        let quotient: Eisenstein = (
            Integer::div_floor(&(&scaled.0 * 2 + &norm), &two_norm),
            Integer::div_floor(&(&scaled.1 * 2 + &norm), &two_norm),
        );
        let after = |x: &Eisenstein, y: &Eisenstein| {
            let p = eisenstein_product(&quotient, y);
            (&x.0 - p.0, &x.1 - p.1)
        };
        let (r2, t2) = (after(&r0, &r1), after(&t0, &t1));
        r0 = std::mem::replace(&mut r1, r2);
        t0 = std::mem::replace(&mut t1, t2);
    }
    match best {
        Some((_, r, t)) => [r.0, r.1, t.0, t.1],
        None => [zero(), zero(), BigInt::from(1), zero()],
    }
}

/// The four sub-scalars' 66 bits each, `E + 2^65 e` for `w = 2E - (2^65 - 1) - e`, the first
/// lowest (`packedSubScalars`).
fn packed_sub_scalars(w: [BigInt; 4]) -> BigUint {
    let two65 = BigInt::from(1) << 65u32;
    let two66 = BigInt::from(1) << 66u32;
    w.iter().enumerate().fold(BigUint::ZERO, |acc, (i, w)| {
        let shifted = (w + &two65).max(BigInt::from(0)).mod_floor(&two66);
        let packed: BigInt = (&shifted >> 1u32) + (&two65 * (1 - (&shifted & BigInt::from(1))));
        acc + (packed.to_biguint().unwrap() << (66 * i))
    })
}

/// `[k] (x, y)` on Pallas, `(0, 0)` the point at infinity, as the spec's complete addition gives
/// it (`multiplyPoint`): by doubling and adding in Jacobian coordinates, one inverse at the end.
pub fn multiply_point(x: &BigUint, y: &BigUint, k: &BigUint) -> (BigUint, BigUint) {
    let p = crate::hints::prime();
    let m = |a: &BigUint, b: &BigUint| a * b % &p;
    let s = |a: &BigUint, b: &BigUint| (a + &p - b % &p) % &p;
    let zero = BigUint::ZERO;
    if (x == &zero && y == &zero) || k == &zero {
        return (zero.clone(), zero);
    }
    let (px, py) = (x % &p, y % &p);
    // (X, Y, Z), the point at infinity where Z is zero.
    let double = |(x1, y1, z1): (BigUint, BigUint, BigUint)| {
        if z1 == BigUint::ZERO || y1 == BigUint::ZERO {
            return (BigUint::ZERO, BigUint::from(1u32), BigUint::ZERO);
        }
        let a = m(&x1, &x1);
        let b = m(&y1, &y1);
        let c = m(&b, &b);
        let xb = (&x1 + &b) % &p;
        let d = m(&BigUint::from(2u32), &s(&s(&m(&xb, &xb), &a), &c));
        let e = m(&BigUint::from(3u32), &a);
        let f = m(&e, &e);
        let x3 = s(&f, &m(&BigUint::from(2u32), &d));
        let y3 = s(&m(&e, &s(&d, &x3)), &m(&BigUint::from(8u32), &c));
        let z3 = m(&BigUint::from(2u32), &m(&y1, &z1));
        (x3, y3, z3)
    };
    let mut acc = (BigUint::ZERO, BigUint::from(1u32), BigUint::ZERO);
    for i in (0..k.bits()).rev() {
        acc = double(acc);
        if k.bit(i) {
            acc = if acc.2 == BigUint::ZERO {
                (px.clone(), py.clone(), BigUint::from(1u32))
            } else {
                let (x1, y1, z1) = acc.clone();
                let zz = m(&z1, &z1);
                let u2 = m(&px, &zz);
                let s2 = m(&py, &m(&z1, &zz));
                let h = s(&u2, &x1);
                let r = s(&s2, &y1);
                if h == BigUint::ZERO {
                    if r == BigUint::ZERO {
                        double(acc)
                    } else {
                        (BigUint::ZERO, BigUint::from(1u32), BigUint::ZERO)
                    }
                } else {
                    let hh = m(&h, &h);
                    let hhh = m(&h, &hh);
                    let v = m(&x1, &hh);
                    let x3 = s(&s(&m(&r, &r), &hhh), &m(&BigUint::from(2u32), &v));
                    let y3 = s(&m(&r, &s(&v, &x3)), &m(&y1, &hhh));
                    (x3, y3, m(&z1, &h))
                }
            };
        }
    }
    if acc.2 == BigUint::ZERO {
        return (BigUint::ZERO, BigUint::ZERO);
    }
    let inv = acc.2.modpow(&(&p - 2u32), &p);
    let inv2 = m(&inv, &inv);
    (m(&acc.0, &inv2), m(&acc.1, &m(&inv2, &inv)))
}
