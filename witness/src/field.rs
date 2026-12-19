//! Hint arithmetic on numbers below `2^256` in four 64-bit words, least significant first: the
//! fast path of `HintOp::eval` for an odd modulus below `2^255` and arguments of at most 256 bits,
//! with the same results (checked against it in the tests).

/// A number below `2^256`.
pub type U256 = [u64; 4];

fn is_zero(x: &U256) -> bool {
    x.iter().all(|&w| w == 0)
}

fn less(x: &U256, y: &U256) -> bool {
    for i in (0..4).rev() {
        if x[i] != y[i] {
            return x[i] < y[i];
        }
    }
    false
}

/// `x - y`, for `y <= x`.
fn sub(x: &U256, y: &U256) -> U256 {
    let mut out = [0u64; 4];
    let mut borrow = 0u64;
    for i in 0..4 {
        let (d, b1) = x[i].overflowing_sub(y[i]);
        let (d, b2) = d.overflowing_sub(borrow);
        out[i] = d;
        borrow = (b1 | b2) as u64;
    }
    out
}

/// `x + y`, for a sum below `2^256`.
fn add(x: &U256, y: &U256) -> U256 {
    let mut out = [0u64; 4];
    let mut carry = 0u64;
    for i in 0..4 {
        let s = x[i] as u128 + y[i] as u128 + carry as u128;
        out[i] = s as u64;
        carry = (s >> 64) as u64;
    }
    out
}

fn half(x: &U256) -> U256 {
    let mut out = [0u64; 4];
    for i in 0..4 {
        out[i] = (x[i] >> 1) | if i < 3 { x[i + 1] << 63 } else { 0 };
    }
    out
}

/// `x * y`, in eight words.
fn mul(x: &U256, y: &U256) -> [u64; 8] {
    let mut out = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let t = x[i] as u128 * y[j] as u128 + out[i + j] as u128 + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        out[i + 4] = carry as u64;
    }
    out
}

/// `n / d` and `n % d` for a nonzero `d` (Knuth's algorithm D), the quotient's low 256 bits.
fn divide(n: &[u64; 8], d: &U256) -> (U256, U256) {
    let (q, r) = divide_full(n, d);
    ([q[0], q[1], q[2], q[3]], r)
}

/// `n / d` and `n % d` for a nonzero `d` (Knuth's algorithm D).
fn divide_full(n: &[u64; 8], d: &U256) -> ([u64; 8], U256) {
    let dl = 4 - d.iter().rev().take_while(|&&w| w == 0).count();
    let shift = d[dl - 1].leading_zeros();
    // Normalize: the divisor's top word has its top bit set.
    let mut v = [0u64; 4];
    for i in (0..dl).rev() {
        v[i] = d[i] << shift | if shift > 0 && i > 0 { d[i - 1] >> (64 - shift) } else { 0 };
    }
    let mut u = [0u64; 9];
    u[8] = if shift > 0 { n[7] >> (64 - shift) } else { 0 };
    for i in (0..8).rev() {
        u[i] = n[i] << shift | if shift > 0 && i > 0 { n[i - 1] >> (64 - shift) } else { 0 };
    }
    let mut q = [0u64; 8];
    let b = 1u128 << 64;
    for j in (0..=8 - dl).rev() {
        let top = (u[j + dl] as u128) << 64 | u[j + dl - 1] as u128;
        let mut qhat = top / v[dl - 1] as u128;
        let mut rhat = top % v[dl - 1] as u128;
        while qhat >= b
            || (dl >= 2 && qhat * v[dl - 2] as u128 > (rhat << 64 | u[j + dl - 2] as u128))
        {
            qhat -= 1;
            rhat += v[dl - 1] as u128;
            if rhat >= b {
                break;
            }
        }
        // u[j..=j+dl] -= qhat * v
        let mut borrow: i128 = 0;
        let mut carry: u128 = 0;
        for i in 0..dl {
            let p = qhat * v[i] as u128 + carry;
            carry = p >> 64;
            let t = u[i + j] as i128 - (p as u64) as i128 + borrow;
            u[i + j] = t as u64;
            borrow = t >> 64;
        }
        let t = u[j + dl] as i128 - carry as i128 + borrow;
        u[j + dl] = t as u64;
        if t < 0 {
            // Added back: qhat was one too large.
            qhat -= 1;
            let mut c = 0u128;
            for i in 0..dl {
                let s = u[i + j] as u128 + v[i] as u128 + c;
                u[i + j] = s as u64;
                c = s >> 64;
            }
            u[j + dl] = u[j + dl].wrapping_add(c as u64);
        }
        q[j] = qhat as u64;
    }
    let mut r = [0u64; 4];
    for i in 0..dl {
        r[i] = u[i] >> shift | if shift > 0 { u[i + 1] << (64 - shift) } else { 0 };
    }
    (q, r)
}

/// `x` modulo `p`.
fn reduce(x: &U256, p: &U256) -> U256 {
    divide(&[x[0], x[1], x[2], x[3], 0, 0, 0, 0], p).1
}

/// `1 / a` modulo the odd prime `p < 2^255`, for `a < p`; zero for zero (binary extended
/// Euclid).
fn inverse(a: &U256, p: &U256) -> U256 {
    if is_zero(a) {
        return [0; 4];
    }
    let one = [1, 0, 0, 0];
    let (mut u, mut v) = (*a, *p);
    let (mut x1, mut x2) = (one, [0u64; 4]);
    let halve = |x: &U256| if x[0] & 1 == 0 { half(x) } else { half(&add(x, p)) };
    let minus = |x: &U256, y: &U256| if less(x, y) { sub(&add(x, p), y) } else { sub(x, y) };
    while u != one && v != one {
        while u[0] & 1 == 0 {
            u = half(&u);
            x1 = halve(&x1);
        }
        while v[0] & 1 == 0 {
            v = half(&v);
            x2 = halve(&x2);
        }
        if less(&u, &v) {
            v = sub(&v, &u);
            x2 = minus(&x2, &x1);
        } else {
            u = sub(&u, &v);
            x1 = minus(&x1, &x2);
        }
    }
    if u == one { x1 } else { x2 }
}

/// `a₁ b₁ + a₂ b₂ + …` of `[a₁, b₁, a₂, b₂, …]`, divided by `p` and modulo `p`; an unpaired last
/// argument adds nothing. The sum must be below `2^512`.
pub fn sum_products(args: &[U256], p: &U256) -> ([u64; 8], U256) {
    let mut sum = [0u64; 8];
    for pair in args.chunks_exact(2) {
        let product = mul(&pair[0], &pair[1]);
        let mut carry = 0u128;
        for (s, &x) in sum.iter_mut().zip(&product) {
            let t = *s as u128 + x as u128 + carry;
            *s = t as u64;
            carry = t >> 64;
        }
    }
    divide_full(&sum, p)
}

/// `[k] (x, y)` on Pallas, of the base field's prime `p`, `(0, 0)` the point at infinity: as
/// `hint::multiply_point` computes it on big numbers (Jacobian doubling and adding from `k`'s top
/// bit, one inverse at the end), on four words.
pub fn multiply_point(x: &U256, y: &U256, k: &U256, p: &U256) -> (U256, U256) {
    let zero = [0u64; 4];
    let one = [1, 0, 0, 0];
    if (is_zero(x) && is_zero(y)) || is_zero(k) {
        return (zero, zero);
    }
    let m = |a: &U256, b: &U256| product(a, b, p).1;
    let ad = |a: &U256, b: &U256| {
        let t = add(a, b);
        if less(&t, p) { t } else { sub(&t, p) }
    };
    let sb = |a: &U256, b: &U256| if less(a, b) { sub(&add(a, p), b) } else { sub(a, b) };
    let small = |n: u64| [n, 0, 0, 0];
    let (px, py) = (reduce(x, p), reduce(y, p));
    let infinity = (zero, one, zero);
    let double = |(x1, y1, z1): (U256, U256, U256)| {
        if is_zero(&z1) || is_zero(&y1) {
            return infinity;
        }
        let a = m(&x1, &x1);
        let b = m(&y1, &y1);
        let c = m(&b, &b);
        let xb = ad(&x1, &b);
        let d = m(&small(2), &sb(&sb(&m(&xb, &xb), &a), &c));
        let e = m(&small(3), &a);
        let f = m(&e, &e);
        let x3 = sb(&f, &m(&small(2), &d));
        let y3 = sb(&m(&e, &sb(&d, &x3)), &m(&small(8), &c));
        (x3, y3, m(&small(2), &m(&y1, &z1)))
    };
    let mut acc = infinity;
    let bits = 256 - k.iter().rev().map(|w| w.leading_zeros()).scan(true, |go, z| {
        let r = if *go { Some(z) } else { Some(0) };
        if z < 64 { *go = false; }
        r
    }).sum::<u32>();
    for i in (0..bits).rev() {
        acc = double(acc);
        if (k[(i / 64) as usize] >> (i % 64)) & 1 == 1 {
            acc = if is_zero(&acc.2) {
                (px, py, one)
            } else {
                let (x1, y1, z1) = acc;
                let zz = m(&z1, &z1);
                let u2 = m(&px, &zz);
                let s2 = m(&py, &m(&z1, &zz));
                let h = sb(&u2, &x1);
                let r = sb(&s2, &y1);
                if is_zero(&h) {
                    if is_zero(&r) { double(acc) } else { infinity }
                } else {
                    let hh = m(&h, &h);
                    let hhh = m(&h, &hh);
                    let v = m(&x1, &hh);
                    let x3 = sb(&sb(&m(&r, &r), &hhh), &m(&small(2), &v));
                    let y3 = sb(&m(&r, &sb(&v, &x3)), &m(&y1, &hhh));
                    (x3, y3, m(&z1, &h))
                }
            };
        }
    }
    if is_zero(&acc.2) {
        return (zero, zero);
    }
    let inv = inverse(&acc.2, p);
    let inv2 = m(&inv, &inv);
    (m(&acc.0, &inv2), m(&acc.1, &m(&inv2, &inv)))
}

/// `a * b` divided by `p` and modulo `p`.
pub fn product(a: &U256, b: &U256, p: &U256) -> (U256, U256) {
    divide(&mul(a, b), p)
}

/// `a / b` in the field of the odd prime `p < 2^255`: `a * b^(p-2)` modulo `p`.
pub fn quotient(a: &U256, b: &U256, p: &U256) -> U256 {
    let inv = inverse(&reduce(b, p), p);
    product(a, &inv, p).1
}

/// `value` modulo `2^k - 1` by end-around addition: zero only for zero, `2^k - 1` for a nonzero
/// multiple of it; `k` at most 62.
fn wrap_fold(x: &U256, k: u32) -> u64 {
    if is_zero(x) {
        return 0;
    }
    let m = (1u64 << k) - 1;
    let mut sum = 0u128;
    let mut bit = 0;
    while bit < 256 {
        let (w, s) = ((bit / 64) as usize, bit % 64);
        let mut chunk = x[w] >> s;
        if s + k > 64 && w + 1 < 4 {
            chunk |= x[w + 1] << (64 - s);
        }
        sum += (chunk & m) as u128;
        bit += k;
    }
    let r = (sum % m as u128) as u64;
    if r == 0 { m } else { r }
}

/// The fold, cyclic and negacyclic residues of `x` for width `j` (at most 31).
pub fn residues(x: &U256, j: u32) -> [u64; 3] {
    let fold = wrap_fold(x, 2 * j);
    let m = (1u64 << j) - 1;
    let s = (fold & m) + (fold >> j);
    let cyclic = if s == 0 {
        0
    } else if s.is_multiple_of(m) {
        m
    } else {
        s % m
    };
    [fold, cyclic, fold % ((1u64 << j) + 1)]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hint::words;
    use crate::program::HintOp;
    use num_bigint::BigUint;

    fn big(x: &U256) -> BigUint {
        BigUint::new(x.iter().flat_map(|&d| [d as u32, (d >> 32) as u32]).collect())
    }

    /// The fast operations agree with `HintOp::eval` on the Pallas prime, with pseudo-random
    /// arguments below `2^255` and edge values.
    #[test]
    fn agrees_with_big_numbers() {
        let p: U256 = [0x992d30ed00000001, 0x224698fc094cf91b, 0, 0x4000000000000000];
        let pb = big(&p);
        let mut state = 0x1234_5678_9abc_def0u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut values: Vec<U256> = vec![[0; 4], [1, 0, 0, 0], sub(&p, &[1, 0, 0, 0]), p];
        for _ in 0..200 {
            values.push([next(), next(), next(), next() >> 1]);
        }
        for (ia, a) in values.iter().enumerate() {
            for j in [16u32, 17, 19, 22, 23, 25, 26, 27, 29, 31] {
                let expected = [HintOp::Fold(j), HintOp::Cyclic(j), HintOp::Negacyclic(j)]
                    .map(|op| words(&op.eval(&[big(a)]))[0]);
                assert_eq!(residues(a, j), expected);
            }
            for b in values.iter().take(20) {
                let (q, r) = product(a, b, &p);
                assert_eq!(crate::hint::widen(q), words(&HintOp::ProductQuotient(pb.clone()).eval(&[big(a), big(b)])));
                assert_eq!(crate::hint::widen(r), words(&HintOp::ProductRemainder(pb.clone()).eval(&[big(a), big(b)])));
                // Sums of three products, by the Pallas prime (quotients above 256 bits) and by
                // a small modulus.
                let args = [*a, *b, *b, *a, *a, *a];
                let big_args: Vec<BigUint> = args.iter().map(big).collect();
                for m in [pb.clone(), BigUint::from(13u32)] {
                    let fixed = crate::hint::words(&m);
                    let (q, r) = sum_products(&args, &[fixed[0], fixed[1], fixed[2], fixed[3]]);
                    assert_eq!(q, words(&HintOp::SumProductsQuotient(m.clone()).eval(&big_args)));
                    assert_eq!(
                        crate::hint::widen(r),
                        words(&HintOp::SumProductsRemainder(m).eval(&big_args))
                    );
                }
                // [b] a on Pallas, for a point a is not: the formulas are the same either way.
                let base: U256 = [0x992d30ed00000001, 0x224698fc094cf91b, 0, 0x4000000000000000];
                if ia < 10 {
                    let (x, y) = multiply_point(a, &[2, 0, 0, 0], b, &base);
                    let (bx, by) =
                        crate::hint::multiply_point(&big(a), &BigUint::from(2u32), &big(b));
                    assert_eq!(
                        (crate::hint::widen(x), crate::hint::widen(y)),
                        (words(&bx), words(&by))
                    );
                }
                assert_eq!(
                    crate::hint::widen(quotient(a, b, &p)),
                    words(&HintOp::Quotient(pb.clone()).eval(&[big(a), big(b)]))
                );
            }
        }
    }
}
