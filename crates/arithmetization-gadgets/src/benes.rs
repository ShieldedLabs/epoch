//! A Beneš network: a permutation of `2^k` items by two-item switches, routed natively and
//! applied in a chip.
//!
//! [`route`] finds the switch bits that send each item to a chosen output, and [`apply`]
//! applies the network to any items, natively or in a chip with [`switch_bit`] and
//! [`conditional_swap`]. A network on `n` items has `n · log2(n) − n / 2` switches.

use epoch_arithmetization::ir::{ChipBuilder, Vector};

/// The number of switches of a network on `items` items, a power of two of at least 2.
pub fn switch_count(items: usize) -> usize {
    items * usize::try_from(items.trailing_zeros()).expect("small") - items / 2
}

/// Applies a Beneš network to `items`, whose number is a power of two of at least 2.
/// `switch(s, x, y)` gives switch `s`'s outputs. Switches are numbered in the order this
/// visits them: the input column, the upper half, the lower half, then the output column.
pub fn apply<T>(items: Vec<T>, mut switch: impl FnMut(usize, T, T) -> (T, T)) -> Vec<T> {
    apply_from(items, &mut 0, &mut switch)
}

/// [`apply`], numbering switches from `next`.
fn apply_from<T>(
    items: Vec<T>,
    next: &mut usize,
    switch: &mut dyn FnMut(usize, T, T) -> (T, T),
) -> Vec<T> {
    let half = items.len() / 2;
    let mut items = items.into_iter();
    let pair = |items: &mut dyn Iterator<Item = T>| {
        let x = items.next().expect("an even number of items");
        let y = items.next().expect("an even number of items");
        (x, y)
    };
    if half == 1 {
        let (x, y) = pair(&mut items);
        let s = *next;
        *next += 1;
        let (a, b) = switch(s, x, y);
        return vec![a, b];
    }
    let (mut upper, mut lower) = (Vec::with_capacity(half), Vec::with_capacity(half));
    for _ in 0..half {
        let (x, y) = pair(&mut items);
        let s = *next;
        *next += 1;
        let (u, l) = switch(s, x, y);
        upper.push(u);
        lower.push(l);
    }
    let upper = apply_from(upper, next, switch);
    let lower = apply_from(lower, next, switch);
    let mut out = Vec::with_capacity(2 * half);
    for (u, l) in upper.into_iter().zip(lower) {
        let s = *next;
        *next += 1;
        let (a, b) = switch(s, u, l);
        out.push(a);
        out.push(b);
    }
    out
}

/// The switch bits, in [`apply`] order, that send item `m` to output `destination[m]`. A set
/// bit crosses its switch.
pub fn route(destination: &[usize]) -> Vec<bool> {
    let n = destination.len();
    if n == 2 {
        return vec![destination[0] == 1];
    }
    let mut source = vec![0; n];
    for (input, &output) in destination.iter().enumerate() {
        source[output] = input;
    }
    // Whether each input goes to the lower half. The two inputs of a switch go to different
    // halves, and so must the two outputs of a switch: follow each cycle of that rule.
    let mut lower: Vec<Option<bool>> = vec![None; n];
    for start in (0..n).step_by(2) {
        let mut input = start;
        while lower[input].is_none() {
            lower[input] = Some(false);
            lower[input ^ 1] = Some(true);
            // The partner's output comes from the lower half, so the other output of that
            // switch comes from the upper half, as `input` does.
            input = source[destination[input ^ 1] ^ 1];
        }
    }
    let goes_lower = |input: usize| lower[input].expect("every input is assigned");
    let first: Vec<bool> = (0..n / 2).map(|j| goes_lower(2 * j)).collect();
    let mut halves = [vec![0; n / 2], vec![0; n / 2]];
    for input in 0..n {
        halves[usize::from(goes_lower(input))][input / 2] = destination[input] / 2;
    }
    let last = (0..n / 2).map(|j| goes_lower(source[2 * j]));
    let mut bits = first;
    bits.extend(route(&halves[0]));
    bits.extend(route(&halves[1]));
    bits.extend(last);
    bits
}

/// Switch bit `s` of switch bits packed into 32-bit words, bit 0 first.
pub fn switch_bit(b: &mut ChipBuilder, words: &[Vector], s: usize) -> Vector {
    b.slice(words[s / 32], u32::try_from(s % 32).expect("small"), 1)
}

/// `(x, y)`, or `(y, x)` if `control` is set: `t = control · (x ⊕ y)`, then `(x ⊕ t, y ⊕ t)`.
pub fn conditional_swap(
    b: &mut ChipBuilder,
    control: Vector,
    x: Vector,
    y: Vector,
) -> (Vector, Vector) {
    let wide = b.broadcast(control, x.width());
    let difference = b.xor(x, y);
    let t = b.and(wide, difference);
    (b.xor(x, t), b.xor(y, t))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The routing sends every item to its destination, for permutations with many cycles.
    #[test]
    fn routing_realizes_the_permutation() {
        const ITEMS: usize = 64;
        let mut state = 1_u64;
        for _ in 0..50 {
            let mut destination: Vec<usize> = (0..ITEMS).collect();
            for i in (1..ITEMS).rev() {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1);
                let j = usize::try_from(state >> 33).expect("small") % (i + 1);
                destination.swap(i, j);
            }
            let bits = route(&destination);
            assert_eq!(bits.len(), switch_count(ITEMS));
            let routed = apply(
                (0..ITEMS).collect(),
                |s, x, y| {
                    if bits[s] { (y, x) } else { (x, y) }
                },
            );
            for (item, &output) in destination.iter().enumerate() {
                assert_eq!(routed[output], item);
            }
        }
    }
}
