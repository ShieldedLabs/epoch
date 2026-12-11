//! Chips: witness generation and the chip's gates, checked against each other and
//! against native integer arithmetic.

use epoch_arithmetization::chip_system::{self, invocation_words};
use epoch_arithmetization::ir::{Chip, ChipBuilder};
use epoch_arithmetization::witness::ChipWitness;

const ROUND_CONSTANT: u32 = 0x6a09_e667;

/// The IR operations on 32-bit words: `u = rotr((x + y) ^ ROUND_CONSTANT, 7) + z`,
/// `v = u` if `bit` is 1, else 0, and `w` is bits 5 to 12 of `u`.
fn mixing_chip() -> Chip {
    let mut builder = ChipBuilder::new();
    let x = builder.input("x", 32);
    let y = builder.input("y", 32);
    let z = builder.input("z", 32);
    let bit = builder.input("bit", 1);
    let sum = builder.wrapping_add(x, y);
    let constant = builder.constant(32, u64::from(ROUND_CONSTANT));
    let mixed = builder.xor(sum, constant);
    let rotated = builder.rotate_right(mixed, 7);
    let result = builder.wrapping_add(rotated, z);
    builder.output("u", result);
    let mask = builder.broadcast(bit, 32);
    let selected = builder.and(mask, result);
    builder.output("v", selected);
    let field = builder.slice(result, 5, 8);
    builder.output("w", field);
    builder.finish()
}

/// `x + y - z` modulo `2^128`, on two 64-bit limbs: an addition, then the addition of
/// `!z` with a carry in.
fn limbs_chip() -> Chip {
    let mut builder = ChipBuilder::new();
    let mut limbs =
        |name: &str| ["low", "high"].map(|limb| builder.input(&format!("{name}_{limb}"), 64));
    let (x, y, z) = (limbs("x"), limbs("y"), limbs("z"));
    let sum = builder.wrapping_add_limbs(&x, &y, false);
    let ones = builder.constant(64, u64::MAX);
    let not_z = z.map(|limb| builder.xor(limb, ones));
    let difference = builder.wrapping_add_limbs(&sum, &not_z, true);
    builder.output("low", difference[0]);
    builder.output("high", difference[1]);
    builder.finish()
}

/// No carry; a carry from the low limb into the high one; a carry out of the top, which
/// wraps; a borrow through every bit; and mixed carries.
const LIMB_INPUTS: [[u128; 3]; 5] = [
    [0, 0, 0],
    [0xffff_ffff_ffff_ffff, 1, 0],
    [u128::MAX, 1, 0],
    [0, 0, 1],
    [
        0xfedc_ba98_7654_3210_0123_4567_89ab_cdef,
        0x0f0f_0f0f_f0f0_f0f0_ffff_ffff_0000_0001,
        0x8000_0000_0000_0000_7fff_ffff_ffff_ffff,
    ],
];

fn limbs(value: u128) -> [u64; 2] {
    [value & u128::from(u64::MAX), value >> 64]
        .map(|limb| u64::try_from(limb).expect("a limb fits in u64"))
}

/// Checks that `lowered`, the lowered form of `chip`, rejects `witness` with any one
/// committed bit flipped.
fn assert_every_flip_is_rejected(chip: &Chip, lowered: &chip_system::Chip, witness: &ChipWitness) {
    let gates = chip.gates();
    let mut values = witness.values().to_vec();
    for (vector, &width) in gates.committed_widths().iter().enumerate() {
        for bit in 0..width {
            values[vector] ^= 1 << bit;
            assert!(
                lowered.check(&invocation_words(gates, &values)).is_err(),
                "flipping bit {bit} of committed vector {vector} was accepted"
            );
            values[vector] ^= 1 << bit;
        }
    }
}

/// Whether `lowered`, the lowered form of `chip`, holds on `witness`.
fn holds(chip: &Chip, lowered: &chip_system::Chip, witness: &ChipWitness) -> bool {
    lowered
        .check(&invocation_words(chip.gates(), witness.values()))
        .is_ok()
}

fn native_mixing(x: u32, y: u32, z: u32) -> u32 {
    (x.wrapping_add(y) ^ ROUND_CONSTANT)
        .rotate_right(7)
        .wrapping_add(z)
}

/// Inputs that exercise carries through every position, and none at all, with both values
/// of the bit.
const INPUTS: [[u32; 4]; 4] = [
    [0, 0, 0, 0],
    [u32::MAX, 1, u32::MAX, 1],
    [0x8000_0000, 0x8000_0000, 0x7fff_ffff, 0],
    [0x1234_5678, 0x9abc_def0, 0x0f0f_0f0f, 1],
];

#[test]
fn honest_witness_satisfies_computes_the_function_and_rejects_every_flip() {
    let chip = mixing_chip();
    let lowered = chip_system::Chip::new("test", chip.gates());
    let [u, v, w] = [0, 1, 2].map(|i| chip.outputs()[i].committed);
    for [x, y, z, bit] in INPUTS {
        let witness = ChipWitness::generate(&chip, &[x, y, z, bit].map(u64::from));
        let expected = native_mixing(x, y, z);
        assert_eq!(witness.value(u), u64::from(expected));
        assert_eq!(
            witness.value(v),
            u64::from(if bit == 1 { expected } else { 0 })
        );
        assert_eq!(witness.value(w), u64::from((expected >> 5) & 0xff));
        assert!(holds(&chip, &lowered, &witness));
        assert_every_flip_is_rejected(&chip, &lowered, &witness);
    }
}

#[test]
fn limb_addition_carries_between_limbs_and_rejects_tampering() {
    let chip = limbs_chip();
    let lowered = chip_system::Chip::new("test", chip.gates());
    let [low, high] = [0, 1].map(|i| chip.outputs()[i].committed);
    for [x, y, z] in LIMB_INPUTS {
        let inputs = [limbs(x), limbs(y), limbs(z)].concat();
        let witness = ChipWitness::generate(&chip, &inputs);
        let expected = x.wrapping_add(y).wrapping_sub(z);
        assert_eq!([witness.value(low), witness.value(high)], limbs(expected));
        assert!(holds(&chip, &lowered, &witness));
        assert_every_flip_is_rejected(&chip, &lowered, &witness);
    }
    // Two additions of 128 bits, at one row and one committed bit per bit, plus one for
    // the carry between the limbs of each.
    assert_eq!(chip.cost().and_rows, 258);
}

/// For every `x` and `y` of 4 bits, the rows of an addition hold for exactly one value of
/// the committed vector, and that is the value witness generation commits: `x + y`,
/// `(x + y) ^ mask` for an addition that commits the sum XORed with a mask, or `x + y + 1`
/// for an addition with a carry in.
#[test]
fn addition_rows_hold_exactly_for_the_sum() {
    for (mask, carry_in) in [(None, false), (Some(0b1010_u32), false), (None, true)] {
        let mut builder = ChipBuilder::new();
        let x = builder.input("x", 4);
        let y = builder.input("y", 4);
        match mask {
            None => {
                builder.wrapping_add_limbs(&[x], &[y], carry_in);
            }
            Some(mask) => {
                let mask = builder.constant(4, u64::from(mask));
                builder.wrapping_add_xor(x, y, mask);
            }
        }
        let chip = builder.finish();
        let gates = chip.gates();
        let lowered = chip_system::Chip::new("test", gates);
        // The committed vectors are x, y, then the addition's.
        for x in 0..16_u64 {
            for y in 0..16_u64 {
                let committed = ((x + y + u64::from(carry_in)) % 16) ^ u64::from(mask.unwrap_or(0));
                let witness = ChipWitness::generate(&chip, &[x, y]);
                assert_eq!(witness.values()[2], committed);
                for s in 0..16 {
                    assert_eq!(
                        lowered.check(&invocation_words(gates, &[x, y, s])).is_ok(),
                        s == committed,
                        "mask {mask:?}, carry in {carry_in}, x {x}, y {y}, s {s}"
                    );
                }
            }
        }
    }
}

/// For every `x` and `y` of three 2-bit limbs, with and without a carry in, the rows of a
/// limb addition hold for exactly one value of its committed bits: the limbs of
/// `x + y + carry_in` and the carry out of each limb but the last, as witness generation
/// commits them.
#[test]
fn limb_rows_hold_exactly_for_the_sum_and_its_carries() {
    for carry_in in [false, true] {
        let mut builder = ChipBuilder::new();
        let x: [_; 3] = builder.inputs("x", 2);
        let y: [_; 3] = builder.inputs("y", 2);
        let sum = builder.wrapping_add_limbs(&x, &y, carry_in);
        builder.outputs("sum", &sum);
        let chip = builder.finish();
        let lowered = chip_system::Chip::new("test", chip.gates());
        // 12 input bits, then three sum limbs and two carries: 8 bits.
        assert_eq!(chip.cost().committed_bits, 20);
        let limbs = |value: u32| [0, 2, 4].map(|low| u64::from((value >> low) & 3));
        for x in 0..64 {
            for y in 0..64 {
                let inputs = [limbs(x), limbs(y)].concat();
                let witness = ChipWitness::generate(&chip, &inputs);
                let expected = limbs((x + y + u32::from(carry_in)) % 64);
                let values = [0, 1, 2].map(|i| witness.value(chip.outputs()[i].committed));
                assert_eq!(values, expected);
                // Every value of the 8 committed bits after the 12 input bits.
                let honest = witness.values();
                let widths = chip.gates().committed_widths();
                for committed in 0..256_u64 {
                    let mut values = honest[..6].to_vec();
                    let mut rest = committed;
                    for &width in &widths[6..] {
                        values.push(rest & ((1 << width) - 1));
                        rest >>= width;
                    }
                    assert_eq!(
                        lowered
                            .check(&invocation_words(chip.gates(), &values))
                            .is_ok(),
                        values == honest,
                        "carry in {carry_in}, x {x}, y {y}, committed {committed:08b}"
                    );
                }
            }
        }
    }
}
