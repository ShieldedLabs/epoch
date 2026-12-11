//! The value checks: the anchor and flag rules of each Action, and the balance across all of
//! them.

use epoch_arithmetization::ir::{Subcircuit, SubcircuitBuilder, Vector};
use epoch_arithmetization::statement::{CallInputs, ChipletHandle, StatementBuilder, Value};

/// The value checks in a statement: a handle to its value checks chiplet, with one slot per
/// Action.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ValueChecks {
    chiplet: ChipletHandle,
}

/// The running balance, `Σ v_old − Σ v_new` over the Actions so far, as a 128-bit two's
/// complement integer in two 64-bit limbs, least significant first.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Balance([Value; 2]);

/// The values of one Action that the value checks read.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActionValues {
    pub(crate) value_old: Value,
    pub(crate) value_new: Value,
    /// The root above the spent note's commitment.
    pub(crate) root: [Value; 8],
    pub(crate) anchor: [Value; 8],
    pub(crate) enable_spends: Value,
    pub(crate) enable_outputs: Value,
}

impl ValueChecks {
    /// Adds the value checks chiplet to `builder`.
    pub(crate) fn new(builder: &mut StatementBuilder) -> Self {
        Self {
            chiplet: builder.add_chiplet("value checks", value_checks_subcircuit()),
        }
    }

    /// Checks one Action's values, and adds them to `balance`: a call to the chiplet.
    /// Returns the balance after this Action.
    pub(crate) fn check_action(
        self,
        builder: &mut StatementBuilder,
        values: &ActionValues,
        balance: Balance,
    ) -> Balance {
        let root_xor_anchor: [Value; 8] =
            core::array::from_fn(|i| builder.xor(values.root[i], values.anchor[i]));
        let [balance_low, balance_high] = balance.0;
        let inputs = CallInputs::new()
            .input("value_old", values.value_old)
            .input("value_new", values.value_new)
            .inputs("root_xor_anchor", &root_xor_anchor)
            .input("enable_spends", values.enable_spends)
            .input("enable_outputs", values.enable_outputs)
            .input("balance_low", balance_low)
            .input("balance_high", balance_high);
        let next = builder.call(self.chiplet, inputs);
        Balance([
            next.output("next_balance_low"),
            next.output("next_balance_high"),
        ])
    }
}

impl Balance {
    /// The balance before the first Action: zero.
    pub(crate) fn zero(builder: &mut StatementBuilder) -> Self {
        let zero = builder.constant(64, 0);
        Self([zero, zero])
    }

    /// Constrains the balance to equal `value_balance`, a 64-bit two's complement integer.
    ///
    /// Widening a two's complement integer copies its sign bit into each new bit, so the
    /// low limb must be `value_balance` and the high limb 64 copies of its bit 63. The high
    /// limb catches a sum outside the 64-bit range: `2^64 − 500` has the low limb of `−500`,
    /// but a high limb of zeros, not ones.
    pub(crate) fn assert_equals(self, builder: &mut StatementBuilder, value_balance: Value) {
        let [low, high] = self.0;
        builder.assert_equal(low, value_balance);
        let sign = builder.slice(value_balance, 63, 1);
        let sign_extension = builder.broadcast(sign, 64);
        builder.assert_equal(high, sign_extension);
    }
}

/// The value checks of one Action, as a subcircuit.
///
/// The inputs are `value_old` and `value_new` (64 bits each), `root_xor_anchor`
/// (8 words: the spent note's root XOR the anchor), `enable_spends` and `enable_outputs`
/// (1 bit each), and the balance as `balance_low` and `balance_high` (64 bits each). The
/// outputs are the next balance, `next_balance_low` and `next_balance_high`.
///
/// With `nz(v)` the OR of the bits of `v`, the rows say:
///
/// - `nz(value_old) · root_xor_anchor = 0`: a spent note of non-zero value is in the tree.
/// - `nz(value_old) · ¬enable_spends = 0` and `nz(value_new) · ¬enable_outputs = 0`.
/// - The next balance is `balance + value_old − value_new` modulo 2^128, two's complement.
///
/// The balance has 128 bits, so no prefix of a sum of at most 16 Actions wraps: the true sum
/// is in (−2^68, 2^68).
///
/// Per slot this costs 642 R1CS rows: 126 for the two zero tests, 256 for the anchor rule,
/// 2 for the flags and 258 for the balance. The next balance is committed by its additions,
/// so outputting it costs nothing.
fn value_checks_subcircuit() -> Subcircuit {
    let mut builder = SubcircuitBuilder::new();
    let value_old = builder.input("value_old", 64);
    let value_new = builder.input("value_new", 64);
    let root_xor_anchor: [Vector; 8] = builder.inputs("root_xor_anchor", 32);
    let enable_spends = builder.input("enable_spends", 1);
    let enable_outputs = builder.input("enable_outputs", 1);
    let balance_low = builder.input("balance_low", 64);
    let balance_high = builder.input("balance_high", 64);

    let spend_is_non_zero = is_non_zero(&mut builder, value_old);
    let output_is_non_zero = is_non_zero(&mut builder, value_new);

    // nz(v_old) · (root ⊕ anchor) = 0
    let spend_is_non_zero_word = builder.broadcast(spend_is_non_zero, 32);
    for word in root_xor_anchor {
        builder.assert_and_zero(spend_is_non_zero_word, word);
    }
    // nz(v_old) · ¬enS = 0 and nz(v_new) · ¬enO = 0
    let one = builder.constant(1, 1);
    builder.assert_equal_where(spend_is_non_zero, enable_spends, one);
    builder.assert_equal_where(output_is_non_zero, enable_outputs, one);

    // balance' = balance + v_old − v_new = balance + v_old + ¬zext(v_new) + 1 mod 2^128
    let zero = builder.constant(64, 0);
    let ones = builder.constant(64, u64::MAX);
    let added = builder.wrapping_add_limbs(&[balance_low, balance_high], &[value_old, zero], false);
    let complement = builder.xor(value_new, ones);
    let next = builder.wrapping_add_limbs(&added, &[complement, ones], true);
    builder.output("next_balance_low", next[0]);
    builder.output("next_balance_high", next[1]);
    builder.finish()
}

/// The OR of the bits of `value`, as one bit: halves are ORed until one bit is left.
fn is_non_zero(builder: &mut SubcircuitBuilder, value: Vector) -> Vector {
    let mut folded = value;
    while folded.width() > 1 {
        let half = folded.width() / 2;
        let low = builder.slice(folded, 0, half);
        let high = builder.slice(folded, half, half);
        let both = builder.and(low, high);
        let either = builder.xor(low, high);
        folded = builder.xor(either, both);
    }
    folded
}

#[cfg(test)]
mod tests {
    use epoch_arithmetization::chip_system::{Chip, slot_words};
    use epoch_arithmetization::witness::SlotWitness;

    use super::*;

    /// One slot's inputs: values, root XOR anchor (the last word set, the rest zero), flags
    /// and the balance as a signed integer.
    struct Case {
        value_old: u64,
        value_new: u64,
        root_xor_anchor: u32,
        enable_spends: bool,
        enable_outputs: bool,
        balance: i128,
    }

    fn inputs(case: &Case) -> Vec<u64> {
        let balance = u128::from_le_bytes(case.balance.to_le_bytes());
        let mut inputs = vec![case.value_old, case.value_new];
        inputs.extend([0; 7]);
        inputs.push(u64::from(case.root_xor_anchor));
        inputs.extend([
            u64::from(case.enable_spends),
            u64::from(case.enable_outputs),
            u64::try_from(balance & u128::from(u64::MAX)).expect("the low limb"),
            u64::try_from(balance >> 64).expect("the high limb"),
        ]);
        inputs
    }

    /// Each rule has a case that breaks only it, with the difference in the top bit of the
    /// last root word and a value set only in its top bit, so a fold or loop that misses part
    /// of its input is caught. The balance steps across zero to a negative value, which only
    /// two's complement over both limbs gets right.
    #[test]
    fn each_rule_rejects_what_it_should_and_the_balance_is_signed() {
        let subcircuit = value_checks_subcircuit();
        assert_eq!(
            subcircuit.cost().and_rows,
            642,
            "the cost the documentation states"
        );
        let chip = Chip::new("value checks", subcircuit.gates());
        let case = |value_old, value_new, root_xor_anchor, enable_spends, enable_outputs| Case {
            value_old,
            value_new,
            root_xor_anchor,
            enable_spends,
            enable_outputs,
            balance: 3,
        };
        let cases = [
            ("a spend in the tree", case(5, 9, 0, true, true), true),
            (
                "a dummy spend off the tree",
                case(0, 9, 0xdead, false, true),
                true,
            ),
            (
                "a spend off the tree",
                case(5, 9, 0x8000_0000, true, true),
                false,
            ),
            (
                "a spend while spends are disabled",
                case(1 << 63, 0, 0, false, true),
                false,
            ),
            (
                "an output while outputs are disabled",
                case(0, 9, 0, true, false),
                false,
            ),
        ];
        let [balance_low, balance_high] = [0, 1].map(|i| subcircuit.outputs()[i].committed);
        for (name, case, satisfied) in cases {
            let witness = SlotWitness::generate(&subcircuit, &inputs(&case));
            assert_eq!(
                chip.check(&slot_words(subcircuit.gates(), witness.values()))
                    .is_ok(),
                satisfied,
                "{name}"
            );
            let next = case.balance + i128::from(case.value_old) - i128::from(case.value_new);
            let next = u128::from_le_bytes(next.to_le_bytes());
            let low = u128::from(witness.value(balance_low));
            let high = u128::from(witness.value(balance_high));
            assert_eq!(low | (high << 64), next, "{name}");
        }
    }
}
