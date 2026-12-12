//! Copy constraints beyond whole-vector copies: offset bit fields, XORs of several sources,
//! assertions, and slices of outputs made public.

use epoch_arithmetization::chip_system::Violation;
use epoch_arithmetization::ir::{Chip, ChipBuilder};
use epoch_arithmetization::statement::{CallInputs, Statement, StatementBuilder, Value};
use epoch_arithmetization::statement::{PublicId, PublicValues, PublicValuesError};
use epoch_arithmetization::witness::{StatementInputs, StatementWitness};

/// `output = rotr(x + y, 7)`, on 32-bit words.
fn word_chip() -> Chip {
    let mut builder = ChipBuilder::new();
    let x = builder.input("x", 32);
    let y = builder.input("y", 32);
    let sum = builder.wrapping_add(x, y);
    let rotated = builder.rotate_right(sum, 7);
    builder.output("output", rotated);
    builder.finish()
}

fn word(x: u32, y: u32) -> u32 {
    x.wrapping_add(y).rotate_right(7)
}

struct Handles {
    public_word: Value,
    public_half: Value,
    public_byte: Value,
    private_word: Value,
    middle: PublicId,
}

/// A statement that uses every shape of copy constraint the builder makes.
fn statement() -> (Statement, Handles) {
    let mut builder = StatementBuilder::new();
    let words = builder.add_region("words", word_chip());
    let [public_word] = builder.public_input(32);
    let [public_half] = builder.public_input(16);
    let [public_byte] = builder.public_input(8);
    let [private_word] = builder.private_input(32);

    let first = builder
        .call(
            words,
            CallInputs::new()
                .input("x", public_word)
                .input("y", private_word),
        )
        .output("output");
    let second = builder
        .call(
            words,
            CallInputs::new().input("x", first).input("y", private_word),
        )
        .output("output");

    // A tweak-like word: a constant byte, then two offset fields of earlier outputs.
    let tag = builder.constant(8, 0x01);
    let high_byte = builder.slice(first, 24, 8);
    let low_bits = builder.slice(second, 0, 5);
    let tweak = builder.concat(32, &[(tag, 0), (high_byte, 16), (low_bits, 24)]);
    // Three sources XORed: an output, a public half-word at an offset, and a byte of a
    // private input placed inside a word.
    let shifted_half = builder.concat(32, &[(public_half, 8)]);
    let private_low = builder.slice(private_word, 0, 8);
    let placed_byte = builder.concat(32, &[(private_low, 4)]);
    let mixed = builder.xor(second, shifted_half);
    let mixed = builder.xor(mixed, placed_byte);
    let third = builder
        .call(words, CallInputs::new().input("x", tweak).input("y", mixed))
        .output("output");

    // An output rotated by 11, as two slices of one source; an assertion; and a public slice
    // of an output.
    let high = builder.slice(third, 11, 21);
    let low = builder.slice(third, 0, 11);
    let rotated = builder.concat(32, &[(high, 0), (low, 21)]);
    let fourth = builder
        .call(
            words,
            CallInputs::new()
                .input("x", rotated)
                .input("y", private_word),
        )
        .output("output");
    let low_byte = builder.slice(fourth, 0, 8);
    builder.assert_equal(low_byte, public_byte);
    let middle = builder.slice(fourth, 4, 16);
    let [middle] = builder.public_output(&[middle])[..] else {
        unreachable!("one value made public")
    };

    let inputs = Handles {
        public_word,
        public_half,
        public_byte,
        private_word,
        middle,
    };
    (builder.finish(), inputs)
}

/// The fourth output, computed natively.
fn native(public_word: u32, public_half: u32, private_word: u32) -> u32 {
    let first = word(public_word, private_word);
    let second = word(first, private_word);
    let tweak = 0x01 | ((first >> 24) << 16) | ((second & 0x1f) << 24);
    let mixed = second ^ (public_half << 8) ^ ((private_word & 0xff) << 4);
    let third = word(tweak, mixed);
    word(third.rotate_right(11), private_word)
}

#[test]
fn copy_constraints_hold_for_an_honest_witness_and_catch_a_wrong_public_value() {
    let (statement, inputs) = statement();
    let system = statement.chip_system();
    let (public_word, public_half, private_word) = (0x1234_5678, 0xbeef, 0x0bad_f00d);
    let fourth = native(public_word, public_half, private_word);

    let run = |public_byte: u32| {
        let mut values = StatementInputs::new(&statement);
        values.set(inputs.public_word, u64::from(public_word));
        values.set(inputs.public_half, u64::from(public_half));
        values.set(inputs.public_byte, u64::from(public_byte));
        values.set(inputs.private_word, u64::from(private_word));
        let (witness, public) =
            StatementWitness::generate(&statement, &values).expect("the inputs are complete");
        (
            system.check(public.words(), witness.words()),
            public,
            witness,
        )
    };

    let (result, public, witness) = run(fourth & 0xff);
    result.expect("the honest witness satisfies the relation");
    // A public word has one encoding: a bit above its value's width is rejected.
    let mut noncanonical = public.words().to_vec();
    noncanonical[0] |= 1 << 63;
    assert!(matches!(
        system.check(&noncanonical, witness.words()),
        Err(Violation::IoCheck(_))
    ));
    assert_eq!(
        public.value(inputs.middle),
        u64::from((fourth >> 4) & 0xffff)
    );

    let (result, ..) = run((fourth & 0xff) ^ 1);
    assert!(matches!(result, Err(Violation::IoCheck(_))));

    // A verifier's public values, from the words alone.
    let words = [
        public_word,
        public_half,
        fourth & 0xff,
        (fourth >> 4) & 0xffff,
    ]
    .map(u64::from);
    assert_eq!(
        PublicValues::from_words(&statement, words.to_vec()),
        Ok(public)
    );
    assert_eq!(
        PublicValues::from_words(&statement, words[..3].to_vec()),
        Err(PublicValuesError::WrongCount)
    );
    let mut too_wide = words;
    too_wide[3] = 1 << 16;
    assert_eq!(
        PublicValues::from_words(&statement, too_wide.to_vec()),
        Err(PublicValuesError::DoesNotFit(inputs.middle))
    );
}

/// A private input is read in pieces by a call that comes before the call it lives in.
#[test]
fn a_private_input_is_read_before_the_call_it_lives_in() {
    let mut builder = StatementBuilder::new();
    let words = builder.add_region("words", word_chip());
    let [early] = builder.private_input(32);
    let [late] = builder.private_input(32);
    let low = builder.slice(late, 0, 16);
    let high = builder.slice(late, 16, 16);
    let swapped = builder.concat(32, &[(high, 0), (low, 16)]);
    let first = builder
        .call(
            words,
            CallInputs::new().input("x", early).input("y", swapped),
        )
        .output("output");
    let second = builder
        .call(words, CallInputs::new().input("x", late).input("y", first))
        .output("output");
    let [output] = builder.public_output(&[second])[..] else {
        unreachable!("one value made public")
    };
    let statement = builder.finish();

    let (early_word, late_word) = (0x1234_5678_u32, 0x0bad_f00d_u32);
    let mut values = StatementInputs::new(&statement);
    values.set(early, u64::from(early_word));
    values.set(late, u64::from(late_word));
    let (witness, public) =
        StatementWitness::generate(&statement, &values).expect("the inputs are complete");
    statement
        .chip_system()
        .check(public.words(), witness.words())
        .expect("the honest witness satisfies the relation");
    let expected = word(late_word, word(early_word, late_word.rotate_right(16)));
    assert_eq!(public.value(output), u64::from(expected));
}

#[test]
#[should_panic(expected = "two parts overlap")]
fn concat_rejects_overlapping_fields() {
    let mut builder = StatementBuilder::new();
    let a = builder.constant(8, 1);
    let b = builder.constant(8, 2);
    builder.concat(32, &[(a, 0), (b, 4)]);
}
