//! The public input encoding of the specification, read into the statement's public values.

use epoch_arithmetization::statement::PublicValues;

use crate::circuit::TransactionCircuit;

/// Why bytes are not a public input encoding for a circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicInputError {
    /// The length is not `76 + 64 N` for the circuit's `N` Actions.
    WrongLength,
    /// The flags field is 4 or more: a bit other than `enS` and `enO` is set.
    InvalidFlags,
}

impl core::fmt::Display for PublicInputError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str(match self {
            Self::WrongLength => "the public input has the wrong length",
            Self::InvalidFlags => "the flags field has a bit above enS and enO",
        })
    }
}

impl core::error::Error for PublicInputError {}

/// The public values of `circuit` from the specification's public input encoding:
/// `sighash`, `anchor`, `LE_8(vbal)`, `LE_4(enS + 2 enO)`, then `nf_i` and `cm_new_i` for each
/// Action.
pub fn public_values(
    circuit: &TransactionCircuit,
    bytes: &[u8],
) -> Result<PublicValues, PublicInputError> {
    if bytes.len() != 76 + 64 * circuit.action_count() {
        return Err(PublicInputError::WrongLength);
    }
    let field = |offset: usize, length: usize| {
        let mut value = [0_u8; 8];
        value[..length].copy_from_slice(&bytes[offset..offset + length]);
        u64::from_le_bytes(value)
    };
    let flags = field(72, 4);
    if flags >= 4 {
        return Err(PublicInputError::InvalidFlags);
    }
    // Words in the order the statement declares its public values.
    let mut words: Vec<u64> = (0..64).step_by(4).map(|offset| field(offset, 4)).collect();
    words.extend([field(64, 8), flags & 1, flags >> 1]);
    words.extend((76..bytes.len()).step_by(4).map(|offset| field(offset, 4)));
    Ok(PublicValues::from_words(circuit.statement(), words)
        .expect("the words follow the statement's public values"))
}
