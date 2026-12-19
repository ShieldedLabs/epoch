//! Witness generation for circuits written in this repository's Lean builder.
//!
//! The Lean exporters (`Epoch/Check/WitnessProgram.lean` encodes) write a circuit as a witness
//! program: each chip's IR, where its invocations are placed, the program's calls with their
//! inputs' terms, and the hint that computes each private input that one does. `generate`
//! computes the witness from the program, the private inputs no hint computes and the public
//! values. Soundness never rests on this code: the circuit's constraints check whatever it
//! produces.

pub mod chip;
pub mod field;
pub mod generate;
pub mod hint;
pub mod hints;
pub mod program;
pub mod report;
