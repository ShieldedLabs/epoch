//! `epoch-witness DIR`: generates the witness of the program `export-witness` wrote to `DIR`,
//! checks it, and reports where the time goes (`epoch_witness::report`).

fn main() -> Result<(), String> {
    let dir = std::env::args().nth(1).ok_or("usage: epoch-witness DIR")?;
    epoch_witness::report::run(&dir)
}
