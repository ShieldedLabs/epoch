import Epoch.Check.HashCircuit
import Epoch.Check.Witness
import Epoch.Check.Bytes
import Epoch.Check.WitnessProgram

/-!
# Export a circuit as a witness program

`lake exe export-witness DIR HASHES` writes the hash circuit of `Check.HashCircuit` as a program
that the witness generator of `witness/` (Rust) runs, and the private inputs:

- `DIR/program.bin`: each region's chip (its committed vectors' widths and first columns, its
  expressions and witness sources, its invocations and where they are placed), the widths of the
  private inputs, and every call of the program's log in order, with each input vector's term.
- `DIR/privates.bin`: the value of every private input, as Lean's hints compute it. The generator
  takes from it only the private inputs that no hint computes (here the digits), and checks the
  others against it.

`lake exe export-witness DIR HASHES check` also writes `DIR/witness.bin`, the witness Lean
computes (`Check.Witness`), all `2 ^ wordLog` words, for the generator to check bit for bit. It
takes minutes per hash.

The formats are 32-bit little-endian words, 64-bit for constants, masks and witness words, and
256-bit for private values. Tags follow the constructors' order in
`Epoch/Arithmetization/IR.lean` and `Epoch/Arithmetization/Log.lean`.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization

namespace Check.WitnessExport

open Check.Bytes Check.HashCircuit Check.Witness Check.WitnessProgram

def run (dir : System.FilePath) (hashes : Nat) (check : Bool) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let (S, homes, log, _) := assembleLog (circuit hashes) fun _ => []
  let some C := S.lower | IO.eprintln s!"the circuit does not lower: {S.errors}"; return 1
  progress s!"lowered: {C.regions.size} regions ({← since start} ms)"
  IO.FS.createDirAll dir
  let program := programBytes log homes S C
  IO.FS.writeBinFile (dir / "program.bin") program
  let values := privateValues hashes
  IO.FS.writeBinFile (dir / "privates.bin") (values.foldl (fun b v =>
    (List.range 4).foldl (fun b k => putU64 b (v / 2 ^ (64 * k) % 2 ^ 64)) b)
      (putU32 .empty values.size))
  progress s!"program: {program.size} bytes, {values.size} private inputs ({← since start} ms)"
  if check then
    let a := assignment (circuit hashes) (fun _ => []) (fun id => (values.getD id 0).testBit)
      fun _ _ => false
    let words := witnessWords S C a
    IO.FS.writeBinFile (dir / "witness.bin") (words.foldl (fun b w => putU64 b w.toNat) .empty)
    progress s!"witness: {words.size} words ({← since start} ms)"
  return 0

end Check.WitnessExport

def main (args : List String) : IO UInt32 :=
  match args with
  | [dir, hashes] => Check.WitnessExport.run dir hashes.toNat! false
  | [dir, hashes, "check"] => Check.WitnessExport.run dir hashes.toNat! true
  | _ => do IO.eprintln "usage: export-witness DIR HASHES [check]"; return 2
