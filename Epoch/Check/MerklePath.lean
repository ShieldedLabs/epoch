import Epoch.Check.Statement
import Epoch.Examples.MerklePath
import Epoch.Proofs.Examples.MerklePath

/-!
# Check the Merkle path system against Rust

`lake exe check-merkle-path <depth> <system.json> <vector.json>` checks two things that tie the Lean
proofs to the Rust circuit, and exits non-zero on any difference:

- The chip system that `export_merkle_path` writes equals the one the Lean statement program
  `Examples.MerklePath.statement` lowers to, and `Examples.MerklePath.system`, field by field
  (`Check.checkSystem`).
- For the test vector it writes, the Lean specification's `merkleRoot` gives the root the
  `blake3` crate computes, the reduction's `encodePublic` gives the public words Rust's witness
  generation produces, and the witness Rust generates satisfies the system on them, as
  `System.check` decides: the system is satisfiable, so its soundness is not vacuous.

This program, Lean's compiler and its JSON parser are trusted: they run outside the kernel.
Rust's witness generation is not part of soundness, which holds for every witness.
-/

open Lean Arithmetization R1CS Examples

namespace Check

/-- A digest from 8 JSON numbers. -/
def digest (js : Array Json) : Out Transaction.Digest := do
  if js.size != 8 then throw "a digest has 8 words"
  let ws ← js.toList.mapM fun j => nat.liftExcept j.getNat?
  pure (Vector.ofFn fun i => BitVec.ofNat 32 (ws.getD i.val 0))

/-- The test vector: the specification against the `blake3` crate, the public input encoding
against Rust's public words, and Rust's witness against the system. -/
def checkVector (n : Nat) [NeZero n] (json : Json) : Out Unit := do
  object "test vector" json ["leaf", "bits", "siblings", "root", "publicWords", "witness"]
  let leaf ← digest (← arr json "leaf")
  let bits ← (← arr json "bits").toList.mapM fun j => nat.liftExcept j.getBool?
  let sibs ← (← arr json "siblings").toList.mapM fun j => do
    digest (← nat.liftExcept j.getArr?)
  let root ← digest (← arr json "root")
  let pos := (bits.zipIdx.map fun (b, i) => if b then 2 ^ i else 0).sum
  if Transaction.merkleRoot leaf pos sibs != root then fail "merkleRoot differs from blake3"
  let words ← (← arr json "publicWords").toList.mapM fun j => nat.liftExcept j.getNat?
  let encoded := (List.finRange 8).map fun j => (MerklePath.encodePublic n root j).toNat
  if words != encoded then fail "encodePublic differs from Rust's public words"
  let witness ← (← arr json "witness").mapM fun j => nat.liftExcept j.getNat?
  checkWitness (MerklePath.system n) words witness

end Check

/-- Check the depth-`n` system and test vector. Rust's system must equal both the system the
Lean statement program lowers to and the one the proofs are about. -/
def Check.run (n : Nat) [NeZero n] (system vector : Json) : IO UInt32 :=
  Check.report do
    match (MerklePath.statement n).lower with
    | some C => Check.checkSystem C system
    | none => throw "the Lean statement does not lower to a chip system"
    Check.checkSystem (MerklePath.system n) system
    Check.checkVector n vector

def main (args : List String) : IO UInt32 := do
  let usage := "usage: check-merkle-path <depth> <system.json> <vector.json>"
  let [depthArg, systemPath, vectorPath] := args | do IO.eprintln usage; return 2
  let some depth := depthArg.toNat? | do IO.eprintln usage; return 2
  let system ← IO.ofExcept (Json.parse (← IO.FS.readFile systemPath))
  let vector ← IO.ofExcept (Json.parse (← IO.FS.readFile vectorPath))
  match depth with
  | 0 | 1 => IO.eprintln "the depth is at least 2: at depth 1 Rust numbers the ports differently"
             return 2
  | d + 2 => Check.run (d + 2) system vector
