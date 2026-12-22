import Epoch.Check.Cases
import Epoch.Check.Witness
import Epoch.Proofs.R1CS

/-!
# Check: the Merkle path's witness generator

`lake exe check-merkle-path <depth>` compiles the Merkle path circuit, generates a witness for a
test path with the generator completeness is proved of (`Entry.fillAll`), on the private inputs
the theorem names (`Examples.MerklePath.privateInputs`), and checks, as `System.check` decides,
that it satisfies the compiled system on the public input of the path's root, and does not on
that input with a bit of the root's first or last word flipped. It also checks that the
exporter's generator, a second implementation, computes the same witness.

This is compiled code testing the compiler, the layout of a witness in words, and the
exporter's generator.
-/

namespace Check.MerklePath

open Arithmetization R1CS

/-- Generates the witness, once. Returns whether it satisfies the compiled system on the root's
public input with `flip` XORed into public word `word`; or says why there is no witness. -/
def satisfied (n : Nat) : Except String (Nat → Word → Bool) := do
  let (root, _, privates) := Check.merkleCase n
  let circuit := Examples.MerklePath.circuit n
  let some C := circuit.compile | throw "the circuit does not compile"
  let base : PublicInput C.publicWords := fun j =>
    if h : j.val < 4 then Examples.MerklePath.encodePublic root ⟨j.val, h⟩ else 0
  let ws ← Check.Witness.agreedWords circuit C base
    (Examples.MerklePath.privateInputs (Check.merkleWitness n)) privates
  let W : Witness C.wordLog := fun i => BitVec.ofNat 64 (ws.getD i.val 0).toNat
  return fun word flip =>
    C.toSystem.check (fun j => if j.val = word then base j ^^^ flip else base j) W

/-- Runs the check at the depth given. -/
def main (args : List String) : IO UInt32 := do
  let some n := args.head?.bind String.toNat? | do
    IO.eprintln "usage: check-merkle-path <depth>"
    return 2
  let cases := [("the root", 0, 0#64, true), ("a flipped root bit", 0, 1#64, false),
    ("a flipped bit of the last word", 3, 1#64 <<< 40, false)]
  match satisfied n with
  | .error e =>
    IO.eprintln s!"depth {n}: {e}"
    return 1
  | .ok check =>
    let mut ok := true
    for (label, word, flip, expected) in cases do
      let got := check word flip
      IO.println s!"depth {n}, {label}: satisfied={got}, expected {expected}"
      if got != expected then ok := false
    return if ok then 0 else 1

end Check.MerklePath
