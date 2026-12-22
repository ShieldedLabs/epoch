import Epoch.Check.Cases
import Epoch.Check.Witness
import Epoch.Proofs.R1CS

/-!
# Check: a one-time signature's chains

`lake exe check-chains` compiles the chains example, finds a counter with which a message's
digits sum as they must, generates the witness of a signature with the generator completeness
is proved of (`Entry.fillAll`), on the private inputs `Examples.Chains.privateInputs`, checks
that the exporter's generator computes the same, and checks, as `System.check` decides, that
it satisfies the compiled system on the statement's public input, and does not on another key
or message. It then checks that a signature with a wrong value, a step given a wrong
position, a switch set wrongly, and a counter whose digits sum to something else do not.

This is compiled code testing the compiler, the layout of a witness in words, and the
exporter's generator, on hash keys that depend on private inputs, digits, and routing.
-/

namespace Check.Chains

open Arithmetization R1CS Examples.Chains

/-- Whether the witness generated from `privates`, with the public input of `x`, satisfies the
compiled system; or why there is no witness. -/
def satisfied (x : Statement) (privates : List Nat) : Except String Bool := do
  let some C := circuit.compile | throw "the circuit does not compile"
  let pub : PublicInput C.publicWords := fun j =>
    if h : j.val < 8 then encodePublic x ⟨j.val, h⟩ else 0
  let ws ← Check.Witness.agreedWords circuit C pub (privates.map fun value i => value.testBit i)
    privates
  let W : Witness C.wordLog := fun i => BitVec.ofNat 64 (ws.getD i.val 0).toNat
  return C.toSystem.check pub W

/-- Runs the check. -/
def main (_ : List String) : IO UInt32 := do
  let some (x, w) := Check.chainsCase 0 | do
    IO.eprintln "no counter gives digits of the sum wanted"
    return 1
  let privates := inputNumbers x w
  let ds := (digits x w).toList.map (·.toNat)
  IO.println s!"digits {ds}, {privates.length} private inputs"
  let flip (at' : Nat) (l : List Nat) : List Nat := l.modify at' (· ^^^ 1)
  -- A counter whose digits sum to something else, with the private inputs it would have.
  let wrongSum : List Nat := Id.run do
    let other := (List.range 1000).find? fun counter =>
      ((digits x { w with counter := BitVec.ofNat 32 counter }).toList.map (·.toNat)).sum
        ≠ digitSum
    let w' := { w with counter := BitVec.ofNat 32 (other.getD 0) }
    return (inputNumbers x w' ++ List.replicate privates.length 0).take privates.length
  let cases : List (String × Statement × List Nat × Bool) :=
    [("an honest signature", x, privates, true),
      ("another key", { x with key := x.key.set 7 (x.key[7] ^^^ 1) }, privates, false),
      ("another message", { x with message := x.message.set 0 (x.message[0] ^^^ 1) }, privates,
        false),
      ("a wrong leaf", x, flip 0 privates, false),
      ("a wrong value of the signature", x, flip 5 privates, false),
      ("a step at a wrong position", x, flip 19 privates, false),
      ("a switch set wrongly", x, flip (privates.length - 1) privates, false),
      ("digits of another sum", x, wrongSum, false)]
  let mut ok := true
  for (label, x, privates, expected) in cases do
    match satisfied x privates with
    | .error e =>
      IO.eprintln s!"{label}: {e}"
      return 1
    | .ok got =>
      IO.println s!"{label}: satisfied={got}, expected {expected}"
      if got != expected then ok := false
  return if ok then 0 else 1

end Check.Chains
