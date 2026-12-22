import Epoch.Examples.ValueBalance
import Epoch.Check.Witness
import Epoch.Proofs.R1CS

/-!
# Check: the value balance

`lake exe check-value-balance <actions>` compiles the value balance of that many actions,
generates witnesses with the generator completeness is proved of (`Entry.fillAll`), on the
private inputs the theorem names (`Gadgets.balanceInputs`) and the public input of a statement
(`encodePublic`), checks that the exporter's generator computes the same, and checks, as
`System.check` decides, which satisfy the compiled system: values that balance do, with a
positive and with a negative balance, and with only one kind enabled; a wrong balance, a
value whose kind is disabled, and a word of flags with a bit set above its two flags do not. For one or two actions it also checks that the witness
is, word for word, the one the theorem names (`Circuit.generate`).

This is compiled code testing the compiler, the layout of a witness in words, and the
exporter's generator, on wide sums, guards and narrow public values.
-/

namespace Check.ValueBalance

open Arithmetization R1CS

/-- Whether the generated witness for the spent and new values given satisfies the compiled
system on the public input of statement `x` with the bits of `above` set in its word of flags,
or why there is no witness. -/
def satisfied (olds news : List Nat) (x : Examples.ValueBalance.Statement) (above : Nat) :
    Except String Bool := do
  let circuit := Examples.ValueBalance.circuit olds.length
  let values : Examples.ValueBalance.Values olds.length :=
    Vector.ofFn fun i => (BitVec.ofNat 64 (olds.getD i.val 0), BitVec.ofNat 64 (news.getD i.val 0))
  let some C := circuit.compile | throw "the circuit does not compile"
  let pub : PublicInput C.publicWords := fun j =>
    if h : j.val < 2 then
      Examples.ValueBalance.encodePublic x ⟨j.val, h⟩ ||| (if j.val = 1 then .ofNat 64 above else 0)
    else 0
  let ws ← Check.Witness.agreedWords circuit C pub (Gadgets.balanceInputs values)
    ((olds.zip news).flatMap fun (o, n) => [o, n]) (whole := olds.length ≤ 2)
  let W : Witness C.wordLog := fun i => BitVec.ofNat 64 (ws.getD i.val 0).toNat
  return C.toSystem.check pub W

/-- Runs the check with the number of actions given, which is not zero. -/
def main (args : List String) : IO UInt32 := do
  let some n := args.head?.bind String.toNat? | do
    IO.eprintln "usage: check-value-balance <actions>"
    return 2
  if n = 0 then
    IO.eprintln "check-value-balance: the cases need an action"
    return 2
  let large := (List.range n).map fun i => 2 ^ 64 - 1 - 1000 * i
  let larger := (List.range n).map fun i => 2 ^ 64 - 5 - 1000 * i - 7 * i
  let small := (List.range n).map fun i => 3 * i + 1
  let zeros := (List.range n).map fun _ => 0
  let sum (l : List Nat) : Nat := l.foldl (· + ·) 0
  let gap : Int := Int.ofNat (sum large) - Int.ofNat (sum larger)
  let total : Int := Int.ofNat (sum small)
  let statement (balance : Int) (spends outputs : Bool) : Examples.ValueBalance.Statement :=
    { balance := BitVec.ofInt 64 balance, enableSpends := spends, enableOutputs := outputs }
  let mut ok := true
  for (label, olds, news, x, above, expected) in
      [("a set bit above the two flags", large, larger, statement gap true true, 4, false),
        ("the top bit of the flags' word set", large, larger, statement gap true true, 2 ^ 63,
          false)] ++ List.map (fun (label, olds, news, x, expected) =>
        (label, olds, news, x, 0, expected))
      [("values that balance", large, larger, statement gap true true, true),
        ("a negative balance", larger, large, statement (-gap) true true, true),
        ("a wrong balance", large, larger, statement (gap + 1) true true, false),
        ("spends only", small, zeros, statement total true false, true),
        ("outputs only", zeros, small, statement (-total) false true, true),
        ("a spent value with spends disabled", small, zeros, statement total false true,
          false),
        ("a new value with outputs disabled", zeros, small, statement (-total) true
          false, false),
        ("zero values with nothing enabled", zeros, zeros, statement 0 false false, true)] do
    match satisfied olds news x above with
    | .error e =>
      IO.eprintln s!"{n} actions: {e}"
      return 1
    | .ok got =>
      IO.println s!"{n} actions, {label}: satisfied={got}, expected {expected}"
      if got != expected then ok := false
  return if ok then 0 else 1

end Check.ValueBalance
