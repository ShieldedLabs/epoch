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
or message.

It then checks signatures that are wrong in one way each. A wrong leaf, a wrong value, a step's
position changed and a switch set wrongly each give a witness whose chains' ends do not hash to
the key, or whose routed items do not match, and the key's comparison alone may refuse them.
Two signatures are made to fail at one place only (`forge`), with the key their routed ends hash
to: one routes two chains' ends to each other's place, which only the ends' tags refuse; the
other has digits that sum to 4 more than they must and walks the 4 steps left over round a
chain through position 3. The tags of what is routed make each of the digits' sum and a step's
position at most 2 follow from the other, so that signature is refused while either constraint
is there: the check cannot tell one of them missing, only both. An honest signature made by
`forge` is accepted, so that what `forge` makes fails only where it is wrong.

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

/-- The item routed to the end of chain `chain` with `value`: tag `(chain, 3)`. -/
def endItem (chain : Nat) (value : Vector Blake3.Word 4) : Vector Blake3.Word 5 :=
  itemW chain 3 value

/-- The signature `w` with the steps `walk`, whose items are routed to what the steps are of
and then, as the chains' ends, to `ends`, honest or not: the statement `x` with the key those
ends hash to, and the private inputs, in the order `inputNumbers` has them, with the switches
that route what is made so. A constraint fails only where `walk` and `ends` are not honest. -/
def forge (x : Statement) (w : Signature) (walk : List (Nat × Nat × Vector Blake3.Word 4))
    (ends : List (Vector Blake3.Word 5)) : Statement × List Nat :=
  let made := (List.finRange chains).map (fun i => itemW i.val (digits x w)[i].toNat w.values[i])
    ++ walk.map (stepOut x.seed w.leaf)
  let wanted := walk.map stepIn ++ ends
  let settings :=
    if h : made.toArray.size = chains + steps ∧ wanted.toArray.size = chains + steps then
      Gadgets.Network.triangleSettings ⟨made.toArray, h.1⟩ ⟨wanted.toArray, h.2⟩
    else []
  let key := tweak x.seed (addressWords 5 w.leaf 0 0) (ends.flatMap (·.toList.drop 1)) 64
  let words (v : Vector Blake3.Word 4) := v.toList.map (·.toNat)
  ({ x with key }, [w.leaf.toNat, w.counter.toNat] ++ w.values.toList.flatMap words ++
    walk.flatMap (fun (chain, position, value) => [chain, position] ++ words value) ++
    settings.map (·.toNat))

/-- The honest ends of the chains of a signature on a statement, in order. -/
def honestEnds (x : Statement) (w : Signature) : List (Vector Blake3.Word 5) :=
  (List.finRange chains).map fun i =>
    endItem i.val (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i])

/-- A signature whose first two chains' ends are routed to each other's place: the key is that
of the ends so routed, and only the ends' tags are wrong. -/
def swappedEnds (x : Statement) (w : Signature) : Statement × List Nat :=
  let ends := honestEnds x w
  forge x w (walk x w) (ends.getD 1 default :: ends.getD 0 default :: ends.drop 2)

/-- A signature whose digits sum to 4 more than they must, so that its chains take 4 steps
fewer than the circuit has, which walks the 4 left over round a chain whose digit is 3: from
position 3, where a step's position wraps to 0, back to 3. The tags of what is routed match,
and the key is that of the ends routed; only the digits' sum is wrong, and a step's position
is 3. -/
def wrapped (x : Statement) (w : Signature) : Option (Statement × List Nat) := do
  let c ← (List.range chains).find? fun i => (digits x w).toList.getD i 0 == 3
  let start := w.values.toList.getD c default
  let (round, last) := [3, 0, 1, 2].foldl (fun (out, v) p =>
    (out ++ [(c, p, v)], stepValue x.seed w.leaf c p v)) ([], start)
  let ends := (honestEnds x w).set c (endItem c last)
  return forge x w (walk x w ++ round) ends

/-- Runs the check. -/
def main (_ : List String) : IO UInt32 := do
  let some (x, w) := Check.chainsCase 0 | do
    IO.eprintln "no counter gives digits of the sum wanted"
    return 1
  let privates := inputNumbers x w
  let ds := (digits x w).toList.map (·.toNat)
  IO.println s!"digits {ds}, {privates.length} private inputs"
  let flip (at' : Nat) (l : List Nat) : List Nat := l.modify at' (· ^^^ 1)
  -- A counter whose digits sum to 4 more than they must, with which `wrapped` makes a signature.
  let some wrong := (List.range 1000).findSome? fun counter =>
      let w' := { w with counter := BitVec.ofNat 32 counter }
      if ((digits x w').toList.map (·.toNat)).sum == digitSum + 4 then wrapped x w' else none
    | do IO.eprintln "no counter gives digits that sum to 4 more"; return 1
  let (swappedX, swapped) := swappedEnds x w
  let (forgedX, forged) := forge x w (walk x w) (honestEnds x w)
  let cases : List (String × Statement × List Nat × Bool) :=
    [("an honest signature", x, privates, true),
      ("an honest signature, as `forge` makes it", forgedX, forged, true),
      ("another key", { x with key := x.key.set 7 (x.key[7] ^^^ 1) }, privates, false),
      ("another message", { x with message := x.message.set 0 (x.message[0] ^^^ 1) }, privates,
        false),
      ("a wrong leaf", x, flip 0 privates, false),
      ("a wrong value of the signature", x, flip 5 privates, false),
      ("a step's position changed, with the switches as they were", x, flip 19 privates, false),
      ("a switch set wrongly", x, flip (privates.length - 1) privates, false),
      ("two chains' ends routed to each other's place, with their key", swappedX, swapped, false),
      ("digits that sum to 4 more, with 4 steps round through position 3, with their key",
        wrong.1, wrong.2, false)]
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
