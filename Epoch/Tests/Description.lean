import Epoch.Arithmetization.Description
import Epoch.Examples.MerklePath
import Epoch.Tests.LoweringChecks

/-!
# Nested descriptions

The Merkle path circuit at depth 3 is described with a definition per composite and shape, and the
root composite's three node runs share definitions: the first node, whose child is the leaf, a
private input that lives in its call, and the other two, whose child reaches them by a copy
constraint. The layer keys, constants that differ between the two later nodes, are arguments of
their shared definition. Runs of one name nested in each other, and a composite whose later run
calls a composite first run after its earlier run, are described too. `describe` succeeding means
its description expands to the circuit's copy constraints.

Tests run by compiled evaluation.
-/

namespace Arithmetization.Tests

open Examples

/-- The constants a definition call passes. -/
def constantArguments (call : DefinitionCall) : List Nat :=
  call.arguments.toList.filterMap fun | .constant value => some value | _ => none

/-- The names of the definitions of the depth-3 Merkle path's description, the definitions the
root composite's calls name, and whether its second and third calls pass the layer keys, which
differ, as constants. -/
def merkleDescription : Except String (List String × List Nat × Bool) := do
  let D ← describe (MerklePath.built 3)
  let calls := ((D.definitions.toList.find? (·.name == "merkle root")).map (·.calls)).getD #[]
  let keys := calls.toList.map constantArguments
  pure (D.definitions.toList.map (·.name), calls.toList.map (·.definition),
    keys.length == 3 && !(keys[1]!).isEmpty && keys[1]! != keys[2]!)

#guard merkleDescription matches
  .ok (["merkle node", "merkle node", "merkle root", "circuit"], [0, 1, 1], true)

/-- A call of `idChip` on the constant 3. -/
def callIdOnThree : CircuitM Unit := do let _ ← callTyped idTyped (#v[Value.constant 8 3], ())

/-- The circuit `program` assembles, with no public values, as the builder holds it. -/
def builtOf (program : CircuitM Unit) : CircuitBuilder := (assembled program fun _ => []).1

-- Runs of one name nested in each other: `x` within `x`.
#guard (describe (builtOf do callIdOnThree; composite "x" (composite "x" callIdOnThree))) matches
  .ok _

-- A composite whose first run calls no `y`, and whose later run does.
#guard (describe (builtOf do
  composite "x" callIdOnThree
  composite "x" (composite "y" callIdOnThree))) matches .ok _

end Arithmetization.Tests
