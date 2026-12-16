import Epoch.Arithmetization.Description
import Epoch.Examples.MerklePath

/-!
# Nested descriptions

The Merkle path circuit at depth 3 is described with a definition per composite and shape, and the
root composite's three node runs share definitions: the first node, whose child is the leaf, a
private input that lives in its call, and the other two, whose child reaches them by a copy
constraint. `describe` succeeding means its description expands to the circuit's copy
constraints.

Tests run by compiled evaluation.
-/

namespace Arithmetization.Tests

open Examples

/-- The names of the definitions of the depth-3 Merkle path's description, and the definitions
the root composite's calls name. -/
def merkleDescription : Except String (List String × List Nat) := do
  let D ← describe ((MerklePath.program 3).run {}).2
  let root := D.definitions.toList.find? (·.name == "merkle root 3")
  pure (D.definitions.toList.map (·.name),
    ((root.map (·.calls.toList)).getD []).map (·.definition))

#guard merkleDescription matches
  .ok (["merkle node", "merkle node", "merkle root 3", "merkle path 3"], [0, 1, 1])

end Arithmetization.Tests
