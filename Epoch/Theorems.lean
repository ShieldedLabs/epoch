import Epoch.Proofs.Examples.MerklePath
import Epoch.Proofs.Examples.MerklePathCompleteness
import Epoch.Proofs.Circuits.Transaction
import Epoch.Proofs.Spec.Transaction

/-!
# The top-level theorems

Imports every module that proves a statement in `Statements.lean`, so that `lake comparator` can
check them against it in one build.
-/
