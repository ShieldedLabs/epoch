import Epoch.Proofs.Examples.MerklePath
import Epoch.Proofs.Examples.ValueBalance
import Epoch.Proofs.Examples.ChainsComplete
import Epoch.Proofs.Circuits.TransactionWithoutSpendAuthority
import Epoch.Proofs.Arithmetization.Exported
import Epoch.Proofs.VK

/-!
# The top-level theorems

Imports every module that proves a statement in `Statements.lean`, so that `lake comparator` can
check them against it in one build.
-/
