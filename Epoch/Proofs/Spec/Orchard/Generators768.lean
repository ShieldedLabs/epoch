import Epoch.Proofs.Spec.Orchard.Defined

/-!
# Orchard's Sinsemilla generators 768 to 1023

Each passes the check `generatorDefined`, by the kernel's evaluation, 128 to a theorem: the
kernel frees its memory between theorems.
-/

namespace RecoveryJoinSplit.Orchard

/-- Sinsemilla's generators 768 to 895 each pass `generatorDefined`. -/
theorem generatorDefined_from768 :
    (generators24 ++ generators25 ++ generators26 ++
      generators27).all generatorDefined = true := by
  decide +kernel

/-- Sinsemilla's generators 896 to 1023 each pass `generatorDefined`. -/
theorem generatorDefined_from896 :
    (generators28 ++ generators29 ++ generators30 ++
      generators31).all generatorDefined = true := by
  decide +kernel

end RecoveryJoinSplit.Orchard
