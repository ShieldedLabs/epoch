import Epoch.Proofs.Spec.Orchard.Defined

/-!
# Orchard's Sinsemilla generators 0 to 255

Each passes the check `generatorDefined`, by the kernel's evaluation, 128 to a theorem: the
kernel frees its memory between theorems.
-/

namespace RecoveryJoinSplit.Orchard

/-- Sinsemilla's generators 0 to 127 each pass `generatorDefined`. -/
theorem generatorDefined_from0 :
    (generators0 ++ generators1 ++ generators2 ++
      generators3).all generatorDefined = true := by
  decide +kernel

/-- Sinsemilla's generators 128 to 255 each pass `generatorDefined`. -/
theorem generatorDefined_from128 :
    (generators4 ++ generators5 ++ generators6 ++
      generators7).all generatorDefined = true := by
  decide +kernel

end RecoveryJoinSplit.Orchard
