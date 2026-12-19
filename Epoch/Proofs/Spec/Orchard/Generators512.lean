import Epoch.Proofs.Spec.Orchard.Defined

/-!
# Orchard's Sinsemilla generators 512 to 767

Each passes the check `generatorDefined`, by the kernel's evaluation, 128 to a theorem: the
kernel frees its memory between theorems.
-/

namespace RecoveryJoinSplit.Orchard

/-- Sinsemilla's generators 512 to 639 each pass `generatorDefined`. -/
theorem generatorDefined_from512 :
    (generators16 ++ generators17 ++ generators18 ++
      generators19).all generatorDefined = true := by
  decide +kernel

/-- Sinsemilla's generators 640 to 767 each pass `generatorDefined`. -/
theorem generatorDefined_from640 :
    (generators20 ++ generators21 ++ generators22 ++
      generators23).all generatorDefined = true := by
  decide +kernel

end RecoveryJoinSplit.Orchard
