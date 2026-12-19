import Epoch.Proofs.Spec.Orchard.Defined

/-!
# Orchard's Sinsemilla generators 256 to 511

Each passes the check `generatorDefined`, by the kernel's evaluation, 128 to a theorem: the
kernel frees its memory between theorems.
-/

namespace RecoveryJoinSplit.Orchard

/-- Sinsemilla's generators 256 to 383 each pass `generatorDefined`. -/
theorem generatorDefined_from256 :
    (generators8 ++ generators9 ++ generators10 ++
      generators11).all generatorDefined = true := by
  decide +kernel

/-- Sinsemilla's generators 384 to 511 each pass `generatorDefined`. -/
theorem generatorDefined_from384 :
    (generators12 ++ generators13 ++ generators14 ++
      generators15).all generatorDefined = true := by
  decide +kernel

end RecoveryJoinSplit.Orchard
