import Epoch.Spec.Poseidon

/-!
# The Poseidon specification on a published test vector

The hash of `0` and `1`, from the Zcash test vectors for Orchard's Poseidon
(`orchard_poseidon/hash/fp.py`), which the reference implementation carries.
-/

namespace Poseidon

open Pallas

/-- **The specification gives the published hash of `0` and `1`.** -/
theorem hash_zero_one : (hash (field 0) (field 1)).val =
    0x62ff1c32bb0ef109d6a1bc9399a083eed83c2a7fb54cdbe389d32a011d75883 := by
  decide +kernel

end Poseidon
