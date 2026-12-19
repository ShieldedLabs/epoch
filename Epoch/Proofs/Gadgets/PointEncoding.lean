import Epoch.Gadgets.PointEncoding
import Epoch.Proofs.Gadgets.ExpandSeed

/-!
# A point's bytes, proved

`holdsBytes_pointParts`: a point's parts hold the 32 little-endian bytes of its `x` with the
parity of its `y` as bit 255, which is the specification's encoding of the point they hold.
-/

namespace Gadgets.PointEncoding

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Blake2b
  Gadgets.ExpandSeed

/-- **A point's parts hold its bytes.** -/
theorem holdsBytes_pointParts (env : Env) (point : PointValue) :
    HoldsBytes env (pointParts point) (RecoveryJoinSplit.littleEndian 32
      (point.x.value env + 2 ^ 255 * (point.y.value env % 2))).toList := by
  have hx : point.x.value env < 2 ^ 255 := number_lt _ 255
  refine ⟨by simp [pointParts, messageWidth, Part.of], fun k => ?_⟩
  rw [byteBits_littleEndian, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx, testBit_value]
  simp only [pointParts, messageBits, Part.of, eval_slice, Nat.sub_sub, Nat.reduceAdd]
  by_cases h0 : k < 64
  · simp [h0, show k < 256 by omega, show k < 255 by omega]
  · by_cases h1 : k < 128
    · simp [h0, h1, show k - 64 < 64 by omega, show k < 256 by omega, show k < 255 by omega]
    · by_cases h2 : k < 192
      · simp [h0, h1, h2, show ¬ k - 64 < 64 by omega, show k - 128 < 64 by omega,
          show k < 256 by omega, show k < 255 by omega]
      · by_cases h3 : k < 255
        · simp [h0, h1, h2, h3, show ¬ k - 64 < 64 by omega, show ¬ k - 128 < 64 by omega,
            show k - 192 < 63 by omega, show k < 256 by omega]
        · by_cases h4 : k = 255
          · subst h4
            have hy0 := testBit_value env point.y 0
            simp only [show (0 : Nat) < 64 by decide, ↓reduceIte] at hy0
            have hparity : (point.y.value env % 2 ^ 1).testBit 0 =
                point.y.low[0].term.eval env 0 := by
              rw [Nat.testBit_mod_two_pow, hy0]; rfl
            simp [hparity]
          · have hsmall : point.y.value env % 2 < 2 ^ 1 := Nat.mod_lt _ (by decide)
            have hhigh : (point.y.value env % 2).testBit (k - 255) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsmall
                (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k - 255 by omega)))
            simp [h0, h3, hhigh, show ¬ k - 64 < 64 by omega,
              show ¬ k - 128 < 64 by omega, show ¬ k - 192 < 63 by omega,
              show ¬ k - 255 < 1 by omega]

end Gadgets.PointEncoding
