import Epoch.Gadgets.JoinSplit
import Epoch.Proofs.Gadgets.PointEncoding
import Epoch.Proofs.Gadgets.Sinsemilla

/-!
# The Recovery JoinSplit's parts: bytes

What the note's programs hash, as bytes: a 64-bit value holds its 8 little-endian bytes, and the
commitment randomness is the specification's for the bytes its message holds.
-/

namespace Gadgets.JoinSplit

open Arithmetization Gadgets.FieldProduct Gadgets.Blake2b Gadgets.ExpandSeed

/-- **A 64-bit value holds its 8 little-endian bytes.** -/
theorem holdsBytes_value (env : Env) (value : Value 64) :
    HoldsBytes env (wordParts #v[value])
      (RecoveryJoinSplit.littleEndian 8 (wordOf env value).toNat).toList := by
  refine ⟨by simp [wordParts, messageWidth, Part.of], fun k => ?_⟩
  rw [byteBits_littleEndian, BitVec.testBit_toNat]
  simp only [wordParts, Vector.toList_mk, List.map_cons, List.map_nil, messageBits, Part.of,
    wordOf, getLsbD_toWord]
  by_cases hk : k < 64
  · simp [hk]
  · simp [hk]

/-- **A note's commitment randomness**, for the bytes its fields hold. -/
theorem noteRandomness_spec (seed : Vector (Value 64) 4) (fields : List Part)
    (rho psi : FieldValue) :
    Spec (noteRandomness seed fields rho psi) (fun r env =>
      ∀ bytes : List Byte, HoldsBytes env fields bytes →
        r.value env = RecoveryJoinSplit.scalar (RecoveryJoinSplit.expandSeed
          (wordBytes (wordsOf env seed)) 0x0b
          (bytes ++ (RecoveryJoinSplit.littleEndian 32 (rho.value env)).toList ++
            (RecoveryJoinSplit.littleEndian 32 (psi.value env)).toList))) :=
  Spec.seq (expandSeed_spec _ 0x0b _) fun digest =>
    (toScalar_spec digest).mono fun r env ⟨_, hvalue⟩ hdigest bytes hfields => by
      rw [hvalue, hdigest _ _ (holdsBytes_wordParts env seed)
        ((hfields.append (holdsBytes_fieldParts env rho)).append
          (holdsBytes_fieldParts env psi))]
      rfl

/-! ## A message's parts as a Sinsemilla message -/

theorem messageSize_partsMessage : ∀ parts : List Part,
    Sinsemilla.messageSize (partsMessage parts) = messageWidth parts
  | [] => rfl
  | part :: rest => by
    show part.width + Sinsemilla.messageSize (partsMessage rest) = part.width + messageWidth rest
    rw [messageSize_partsMessage rest]

/-- The bits of a Sinsemilla message made of a hash's parts are the parts' bits, in order. -/
theorem messageBits_partsMessage (env : Env) : ∀ parts : List Part,
    Sinsemilla.messageBits env (partsMessage parts) =
      (List.range (messageWidth parts)).map (messageBits env parts)
  | [] => rfl
  | part :: rest => by
    show (List.range part.width).map (part.value.term.eval env) ++
      Sinsemilla.messageBits env (partsMessage rest) =
        (List.range (part.width + messageWidth rest)).map (messageBits env (part :: rest))
    rw [messageBits_partsMessage env rest, List.range_add, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left fun k hk => by
        simp only [messageBits, List.mem_range.mp hk, ↓reduceIte]
    · exact List.map_congr_left fun k _ => by
        simp only [Function.comp, messageBits, show ¬ part.width + k < part.width by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]

/-- **Parts that hold bytes are, as a Sinsemilla message, the bits of the bytes' number.** -/
theorem messageBits_of_holdsBytes {env : Env} {parts : List Part} {bytes : List Byte}
    (h : HoldsBytes env parts bytes) :
    Sinsemilla.messageBits env (partsMessage parts) =
      RecoveryJoinSplit.bits (RecoveryJoinSplit.ofLittleEndian bytes) (8 * bytes.length) := by
  rw [messageBits_partsMessage, h.1]
  exact List.map_congr_left fun k _ => (h.2 k).trans (testBit_littleEndian bytes k).symm

end Gadgets.JoinSplit
