import Epoch.Gadgets.Blake3
import Epoch.Proofs.Arithmetization.Completeness
import Epoch.Proofs.Arithmetization.LogCompleteness

/-!
# The compression chip is complete

Its program keeps a build state complete and adds no assertions, so its constraints hold exactly
when every committed vector holds what its witness source computes (`compressionChip_holds_iff`):
the assignment witness generation computes from any inputs satisfies it
(`compressionChip_holds_compute`), and every one that satisfies it is one its sources compute.
-/

namespace Gadgets.Blake3

open Arithmetization Arithmetization.Builder

variable {A : Prop}

theorem swapPair_complete (mask : Vec 32) (words : Vector (Vec 32) 16) (i j : Fin 16) :
    CompleteSpec A (swapPair mask words i j) :=
  .bind (xor_complete _ _) fun _ => .bind (and_complete _ _) fun _ =>
    .bind (xor_complete _ _) fun _ => .bind (xor_complete _ _) fun _ => .pure _

theorem swapPairs_complete (mask : Vec 32) (pairs : List (Fin 16 × Fin 16))
    (words : Vector (Vec 32) 16) : CompleteSpec A (swapPairs mask pairs words) :=
  CompleteSpec.foldlM (fun _ _ => swapPair_complete _ _ _ _) pairs words

theorem swapIf_complete (bit : Vec 1) (pairs : List (Fin 16 × Fin 16))
    (words : Vector (Vec 32) 16) : CompleteSpec A (swapIf bit pairs words) :=
  .bind (broadcast_complete _ _) fun _ => swapPairs_complete _ _ _

theorem halfStep_complete (a b c d m : Vec 32) (r₁ r₂ : Nat) :
    CompleteSpec A (halfStep a b c d m r₁ r₂) :=
  .bind (wrappingAdd_complete _ _ (by decide)) fun _ =>
    .bind (wrappingAddXor_complete _ _ _ (by decide)) fun _ =>
      .bind (rotateRight_complete _ _) fun _ =>
        .bind (wrappingAddXor_complete _ _ _ (by decide)) fun _ =>
          .bind (rotateRight_complete _ _) fun _ => .pure _

theorem quarterRound_complete (state : Vector (Vec 32) 16) (a b c d : Fin 16) (mx my : Vec 32) :
    CompleteSpec A (quarterRound state a b c d mx my) :=
  .bind (halfStep_complete _ _ _ _ _ _ _) fun _ =>
    .bind (halfStep_complete _ _ _ _ _ _ _) fun _ => .pure _

theorem applyRound_complete (state m : Vector (Vec 32) 16) :
    CompleteSpec A (applyRound state m) :=
  CompleteSpec.foldlM (fun _ _ => quarterRound_complete _ _ _ _ _ _ _) _ _

theorem applyRounds_complete :
    ∀ (n : Nat) (state m : Vector (Vec 32) 16), CompleteSpec A (applyRounds n state m)
  | 0, _, _ => .pure _
  | n + 1, _, _ => .bind (applyRound_complete _ _) fun _ => applyRounds_complete n _ _

theorem outputWords_complete (state : Vector (Vec 32) 16) :
    CompleteSpec A (outputWords state) :=
  .bind (CompleteSpec.ofFnM fun _ => .bind (xor_complete _ _) fun _ => output_complete _ _)
    fun _ => .pure _

theorem readInputs_complete : CompleteSpec A readInputs :=
  .bind (inputs_complete _ _ _) fun _ => .bind (inputs_complete _ _ _) fun _ =>
    .bind (input_complete _ _) fun _ => .bind (input_complete _ _) fun _ =>
      .bind (input_complete _ _) fun _ => .bind (input_complete _ _) fun _ => .pure _

theorem compressionState_complete : CompleteSpec A compressionState :=
  .bind readInputs_complete fun _ => .bind (swapIf_complete _ _ _) fun _ =>
    .bind (swapIf_complete _ _ _) fun _ =>
      .bind (CompleteSpec.ofFnM fun _ => constant_complete _ _) fun _ =>
        .bind (constant_complete _ _) fun _ => applyRounds_complete _ _ _

theorem compressionProgram_complete : CompleteSpec True compressionProgram :=
  .bind compressionState_complete fun _ => outputWords_complete _

/-- **The compression chip is complete**: its constraints hold exactly when every committed
vector holds what its witness source computes. -/
theorem compressionChip_holds_iff (v : Nat → Bits) :
    compressionChip.Holds v ↔ compressionChip.Computes v := by
  have hwf := compression.checks.2.1
  change compressionChip.WellFormed = true at hwf
  rw [compressionChip_eq] at hwf ⊢
  exact compressionProgram_complete.holds_iff_computes hwf v

/-- From any inputs, the compression chip holds on what witness generation computes. -/
theorem compressionChip_holds_compute (inputs : Nat → Bits) :
    compressionChip.Holds (compressionChip.compute inputs) := by
  have hwf := compression.checks.2.1
  change compressionChip.WellFormed = true at hwf
  rw [compressionChip_eq] at hwf ⊢
  exact compressionProgram_complete.holds_compute hwf inputs

/-! ## The hash gadgets call only complete chips -/

/-- The compression chip, typed, holds on what it computes from any inputs. -/
theorem compression_complete : compression.Complete := fun inputs =>
  compressionChip_holds_compute inputs

theorem compress_calls (cv : Vector (Value 32) 8) (block : Vector (Value 32) 16)
    (blockLength flags : Value 32) (swap : Swap) :
    CallsComplete (compress cv block blockLength flags swap) :=
  .bind (.callTyped compression_complete _) fun _ => .pure _

theorem hash_calls (key : Vector (Value 32) 8) (message : List (Value 32)) (length : Nat)
    (swap : Swap) (h : length ≤ 1024) : CallsComplete (hash key message length swap h) := by
  unfold hash
  exact CallsComplete.foldlM (fun _ _ => compress_calls _ _ _ _ _) _ _

theorem merkleNode_calls (key child sibling : Vector (Value 32) 8) (bit : Value 1) :
    CallsComplete (merkleNode key child sibling bit) :=
  .composite (hash_calls _ _ _ _ _)

theorem merkleRoot_calls {n : Nat} (keys : Vector (Vector (Value 32) 8) n)
    (leaf : Vector (Value 32) 8) (path : Vector (Vector (Value 32) 8 × Value 1) n) :
    CallsComplete (merkleRoot keys leaf path) :=
  .composite (CallsComplete.foldlM (fun _ _ => merkleNode_calls _ _ _ _) _ _)

end Gadgets.Blake3
