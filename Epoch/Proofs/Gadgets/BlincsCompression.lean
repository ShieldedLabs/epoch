import Epoch.Gadgets.BlincsCompression
import Epoch.Proofs.Gadgets.Compression

/-!
# Soundness and completeness of the sparse BLINCS BLAKE3 compression chips

`compressTrunc_spec` proves that the sparse zero-word and constant-folding compression program
computes the exact truncated BLAKE3 chaining value of its inputs, matching `Blake3.chainingValue`.
`compressTrunc_honest` proves honest-witness completeness for every call of the specialized chips
(`chip16Out16`, `chip32Out16`, `chip48Out16`, `chip64Out16`, `chipKMsg`, `chipHMsgX`,
`chipMsgBlock`, `chipVK`).
-/

namespace Gadgets.Blincs

open Arithmetization Gadgets.Blake3

/-- If `v` has no variable terms, its value in every environment equals `BitVec.ofNat 32 c`. -/
theorem wordOf_of_isConst (env : Env) {v : Value 32} {c : Nat} (h : isConst v = some c) :
    wordOf env v = BitVec.ofNat 32 c := by
  unfold isConst at h
  split at h
  · rename_i hempty
    have hnil : v.term.terms = [] := List.isEmpty_iff.mp hempty
    have hc : v.term.constant = c := Option.some.inj h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wordOf, getLsbD_toWord]
    simp only [Linear.eval, hnil, termsAt_nil, Bool.false_xor, hc, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_ofNat]
  · contradiction

/-- If `isConstZero v = true`, its value in every environment is `0#32`. -/
theorem wordOf_of_isConstZero (env : Env) {v : Value 32} (h : isConstZero v = true) :
    wordOf env v = 0#32 := by
  unfold isConstZero at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hnil : v.term.terms = [] := List.isEmpty_iff.mp h.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordOf, getLsbD_toWord]
  simp [Linear.eval, hnil, h.2]

/-- Soundness of `wrappingAddOpt`. -/
theorem wrappingAddOpt_spec (x y : Value 32) :
    Spec (wrappingAddOpt x y) fun r env => wordOf env r = wordOf env x + wordOf env y := by
  unfold wrappingAddOpt
  split
  · rename_i vx vy hx hy
    exact Spec.pure fun env => by
      rw [wordOf_constant, wordOf_of_isConst env hx, wordOf_of_isConst env hy]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
  · split
    · rename_i hx0
      exact Spec.pure fun env => by rw [wordOf_of_isConstZero env hx0, BitVec.zero_add]
    · split
      · rename_i hy0
        exact Spec.pure fun env => by rw [wordOf_of_isConstZero env hy0, BitVec.add_zero]
      · exact wrappingAdd_spec x y (by decide)

/-- Soundness of `wrappingAddXorOpt`. -/
theorem wrappingAddXorOpt_spec (x y mask : Value 32) :
    Spec (wrappingAddXorOpt x y mask) fun r env =>
      wordOf env r.1 = wordOf env x + wordOf env y ∧
        wordOf env r.2 = (wordOf env x + wordOf env y) ^^^ wordOf env mask := by
  unfold wrappingAddXorOpt
  split
  · rename_i vx vy hx hy
    exact Spec.pure fun env => by
      have hs : wordOf env (Value.constant 32 ((vx + vy) % 2 ^ 32)) =
          wordOf env x + wordOf env y := by
        rw [wordOf_constant, wordOf_of_isConst env hx, wordOf_of_isConst env hy]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
      exact ⟨hs, by rw [wordOf_xor, hs]⟩
  · split
    · rename_i hy0
      exact Spec.pure fun env => by
        rw [wordOf_of_isConstZero env hy0, BitVec.add_zero, wordOf_xor]
        exact ⟨rfl, rfl⟩
    · split
      · rename_i hx0
        exact Spec.pure fun env => by
          rw [wordOf_of_isConstZero env hx0, BitVec.zero_add, wordOf_xor]
          exact ⟨rfl, rfl⟩
      · exact wrappingAddXor_spec x y mask (by decide)

/-- Soundness of sparse `halfPairOpt`. -/
theorem halfPairOpt_spec (g h : Mixed) (m n : Value 32) {r₁ r₂ : Nat} (hr₁ : r₁ < 32)
    (hr₂ : r₂ < 32) :
    Spec (halfPairOpt g h m n r₁ r₂) fun r env =>
      HalfOf env g m r₁ r₂ r.1 ∧ HalfOf env h n r₁ r₂ r.2 := by
  unfold halfPairOpt
  exact Spec.seq (wrappingAddOpt_spec g.a g.b) fun sum =>
    Spec.seq (wrappingAddOpt_spec h.a h.b) fun sum' =>
      Spec.seq (wrappingAddXorOpt_spec sum m g.d) fun first =>
        Spec.seq (wrappingAddXorOpt_spec sum' n h.d) fun first' =>
          Spec.seq (wrappingAddXorOpt_spec g.c (first.2.rotateRight r₁) g.b) fun second =>
            Spec.seq (wrappingAddXorOpt_spec h.c (first'.2.rotateRight r₁) h.b) fun second' =>
              Spec.pure fun env e₂' e₂ e₁' e₁ es' es =>
                ⟨halfOf_intro env g m sum first second hr₁ hr₂ es e₁ e₂,
                  halfOf_intro env h n sum' first' second' hr₁ hr₂ es' e₁' e₂'⟩

/-- Soundness of sparse `quarterPairOpt`. -/
theorem quarterPairOpt_spec (st : Vector (Value 32) 16) (p : PairStep) (m : Vector (Value 32) 16) :
    Spec (quarterPairOpt st p m) fun r env =>
      wordsOf env r =
        _root_.Blake3.g (_root_.Blake3.g (wordsOf env st) p.a p.b p.c p.d (wordOf env m[p.x])
          (wordOf env m[p.y])) p.a' p.b' p.c' p.d' (wordOf env m[p.x']) (wordOf env m[p.y']) := by
  unfold quarterPairOpt
  refine Spec.seq (halfPairOpt_spec ⟨st[p.a], st[p.b], st[p.c], st[p.d]⟩
      ⟨st[p.a'], st[p.b'], st[p.c'], st[p.d']⟩ m[p.x] m[p.x'] (r₁ := 16) (r₂ := 12) (by decide)
      (by decide)) fun first =>
    Spec.seq (halfPairOpt_spec first.1 first.2 m[p.y] m[p.y'] (r₁ := 8) (r₂ := 7) (by decide)
      (by decide)) fun second => Spec.pure fun env e₂ e₁ => ?_
  have inner := g_of_halves env (wordsOf env st) p.a p.b p.c p.d
    ⟨st[p.a], st[p.b], st[p.c], st[p.d]⟩ first.1 second.1 m[p.x] m[p.y]
    (getElem_wordsOf ..) (getElem_wordsOf ..) (getElem_wordsOf ..) (getElem_wordsOf ..) e₁.1 e₂.1
  have keep : ∀ i ∈ [p.a', p.b', p.c', p.d'],
      (_root_.Blake3.g (wordsOf env st) p.a p.b p.c p.d (wordOf env m[p.x])
        (wordOf env m[p.y]))[i] = wordOf env st[i] := fun i hi =>
    (getElem_g_of_ne _ _ _ _ _ _ _ i (p.apart i hi)).trans (getElem_wordsOf ..)
  rw [g_of_halves env _ p.a' p.b' p.c' p.d' ⟨st[p.a'], st[p.b'], st[p.c'], st[p.d']⟩ first.2
    second.2 m[p.x'] m[p.y'] (keep _ (by simp)) (keep _ (by simp)) (keep _ (by simp))
    (keep _ (by simp)) e₁.2 e₂.2, inner]
  simp only [wordsOf_set]

/-- Soundness of one sparse BLAKE3 round. -/
theorem applyRoundOpt_spec (st m : Vector (Value 32) 16) :
    Spec (applyRoundOpt st m) fun r env =>
      wordsOf env r = _root_.Blake3.round (wordsOf env st) (wordsOf env m) := by
  refine Spec.mono (Spec.foldlM (fun r env => wordsOf env r)
      (fun env s (p : PairStep) =>
        _root_.Blake3.g (_root_.Blake3.g s p.a p.b p.c p.d (wordsOf env m)[p.x]
          (wordsOf env m)[p.y]) p.a' p.b' p.c' p.d' (wordsOf env m)[p.x'] (wordsOf env m)[p.y'])
      (fun acc p => Spec.mono (quarterPairOpt_spec acc p m) fun _ env h => by simpa using h)
      roundSteps st) fun r env h => ?_
  rw [h]
  rfl

/-- Soundness of `n` sparse BLAKE3 rounds. -/
theorem applyRoundsOpt_spec (n : Nat) : ∀ st m : Vector (Value 32) 16,
    Spec (applyRoundsOpt n st m) fun r env =>
      wordsOf env r = _root_.Blake3.rounds n (wordsOf env st) (wordsOf env m) := by
  induction n with
  | zero => exact fun st m => Spec.pure fun _ => rfl
  | succ n ih =>
    intro st m
    rw [applyRoundsOpt]
    refine Spec.seq (applyRoundOpt_spec st m) fun st' =>
      Spec.mono (ih st' _) fun r env e₂ e₁ => ?_
    rw [e₂, e₁, wordsOf_permute, _root_.Blake3.rounds]

/-- **Soundness of `compressTrunc`**: every sparse zero-word BLINCS compression computes the exact
first `outWords` words of `Blake3.chainingValue`. -/
theorem compressTrunc_spec (outWords : Nat) (hOut : outWords ≤ 8)
    (cv : Vector (Value 32) 8) (block : Vector (Value 32) 16) (counter : Value 64)
    (blockLength flags : Value 32) :
    Spec (compressTrunc outWords hOut cv block counter blockLength flags) fun out env =>
      wordsOf env out =
        truncWords outWords hOut
          (_root_.Blake3.chainingValue (wordsOf env cv) (wordsOf env block)
            (wordOf env counter) (wordOf env blockLength) (wordOf env flags)) := by
  unfold compressTrunc
  refine Spec.seq (align_spec _ _) fun _ =>
    Spec.seq (applyRoundsOpt_spec 7 _ block) fun st => Spec.seq (align_spec _ _) fun _ =>
      Spec.mono (Spec.ofFnM fun k : Fin outWords =>
          materialize_spec (st[k.val]'(by omega) |>.xor (st[k.val + 8]'(by omega))))
        fun out env hout _ erounds _ => ?_
  simp only [show ∀ (i : Nat) (h : i < 8), (Vector.ofFn fun i : Fin 8 =>
      Value.constant 32 _root_.Blake3.IV[i].toNat)[i] =
        Value.constant 32 _root_.Blake3.IV[i].toNat from fun i h => by simp] at erounds
  rw [wordsOf_initialState] at erounds
  apply Vector.ext; intro k hk
  show (wordsOf env out)[k] = _
  have ek := congrArg (·[k]'(by omega)) erounds
  have ek' := congrArg (·[k + 8]'(by omega)) erounds
  simp only [getElem_wordsOf] at ek ek'
  have eout : wordOf env out[k] = wordOf env (st[k].xor st[k + 8]) := (hout ⟨k, hk⟩).2
  rw [getElem_wordsOf, eout, wordOf_xor, ek, ek']
  simp only [truncWords, _root_.Blake3.chainingValue, _root_.Blake3.compress,
    Vector.getElem_ofFn, Fin.getElem_fin, show k < 8 by omega, ↓reduceDIte]

/-- Words of `padBlock msg` equal `padBlockWords (wordsOf env msg)`. -/
theorem wordsOf_padBlock {n : Nat} (env : Env) (msg : Vector (Value 32) n) :
    wordsOf env (padBlock msg) = padBlockWords (wordsOf env msg) := by
  apply Vector.ext; intro i hi
  rw [getElem_wordsOf]
  simp only [padBlock, padBlockWords, Vector.getElem_ofFn]
  split
  · rfl
  · exact wordOf_constant env 32 0

/-- Semantics of `chip16Out16`. -/
def compress16Words (inputs : Wires.Meaning Inputs16) : Vector (BitVec 32) 4 :=
  let (cv, msg, ctr) := inputs
  truncWords 4 (by decide)
    (_root_.Blake3.chainingValue cv (padBlockWords msg) ctr 16#32
      (BitVec.ofNat 32 FLAGS_KEYED_SINGLE))

/-- **Soundness of `chip16Out16`**: every call computes the 16-byte truncated keyed `BLAKE3f`. -/
theorem chip16Out16_spec (inputs : Inputs16) :
    Spec (call chip16Out16 inputs) fun out env =>
      Wires.read env out = compress16Words (Wires.read env inputs) :=
  call_spec (I := Inputs16) (O := Vector (Value 32) 4) (program := compress16Out16)
    (R := fun i o => o = compress16Words i)
    (fun (cv, msg, ctr) => Spec.mono (compressTrunc_spec 4 (by decide) cv (padBlock msg) ctr _ _)
      fun out env h => by
        show wordsOf env out = compress16Words (wordsOf env cv, wordsOf env msg, wordOf env ctr)
        rw [h, wordsOf_padBlock, wordOf_constant, wordOf_constant]
        rfl) _ inputs

/-- Semantics of `chip32Out16`. -/
def compress32Words (inputs : Wires.Meaning Inputs32) : Vector (BitVec 32) 4 :=
  let (cv, msg, ctr) := inputs
  truncWords 4 (by decide)
    (_root_.Blake3.chainingValue cv (padBlockWords msg) ctr 32#32
      (BitVec.ofNat 32 FLAGS_KEYED_SINGLE))

/-- **Soundness of `chip32Out16`**: every call computes the 32-byte input, 16-byte output keyed
`BLAKE3f`. -/
theorem chip32Out16_spec (inputs : Inputs32) :
    Spec (call chip32Out16 inputs) fun out env =>
      Wires.read env out = compress32Words (Wires.read env inputs) :=
  call_spec (I := Inputs32) (O := Vector (Value 32) 4) (program := compress32Out16)
    (R := fun i o => o = compress32Words i)
    (fun (cv, msg, ctr) => Spec.mono (compressTrunc_spec 4 (by decide) cv (padBlock msg) ctr _ _)
      fun out env h => by
        show wordsOf env out = compress32Words (wordsOf env cv, wordsOf env msg, wordOf env ctr)
        rw [h, wordsOf_padBlock, wordOf_constant, wordOf_constant]
        rfl) _ inputs

/-- Semantics of `chip48Out16`. -/
def compress48Words (inputs : Wires.Meaning Inputs48) : Vector (BitVec 32) 4 :=
  let (cv, msg, ctr) := inputs
  truncWords 4 (by decide)
    (_root_.Blake3.chainingValue cv (padBlockWords msg) ctr 48#32
      (BitVec.ofNat 32 FLAGS_KEYED_SINGLE))

/-- **Soundness of `chip48Out16`**: every call computes the 48-byte input, 16-byte output keyed
`BLAKE3f`. -/
theorem chip48Out16_spec (inputs : Inputs48) :
    Spec (call chip48Out16 inputs) fun out env =>
      Wires.read env out = compress48Words (Wires.read env inputs) :=
  call_spec (I := Inputs48) (O := Vector (Value 32) 4) (program := compress48Out16)
    (R := fun i o => o = compress48Words i)
    (fun (cv, msg, ctr) => Spec.mono (compressTrunc_spec 4 (by decide) cv (padBlock msg) ctr _ _)
      fun out env h => by
        show wordsOf env out = compress48Words (wordsOf env cv, wordsOf env msg, wordOf env ctr)
        rw [h, wordsOf_padBlock, wordOf_constant, wordOf_constant]
        rfl) _ inputs

/-- Semantics of `chip64Out16`. -/
def compress64Words (inputs : Wires.Meaning Inputs64) : Vector (BitVec 32) 4 :=
  let (cv, msg, ctr) := inputs
  truncWords 4 (by decide)
    (_root_.Blake3.chainingValue cv msg ctr 64#32
      (BitVec.ofNat 32 FLAGS_KEYED_SINGLE))

/-- **Soundness of `chip64Out16`**: every call computes the 64-byte input, 16-byte output keyed
`BLAKE3f`. -/
theorem chip64Out16_spec (inputs : Inputs64) :
    Spec (call chip64Out16 inputs) fun out env =>
      Wires.read env out = compress64Words (Wires.read env inputs) :=
  call_spec (I := Inputs64) (O := Vector (Value 32) 4) (program := compress64Out16)
    (R := fun i o => o = compress64Words i)
    (fun (cv, msg, ctr) => Spec.mono (compressTrunc_spec 4 (by decide) cv msg ctr _ _)
      fun out env h => by
        show wordsOf env out = compress64Words (wordsOf env cv, wordsOf env msg, wordOf env ctr)
        rw [h, wordOf_constant, wordOf_constant]
        rfl) _ inputs

/-! ## Soundness of `chipKMsg`, `chipHMsgX`, `chipMsgBlock`, `chipVK`, `chip16x2Out16`, and `chip32x3Out16` -/

/-- Semantics of `chipKMsg` per `blincs#91` (`226c9583`: full 32-byte `R[0..32]` + `VK[0..24]` + `shape4` = 60 B). -/
def compressKMsgWords (shape4 : Nat) (inputs : Wires.Meaning InputsKMsg) :
    Vector (BitVec 32) 8 :=
  let cv : Vector (BitVec 32) 8 := inputs.1
  let r8 : Vector (BitVec 32) 8 := inputs.2.1
  let vk6 : Vector (BitVec 32) 6 := inputs.2.2
  let blk : Vector (BitVec 32) 16 :=
    #v[r8[0], r8[1], r8[2], r8[3], r8[4], r8[5], r8[6], r8[7],
       vk6[0], vk6[1], vk6[2], vk6[3], vk6[4], vk6[5],
       BitVec.ofNat 32 shape4, 0#32]
  _root_.Blake3.chainingValue cv blk (BitVec.ofNat 64 T_K_MSG) 60#32
    (BitVec.ofNat 32 FLAGS_KEYED_SINGLE)

/-- `wordsOf` distributes over an explicit 16-word vector literal. -/
theorem wordsOf_vec16 (env : Env) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Value 32) :
    wordsOf env #v[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] =
      #v[wordOf env v0, wordOf env v1, wordOf env v2, wordOf env v3,
         wordOf env v4, wordOf env v5, wordOf env v6, wordOf env v7,
         wordOf env v8, wordOf env v9, wordOf env v10, wordOf env v11,
         wordOf env v12, wordOf env v13, wordOf env v14, wordOf env v15] := by
  apply Vector.ext; intro i hi
  rw [getElem_wordsOf]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, h' => exact absurd h' (by omega)

/-- Truncating an 8-word vector to 8 words is the identity. -/
theorem truncWords_8 (v : Vector (BitVec 32) 8) : truncWords 8 (by decide) v = v := by
  apply Vector.ext; intro k hk
  simp [truncWords]

/-- **Soundness of `chipKMsg`**: every call computes the 60-byte `K_MSG` compression binding
full 32-byte `R[0..32]` (`blincs#91`). -/
theorem chipKMsg_spec (shape4 : Nat) (inputs : InputsKMsg) :
    Spec (call (chipKMsg shape4) inputs) fun out env =>
      Wires.read env out = compressKMsgWords shape4 (Wires.read env inputs) :=
  call_spec (I := InputsKMsg) (O := Vector (Value 32) 8) (program := compressKMsg shape4)
    (R := fun i o => o = compressKMsgWords shape4 i)
    (fun (cv, r8, vk6) => Spec.mono (compressTrunc_spec 8 (by decide) cv _ _ _ _)
      fun out env h => by
        show wordsOf env out = compressKMsgWords shape4 (wordsOf env cv, wordsOf env r8, wordsOf env vk6)
        rw [h, truncWords_8, wordsOf_vec16, wordOf_constant, wordOf_constant, wordOf_constant,
          wordOf_constant, wordOf_constant]
        simp only [compressKMsgWords, getElem_wordsOf]) _ inputs

/-- Semantics of `chipEpochSpendMsg` (`48` B: `[0x00, 14] || "epoch.v0.spend" || sighash`). -/
def compressEpochSpendMsgWords (inputs : Wires.Meaning (InputsMsgBlock 8)) :
    Vector (BitVec 32) 8 :=
  let cv : Vector (BitVec 32) 8 := inputs.1
  let sh : Vector (BitVec 32) 8 := inputs.2
  let blk : Vector (BitVec 32) 16 :=
    #v[BitVec.ofNat 32 EPOCH_SPEND_PREFIX_WORDS[0],
       BitVec.ofNat 32 EPOCH_SPEND_PREFIX_WORDS[1],
       BitVec.ofNat 32 EPOCH_SPEND_PREFIX_WORDS[2],
       BitVec.ofNat 32 EPOCH_SPEND_PREFIX_WORDS[3],
       sh[0], sh[1], sh[2], sh[3], sh[4], sh[5], sh[6], sh[7],
       0#32, 0#32, 0#32, 0#32]
  _root_.Blake3.chainingValue cv blk 0#64 48#32 (BitVec.ofNat 32 FLAGS_KEYED_SINGLE)

/-- **Soundness of `chipEpochSpendMsg`**: every call computes `D_MSG` with the hardcoded 16-byte
Epoch spend-authorization framing prefix. -/
theorem chipEpochSpendMsg_spec (inputs : InputsMsgBlock 8) :
    Spec (call chipEpochSpendMsg inputs) fun out env =>
      Wires.read env out = compressEpochSpendMsgWords (Wires.read env inputs) :=
  call_spec (I := InputsMsgBlock 8) (O := Vector (Value 32) 8)
    (program := compressEpochSpendMsg)
    (R := fun i o => o = compressEpochSpendMsgWords i)
    (fun (cv, sh) => Spec.mono (compressTrunc_spec 8 (by decide) cv _ _ _ _)
      fun out env h => by
        show wordsOf env out = compressEpochSpendMsgWords (wordsOf env cv, wordsOf env sh)
        rw [h, truncWords_8, wordsOf_vec16]
        repeat rw [wordOf_constant]
        simp only [compressEpochSpendMsgWords, getElem_wordsOf]) _ inputs

/-- Semantics of `chipHMsgX`. -/
def compressHMsgXWords (inputs : Wires.Meaning InputsHMsgX) : Vector (BitVec 32) 8 :=
  let (cv, blk) := inputs
  _root_.Blake3.chainingValue cv blk (BitVec.ofNat 64 T_H_MSG_X) 64#32
    (BitVec.ofNat 32 FLAGS_KEYED_SINGLE)

/-- **Soundness of `chipHMsgX`**: every call computes the 64-byte `H_MSG_X` compression. -/
theorem chipHMsgX_spec (inputs : InputsHMsgX) :
    Spec (call chipHMsgX inputs) fun out env =>
      Wires.read env out = compressHMsgXWords (Wires.read env inputs) :=
  call_spec (I := InputsHMsgX) (O := Vector (Value 32) 8) (program := compressHMsgX)
    (R := fun i o => o = compressHMsgXWords i)
    (fun (cv, blk) => Spec.mono (compressTrunc_spec 8 (by decide) cv blk _ _ _)
      fun out env h => by
        show wordsOf env out = compressHMsgXWords (wordsOf env cv, wordsOf env blk)
        rw [h]
        apply Vector.ext; intro k hk
        simp only [truncWords, compressHMsgXWords, Vector.getElem_ofFn, wordOf_constant]) _ inputs

/-- Semantics of `chipMsgBlock`. -/
def compressMsgBlockWords (n blockLen flags : Nat) (inputs : Wires.Meaning (InputsMsgBlock n)) :
    Vector (BitVec 32) 8 :=
  let (cv, msg) := inputs
  _root_.Blake3.chainingValue cv (padBlockWords msg) 0#64
    (BitVec.ofNat 32 blockLen) (BitVec.ofNat 32 flags)

/-- **Soundness of `chipMsgBlock`**: every call computes one chunk-0 `D_MSG` block. -/
theorem chipMsgBlock_spec (n blockLen flags : Nat) (inputs : InputsMsgBlock n) :
    Spec (call (chipMsgBlock n blockLen flags) inputs) fun out env =>
      Wires.read env out = compressMsgBlockWords n blockLen flags (Wires.read env inputs) :=
  call_spec (I := InputsMsgBlock n) (O := Vector (Value 32) 8)
    (program := compressMsgBlock n blockLen flags)
    (R := fun i o => o = compressMsgBlockWords n blockLen flags i)
    (fun (cv, msg) => Spec.mono (compressTrunc_spec 8 (by decide) cv (padBlock msg) _ _ _)
      fun out env h => by
        show wordsOf env out = compressMsgBlockWords n blockLen flags (wordsOf env cv, wordsOf env msg)
        rw [h, wordsOf_padBlock]
        apply Vector.ext; intro k hk
        simp only [truncWords, compressMsgBlockWords, Vector.getElem_ofFn, wordOf_constant]) _ inputs

/-- Semantics of `chipVK`. -/
def compressVKWords (shape4 : Nat) (inputs : Wires.Meaning InputsVK) : Vector (BitVec 32) 6 :=
  let p : Vector (BitVec 32) 8 := inputs.1
  let root : Vector (BitVec 32) 4 := inputs.2
  let blk : Vector (BitVec 32) 16 :=
    #v[BitVec.ofNat 32 VK_PREFIX_WORDS[0], BitVec.ofNat 32 VK_PREFIX_WORDS[1],
       BitVec.ofNat 32 VK_PREFIX_WORDS[2],
       p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7],
       root[0], root[1], root[2], root[3], BitVec.ofNat 32 shape4]
  truncWords 6 (by decide)
    (_root_.Blake3.chainingValue _root_.Blake3.IV blk 0#64 64#32
      (BitVec.ofNat 32 FLAGS_UNKEYED_SINGLE))

/-- **Soundness of `chipVK`**: every call computes the 24-byte unkeyed `H_VK` commitment. -/
theorem chipVK_spec (shape4 : Nat) (inputs : InputsVK) :
    Spec (call (chipVK shape4) inputs) fun out env =>
      Wires.read env out = compressVKWords shape4 (Wires.read env inputs) :=
  call_spec (I := InputsVK) (O := Vector (Value 32) 6) (program := compressVK shape4)
    (R := fun i o => o = compressVKWords shape4 i)
    (fun (p, root) => Spec.mono (compressTrunc_spec 6 (by decide) _ _ _ _ _)
      fun out env h => by
        show wordsOf env out = compressVKWords shape4 (wordsOf env p, wordsOf env root)
        rw [h, wordsOf_vec16]
        have hiv : wordsOf env (Vector.ofFn fun i : Fin 8 =>
            Value.constant 32 _root_.Blake3.IV[i].toNat) = _root_.Blake3.IV := by
          apply Vector.ext; intro i hi
          rw [getElem_wordsOf, Vector.getElem_ofFn, wordOf_constant, BitVec.ofNat_toNat,
            BitVec.setWidth_eq]
          rfl
        rw [hiv, wordOf_constant, wordOf_constant, wordOf_constant, wordOf_constant,
          wordOf_constant, wordOf_constant, wordOf_constant]
        simp only [compressVKWords, getElem_wordsOf]) _ inputs

/-- Soundness of `halfPairPreSum`: if `sum = g.a + g.b` and `sum' = h.a + h.b`, then
`halfPairPreSum` computes the exact same two half-`G` outputs as `halfPair`. -/
theorem halfPairPreSum_spec (g h : Mixed) (sum sum' m n : Value 32) {r₁ r₂ : Nat}
    (hr₁ : r₁ < 32) (hr₂ : r₂ < 32) :
    Spec (halfPairPreSum g h sum sum' m n r₁ r₂) fun r env =>
      (wordOf env sum = wordOf env g.a + wordOf env g.b → HalfOf env g m r₁ r₂ r.1) ∧
        (wordOf env sum' = wordOf env h.a + wordOf env h.b → HalfOf env h n r₁ r₂ r.2) := by
  unfold halfPairPreSum
  exact Spec.seq (wrappingAddXorOpt_spec sum m g.d) fun first =>
    Spec.seq (wrappingAddXorOpt_spec sum' n h.d) fun first' =>
      Spec.seq (wrappingAddXorOpt_spec g.c (first.2.rotateRight r₁) g.b) fun second =>
        Spec.seq (wrappingAddXorOpt_spec h.c (first'.2.rotateRight r₁) h.b) fun second' =>
          Spec.pure fun env e₂' e₂ e₁' e₁ =>
            ⟨fun es => halfOf_intro env g m sum first second hr₁ hr₂ es e₁ e₂,
              fun es' => halfOf_intro env h n sum' first' second' hr₁ hr₂ es' e₁' e₂'⟩

/-- Soundness of `quarterPairPreSum`: when `sum = st[p.a] + st[p.b]` and `sum' = st[p.a'] + st[p.b']`,
`quarterPairPreSum` matches two `Blake3.g` steps identically to `quarterPair`. -/
theorem quarterPairPreSum_spec (st : Vector (Value 32) 16) (p : PairStep)
    (m : Vector (Value 32) 16) (sum sum' : Value 32) :
    Spec (quarterPairPreSum st p m sum sum') fun r env =>
      wordOf env sum = wordOf env st[p.a] + wordOf env st[p.b] →
      wordOf env sum' = wordOf env st[p.a'] + wordOf env st[p.b'] →
      wordsOf env r =
        _root_.Blake3.g (_root_.Blake3.g (wordsOf env st) p.a p.b p.c p.d (wordOf env m[p.x])
          (wordOf env m[p.y])) p.a' p.b' p.c' p.d' (wordOf env m[p.x']) (wordOf env m[p.y']) := by
  unfold quarterPairPreSum
  refine Spec.seq (halfPairPreSum_spec ⟨st[p.a], st[p.b], st[p.c], st[p.d]⟩
      ⟨st[p.a'], st[p.b'], st[p.c'], st[p.d']⟩ sum sum' m[p.x] m[p.x'] (r₁ := 16) (r₂ := 12)
      (by decide) (by decide)) fun first =>
    Spec.seq (halfPairOpt_spec first.1 first.2 m[p.y] m[p.y'] (r₁ := 8) (r₂ := 7) (by decide)
      (by decide)) fun second => Spec.pure fun env e₂ e₁ hs hs' => ?_
  have inner := g_of_halves env (wordsOf env st) p.a p.b p.c p.d
    ⟨st[p.a], st[p.b], st[p.c], st[p.d]⟩ first.1 second.1 m[p.x] m[p.y]
    (getElem_wordsOf ..) (getElem_wordsOf ..) (getElem_wordsOf ..) (getElem_wordsOf ..)
    (e₁.1 hs) e₂.1
  have keep : ∀ i ∈ [p.a', p.b', p.c', p.d'],
      (_root_.Blake3.g (wordsOf env st) p.a p.b p.c p.d (wordOf env m[p.x])
        (wordOf env m[p.y]))[i] = wordOf env st[i] := fun i hi =>
    (getElem_g_of_ne _ _ _ _ _ _ _ i (p.apart i hi)).trans (getElem_wordsOf ..)
  rw [g_of_halves env _ p.a' p.b' p.c' p.d' ⟨st[p.a'], st[p.b'], st[p.c'], st[p.d']⟩ first.2
    second.2 m[p.x'] m[p.y'] (keep _ (by simp)) (keep _ (by simp)) (keep _ (by simp))
    (keep _ (by simp)) (e₁.2 hs') e₂.2, inner]
  simp only [wordsOf_set]

end Gadgets.Blincs
