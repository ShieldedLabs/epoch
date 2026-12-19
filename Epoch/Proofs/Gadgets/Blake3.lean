import Epoch.Gadgets.Blake3
import Epoch.Proofs.Arithmetization.Builder
import Epoch.Arithmetization.Layout
import Epoch.Proofs.Arithmetization.Log
import Epoch.Spec.Transaction.Tree
import Epoch.Proofs.Spec.Blake3

/-!
# Soundness of the BLAKE3 compression chip and its gadgets

If every constraint of `compressionChip` holds, its outputs are the BLAKE3 chaining value of its
inputs, with the block swapped as the swap bits say (`compression_sound`). Each part of the
builder program has a `ChipSpec`, proved by walking the part step by step.

In a circuit, a call of the chip outputs that chaining value of the values passed
(`compress_spec`), and the gadgets built of such calls compute what the specification does: a
hash of words (`hash_spec`), a keyed hash of a message's bytes, whose last word's unused bytes it
asserts are zero (`keyedHash_spec`), a Merkle node (`merkleNode_spec`) and a Merkle root
(`merkleRoot_spec`).
-/

namespace Gadgets.Blake3

open Arithmetization Arithmetization.Builder

/-- The words of a state of 16 vectors. -/
def words (F : BuildState) (v : Nat → Bits) (st : Vector (Vec 32) 16) : Vector (BitVec 32) 16 :=
  st.map (F.word v)

@[simp] theorem getElem_words (F : BuildState) (v : Nat → Bits) (st : Vector (Vec 32) 16)
    (i : Nat) (h : i < 16) : (words F v st)[i] = F.word v st[i] := by
  simp [words]

/-! ## `G` and the rounds -/

/-- Half of `G` computes `a + b + m`, `(d ⊕ a') ⋙ r₁`, `c + d'` and `(b ⊕ c') ⋙ r₂`. -/
theorem halfStep_spec (a b c d m : Vec 32) {r₁ r₂ : Nat} (hr₁ : r₁ < 32) (hr₂ : r₂ < 32) :
    ChipSpec (halfStep a b c d m r₁ r₂)
      (fun r F v =>
        F.word v r.1 = F.word v a + F.word v b + F.word v m ∧
        F.word v r.2.2.2 = (F.word v d ^^^ F.word v r.1).rotateRight r₁ ∧
        F.word v r.2.2.1 = F.word v c + F.word v r.2.2.2 ∧
        F.word v r.2.1 = (F.word v b ^^^ F.word v r.2.2.1).rotateRight r₂) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold halfStep
  refine ChipSpec.step (wrappingAdd_spec a b (by decide)) wf fun sum s wf => ?_
  refine ChipSpec.step (wrappingAddXor_spec sum m d (by decide)) wf fun ⟨a', mixed⟩ s wf => ?_
  refine ChipSpec.step (rotateRight_spec mixed r₁) wf fun d' s wf => ?_
  refine ChipSpec.step (wrappingAddXor_spec c d' b (by decide)) wf fun ⟨c', mixed'⟩ s wf => ?_
  refine ChipSpec.step (rotateRight_spec mixed' r₂) wf fun b' s wf => ?_
  refine ChipSpec.done wf fun F v esum ea' ed' ec' eb' => ?_
  simp only [BuildState.word] at esum ea' ec' ⊢
  have wd' : toWord 32 (F.val v d'.expr) =
      (toWord 32 (F.val v d.expr) ^^^ toWord 32 (F.val v a'.expr)).rotateRight r₁ := by
    rw [ed', toWord_rotateRight hr₁, ea'.2, ea'.1, BitVec.xor_comm]
  refine ⟨by rw [ea'.1, esum], wd', ec'.1, ?_⟩
  rw [eb', toWord_rotateRight hr₂, ec'.2, ec'.1, BitVec.xor_comm]

/-- `G` on the circuit's state is `G` on its words. -/
theorem quarterRound_spec (st : Vector (Vec 32) 16) (a b c d : Fin 16) (mx my : Vec 32) :
    ChipSpec (quarterRound st a b c d mx my)
      (fun r F v => words F v r =
        _root_.Blake3.g (words F v st) a b c d (F.word v mx) (F.word v my)) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold quarterRound
  refine ChipSpec.step (halfStep_spec st[a] st[b] st[c] st[d] mx (r₁ := 16) (r₂ := 12) (by decide)
    (by decide)) wf fun ⟨a₁, b₁, c₁, d₁⟩ s wf => ?_
  refine ChipSpec.step (halfStep_spec a₁ b₁ c₁ d₁ my (r₁ := 8) (r₂ := 7) (by decide) (by decide)) wf
    fun ⟨a₂, b₂, c₂, d₂⟩ s wf => ?_
  refine ChipSpec.done wf fun F v e₁ e₂ => ?_
  obtain ⟨e₁a, e₁d, e₁c, e₁b⟩ := e₁
  obtain ⟨e₂a, e₂d, e₂c, e₂b⟩ := e₂
  simp only [words, Fin.getElem_fin, Vector.map_set, _root_.Blake3.g, Vector.getElem_map]
  rw [e₂b, e₂c, e₂d, e₂a, e₁b, e₁c, e₁d, e₁a]
  simp only [Fin.getElem_fin]

/-- A round on the circuit's state is a round on its words. -/
theorem applyRound_spec (st m : Vector (Vec 32) 16) :
    ChipSpec (applyRound st m)
      (fun r F v => words F v r = _root_.Blake3.round (words F v st) (words F v m)) := by
  refine ChipSpec.mono (ChipSpec.foldlM (fun r F v => words F v r)
      (fun F v s (step : Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16) =>
        _root_.Blake3.g s step.1 step.2.1 step.2.2.1 step.2.2.2.1
          (words F v m)[step.2.2.2.2.1] (words F v m)[step.2.2.2.2.2])
      (fun acc _ => ChipSpec.mono (quarterRound_spec acc _ _ _ _ _ _)
        fun _ F v h => by simpa using h)
      roundSteps st) fun r F v h => ?_
  rw [h]
  rfl

/-- The permuted message's words are the permuted words. -/
theorem words_permute (F : BuildState) (v : Nat → Bits) (m : Vector (Vec 32) 16) :
    words F v (Vector.ofFn fun i => m[_root_.Blake3.MSG_PERMUTATION[i]]) =
      _root_.Blake3.permute (words F v m) := by
  apply Vector.ext; intro i hi
  simp [words, _root_.Blake3.permute, Vector.getElem_map, Vector.getElem_ofFn]

/-- `n` rounds on the circuit's state are `n` rounds on its words. -/
theorem applyRounds_spec (n : Nat) : ∀ st m : Vector (Vec 32) 16,
    ChipSpec (applyRounds n st m)
      (fun r F v => words F v r = _root_.Blake3.rounds n (words F v st) (words F v m)) := by
  induction n with
  | zero => exact fun st m => Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun _ _ => rfl
  | succ n ih =>
    intro st m
    refine Logic.Spec.intro fun s wf _ => ?_
    rw [applyRounds]
    refine ChipSpec.step (applyRound_spec st m) wf fun st' s wf => ?_
    refine ChipSpec.last (ih st' _) wf fun r F v e₁ e₂ => ?_
    rw [e₂, e₁, words_permute]
    rfl

/-! ## Swaps -/

/-- What `swapPair` computes on words: with `t = mask ∧ (x ⊕ y)`, words `i` and `j` become
`x ⊕ t` and `y ⊕ t`. -/
def maskedSwap (mask : BitVec 32) (w : Vector (BitVec 32) 16) (pair : Fin 16 × Fin 16) :
    Vector (BitVec 32) 16 :=
  let t := mask &&& (w[pair.1] ^^^ w[pair.2])
  (w.set pair.1 (w[pair.1] ^^^ t)).set pair.2 (w[pair.2] ^^^ t)

theorem xor_xor_cancel_left {w : Nat} (a b : BitVec w) : a ^^^ b ^^^ a = b := by
  rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- With a mask of all ones or all zeros, masked swaps are swaps or nothing. -/
theorem foldl_maskedSwap (b : Bool) (pairs : List (Fin 16 × Fin 16)) :
    ∀ w : Vector (BitVec 32) 16,
      pairs.foldl (maskedSwap (if b then BitVec.allOnes 32 else 0)) w = swapWords b pairs w := by
  induction pairs with
  | nil => intro w; rfl
  | cons p rest ih =>
    intro w
    simp only [List.foldl_cons, swapWords] at ih ⊢
    rw [ih]
    congr 1
    obtain ⟨i, j⟩ := p
    cases b
    · simp [maskedSwap]
    · apply Vector.ext; intro k hk
      simp only [maskedSwap, ↓reduceIte, BitVec.allOnes_and, Vector.getElem_set]
      repeat' split
      all_goals simp_all [← BitVec.xor_assoc, xor_xor_cancel_left]

theorem swapPair_spec (mask : Vec 32) (st : Vector (Vec 32) 16) (i j : Fin 16) :
    ChipSpec (swapPair mask st i j)
      (fun r F v => words F v r = maskedSwap (F.word v mask) (words F v st) (i, j)) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold swapPair
  refine ChipSpec.step (xor_spec st[i] st[j]) wf fun difference s wf => ?_
  refine ChipSpec.step (and_spec mask difference) wf fun t s wf => ?_
  refine ChipSpec.step (xor_spec st[i] t) wf fun x s wf => ?_
  refine ChipSpec.step (xor_spec st[j] t) wf fun y s wf => ?_
  refine ChipSpec.done wf fun F v edifference et ex ey => ?_
  have wt : F.word v t = F.word v mask &&& (F.word v st[i] ^^^ F.word v st[j]) := by
    show toWord 32 (F.val v t.expr) = _
    rw [toWord_congr (g := fun k => F.val v mask.expr k && F.val v difference.expr k) et,
      toWord_and, edifference, toWord_xor]
  simp only [words, Fin.getElem_fin, Vector.map_set, maskedSwap, Vector.getElem_map]
  show (((st.map (F.word v)).set i (toWord 32 (F.val v x.expr))).set j
    (toWord 32 (F.val v y.expr))) = _
  rw [ex, ey, toWord_xor, toWord_xor]
  simp only [BuildState.word, Fin.getElem_fin] at wt ⊢
  rw [wt]

theorem swapPairs_spec (mask : Vec 32) (pairs : List (Fin 16 × Fin 16))
    (st : Vector (Vec 32) 16) :
    ChipSpec (swapPairs mask pairs st)
      (fun r F v => words F v r = pairs.foldl (maskedSwap (F.word v mask)) (words F v st)) :=
  ChipSpec.foldlM (fun r F v => words F v r) (fun F v => maskedSwap (F.word v mask))
    (fun acc p => swapPair_spec mask acc p.1 p.2) pairs st

/-- `swapIf bit pairs` swaps each pair of words if `bit` is 1. -/
theorem swapIf_spec (bit : Vec 1) (pairs : List (Fin 16 × Fin 16)) (st : Vector (Vec 32) 16) :
    ChipSpec (swapIf bit pairs st)
      (fun r F v => words F v r = swapWords (F.val v bit.expr 0) pairs (words F v st)) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold swapIf
  refine ChipSpec.step (broadcast_spec bit 32) wf fun mask s wf => ?_
  refine ChipSpec.last (swapPairs_spec mask pairs st) wf fun r F v emask e => ?_
  rw [e, ← foldl_maskedSwap]
  congr 2
  show toWord 32 (F.val v mask.expr) = _
  rw [emask]
  cases F.val v bit.expr 0
  · exact BitVec.eq_of_getLsbD_eq fun i hi => by simp
  · exact BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [↓reduceIte]
      rw [getLsbD_toWord, BitVec.getLsbD_allOnes, Bool.and_true]

/-! ## Inputs and constants -/

/-- The inputs are the chip's named inputs. -/
def Inputs.Named (inp : Inputs) (F : BuildState) (v : Nat → Bits) : Prop :=
  (∀ k : Fin 8, F.Input v ("chaining_value" ++ "_" ++ toString k.val) inp.cv[k]) ∧
  (∀ k : Fin 16, F.Input v ("block" ++ "_" ++ toString k.val) inp.block[k]) ∧
  F.Input v "block_length" inp.blockLength ∧ F.Input v "flags" inp.flags ∧
  F.Input v "swap_wide" inp.swapWide ∧ F.Input v "swap_narrow" inp.swapNarrow

theorem readInputs_spec : ChipSpec readInputs (fun inp F v => inp.Named F v) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold readInputs
  refine ChipSpec.step (inputs_spec "chaining_value" 8 32) wf fun cv s wf => ?_
  refine ChipSpec.step (inputs_spec "block" 16 32) wf fun block s wf => ?_
  refine ChipSpec.step (input_spec "block_length" 32) wf fun blockLength s wf => ?_
  refine ChipSpec.step (input_spec "flags" 32) wf fun flags s wf => ?_
  refine ChipSpec.step (input_spec "swap_wide" 1) wf fun swapWide s wf => ?_
  refine ChipSpec.step (input_spec "swap_narrow" 1) wf fun swapNarrow s wf => ?_
  exact ChipSpec.done wf fun _ _ ecv eblock elength eflags ewide enarrow =>
    ⟨ecv, eblock, elength, eflags, ewide, enarrow⟩

theorem ivConstants_spec :
    ChipSpec ivConstants (fun r F v => ∀ i : Fin 8, F.word v r[i] = _root_.Blake3.IV[i]) :=
  ChipSpec.mono (ChipSpec.ofFnM fun i => constant_spec 32 _root_.Blake3.IV[i].toNat)
    fun r F v h i => by
    show toWord 32 (F.val v r[i].expr) = _
    rw [h i, toWord_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The whole compression -/

/-- The words of the circuit's initial state are BLAKE3's. -/
theorem words_initialState (F : BuildState) (v : Nat → Bits) (cv iv : Vector (Vec 32) 8)
    (counter len flags : Vec 32) (hiv : ∀ i : Fin 8, F.word v iv[i] = _root_.Blake3.IV[i])
    (hcounter : F.word v counter = 0) :
    words F v #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2], iv[3],
        counter, counter, len, flags] =
      _root_.Blake3.initialState (Vector.ofFn fun k => F.word v cv[k]) 0 (F.word v len)
        (F.word v flags) := by
  have h0 : F.word v iv[0] = _root_.Blake3.IV[0] := hiv 0
  have h1 : F.word v iv[1] = _root_.Blake3.IV[1] := hiv 1
  have h2 : F.word v iv[2] = _root_.Blake3.IV[2] := hiv 2
  have h3 : F.word v iv[3] = _root_.Blake3.IV[3] := hiv 3
  have e₀ : (0 : BitVec 64).extractLsb' 0 32 = 0 := by decide
  have e₁ : (0 : BitVec 64).extractLsb' 32 32 = 0 := by decide
  simp only [words, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil,
    _root_.Blake3.initialState, Vector.getElem_ofFn, Fin.getElem_fin, h0, h1, h2, h3, hcounter,
    e₀, e₁]

theorem words_eq_ofFn (F : BuildState) (v : Nat → Bits) (st : Vector (Vec 32) 16) :
    words F v st = Vector.ofFn fun j => F.word v st[j] := by
  apply Vector.ext; intro j hj; simp

/-- The state after the rounds is BLAKE3's, from the named inputs with the block swapped. -/
theorem compressionState_spec :
    ChipSpec compressionState
      (fun r F v => ∃ inp : Inputs, inp.Named F v ∧
        words F v r = _root_.Blake3.rounds 7
          (_root_.Blake3.initialState (Vector.ofFn fun k => F.word v inp.cv[k]) 0
            (F.word v inp.blockLength) (F.word v inp.flags))
          (swapBlock (F.val v inp.swapNarrow.expr 0) (F.val v inp.swapWide.expr 0)
            (Vector.ofFn fun j => F.word v inp.block[j]))) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold compressionState
  refine ChipSpec.step readInputs_spec wf fun inp s wf => ?_
  refine ChipSpec.step (swapIf_spec inp.swapNarrow narrowPairs inp.block) wf fun block₁ s wf => ?_
  refine ChipSpec.step (swapIf_spec inp.swapWide widePairs block₁) wf fun block₂ s wf => ?_
  refine ChipSpec.step ivConstants_spec wf fun iv s wf => ?_
  refine ChipSpec.step (constant_spec 32 0) wf fun counter s wf => ?_
  refine ChipSpec.last (applyRounds_spec 7 _ block₂) wf
    fun r F v enamed eblock₁ eblock₂ eiv ecounter erounds => ⟨inp, enamed, ?_⟩
  have wcounter : F.word v counter = 0 := by
    show toWord 32 (F.val v counter.expr) = _
    rw [ecounter, toWord_ofNat]; rfl
  rw [erounds, words_initialState F v inp.cv iv counter inp.blockLength inp.flags eiv wcounter,
    eblock₂, eblock₁, swapBlock, words_eq_ofFn]

/-- Output `k` is word `k` of the chaining value of the state, `state[k] ⊕ state[k + 8]`. -/
theorem outputWord_spec (st : Vector (Vec 32) 16) (k : Fin 8) :
    ChipSpec (do let word ← xor st[k] st[k.val + 8]; output (outputName k) word)
      (fun _ F v => ∃ x : Vec 32, F.Output v (outputName k) x ∧
        F.word v x = F.word v st[k] ^^^ F.word v st[k.val + 8]) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (xor_spec st[k] st[k.val + 8]) wf fun word s wf => ?_
  refine ChipSpec.last (output_spec (outputName k) word) wf fun _ F v eword eout => ⟨word, eout, ?_⟩
  show toWord 32 (F.val v word.expr) = _
  rw [eword, toWord_xor]

/-- The outputs are the chaining value words of the state. -/
theorem outputWords_spec (st : Vector (Vec 32) 16) :
    ChipSpec (outputWords st)
      (fun _ F v => ∀ k : Fin 8, ∃ x : Vec 32, F.Output v (outputName k) x ∧
        F.word v x = F.word v st[k] ^^^ F.word v st[k.val + 8]) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold outputWords
  refine ChipSpec.step (ChipSpec.ofFnM fun k => outputWord_spec st k) wf fun _ s wf => ?_
  exact ChipSpec.done wf fun _ _ houts => houts

theorem compressionProgram_spec :
    ChipSpec compressionProgram
      (fun _ F v => ∃ st : Vector (Vec 32) 16, ∃ inp : Inputs, inp.Named F v ∧
        words F v st = _root_.Blake3.rounds 7
          (_root_.Blake3.initialState (Vector.ofFn fun k => F.word v inp.cv[k]) 0
            (F.word v inp.blockLength) (F.word v inp.flags))
          (swapBlock (F.val v inp.swapNarrow.expr 0) (F.val v inp.swapWide.expr 0)
            (Vector.ofFn fun j => F.word v inp.block[j])) ∧
        ∀ k : Fin 8, ∃ x : Vec 32, F.Output v (outputName k) x ∧
          F.word v x = F.word v st[k] ^^^ F.word v st[k.val + 8]) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold compressionProgram
  refine ChipSpec.step compressionState_spec wf fun st s wf => ?_
  exact ChipSpec.last (outputWords_spec st) wf
    fun _ _ _ ⟨inp, hnamed, hrounds⟩ houts => ⟨st, inp, hnamed, hrounds, houts⟩

/-- The chip is well formed (one linear pass over its expressions, and its names are distinct):
`compression`'s kernel check. -/
theorem compressionChip_sound : compressionChip.Sound = true := compression.sound.2.1

/-- **Soundness of the compression chip.** If its constraints hold, its outputs are the BLAKE3
chaining value of its inputs: the chaining value, the block swapped as the narrow and wide swap
bits say, the block length and the flags, with counter zero. -/
theorem compression_sound (v : Nat → Bits) (h : compressionChip.Holds v) :
    (Vector.ofFn fun k => toWord 32 (v (outputId k))) =
      _root_.Blake3.chainingValue (Vector.ofFn fun k => toWord 32 (v (cvId k)))
        (swapBlock (v swapNarrowId 0) (v swapWideId 0)
          (Vector.ofFn fun j => toWord 32 (v (blockId j))))
        0 (toWord 32 (v blockLengthId)) (toWord 32 (v flagsId)) := by
  obtain ⟨-, F, hF, st, inp, ⟨hcv, hblock, hlen, hflags, hwide, hnarrow⟩, hrounds, houts⟩ :=
    compressionProgram_spec.holds compressionChip_eq.symm compressionChip_sound v h
  have hsound := compressionChip_sound
  -- The inputs are the chip's.
  rw [BuildState.words_of_inputs hcv hF hsound, BuildState.words_of_inputs hblock hF hsound,
    hlen.word hF hsound, hflags.word hF hsound, hwide.bit hF hsound,
    hnarrow.bit hF hsound] at hrounds
  -- The outputs are the chip's, the chaining value of the state.
  apply Vector.ext; intro k hk
  obtain ⟨x, hout, hword⟩ := houts ⟨k, hk⟩
  simp only [Vector.getElem_ofFn]
  rw [outputId, hout.word hF hsound, hword]
  have e₁ := congrArg (·[k]) hrounds
  have e₂ := congrArg (·[k + 8]) hrounds
  simp only [getElem_words] at e₁ e₂
  simp only [Fin.getElem_fin]
  rw [e₁, e₂]
  simp [_root_.Blake3.chainingValue, _root_.Blake3.compress, cvId, blockId, blockLengthId,
    flagsId, swapWideId, swapNarrowId]

/-! ## Swapped words -/

theorem swapWords_false (pairs : List (Fin 16 × Fin 16)) (w : Vector (BitVec 32) 16) :
    swapWords false pairs w = w := by
  induction pairs generalizing w with
  | nil => rfl
  | cons p rest ih => simpa [swapWords] using ih w

/-- Exchanging `i` and `j`. -/
def transpose (i j k : Fin 16) : Fin 16 := if k = j then i else if k = i then j else k

/-- Where word `k` of the swapped words comes from. -/
def swapSource : List (Fin 16 × Fin 16) → Fin 16 → Fin 16
  | [] => id
  | (i, j) :: rest => fun k => transpose i j (swapSource rest k)

/-- Word `k` of the swapped words is word `swapSource pairs k` of the words. -/
theorem getElem_swapWords_true (pairs : List (Fin 16 × Fin 16)) :
    ∀ (w : Vector (BitVec 32) 16) (k : Fin 16),
      (swapWords true pairs w)[k] = w[swapSource pairs k] := by
  induction pairs with
  | nil => intro w k; rfl
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    intro w k
    have := ih ((w.set i w[j]).set j w[i]) k
    simp only [swapWords, List.foldl_cons, ↓reduceIte] at this ⊢
    rw [this]
    simp only [swapSource, transpose, Fin.getElem_fin, Vector.getElem_set]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | simp_all [Fin.ext_iff]

/-- The wide swap exchanges the two halves. -/
theorem swapWords_wide (w : Vector (BitVec 32) 16) :
    swapWords true widePairs w = Vector.ofFn fun j => w[(j.val + 8) % 16] := by
  have hsrc : ∀ j : Fin 16, (swapSource widePairs j).val = (j.val + 8) % 16 := by decide
  apply Vector.ext; intro j hj
  rw [show (swapWords true widePairs w)[j] = (swapWords true widePairs w)[(⟨j, hj⟩ : Fin 16)]
    from rfl, getElem_swapWords_true]
  simp [Fin.getElem_fin, hsrc]

theorem getD_halves (x y : Vector (BitVec 32) 8) {j : Nat} (hj : j < 16) :
    (x.toList ++ y.toList).getD j 0 = if h : j < 8 then x[j] else y[j - 8]'(by omega) := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left (by simpa using h)]; simp [h]
  · rename_i h
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show j - 8 < 8 from by omega]

/-- The block of two digests, with the narrow bit 0, swaps its halves exactly when `b`. -/
theorem swapBlock_halves (b : Bool) (x y : Vector (BitVec 32) 8) :
    swapBlock false b
        (Vector.ofFn fun j : Fin 16 => if h : j.val < 8 then x[j.val] else y[j.val - 8]) =
      _root_.Blake3.block ((if b then y else x).toList ++ (if b then x else y).toList) := by
  simp only [swapBlock, swapWords_false]
  apply Vector.ext; intro j hj
  simp only [_root_.Blake3.block, Vector.getElem_ofFn]
  cases b
  · simp only [swapWords_false, Vector.getElem_ofFn, Bool.false_eq_true, ↓reduceIte,
      getD_halves x y hj]
  · simp only [swapWords_wide, Vector.getElem_ofFn, ↓reduceIte, getD_halves y x hj]
    by_cases h : j < 8
    · have e : (j + 8) % 16 = j + 8 := by omega
      simp [h, e, show ¬ (j + 8 < 8) from by omega]
    · have e : (j + 8) % 16 = j - 8 := by omega
      simp [h, e, show j - 8 < 8 from by omega]

/-! ## Merkle nodes -/

/-- The node above `left` and `right` under `key`: the keyed hash of the 64 bytes. -/
def keyedNode (key left right : Vector (BitVec 32) 8) : Vector (BitVec 32) 8 :=
  _root_.Blake3.hashWords key _root_.Blake3.KEYED_HASH (left.toList ++ right.toList) 64

/-! ## In a circuit -/

/-- **One compression, in a circuit.** It outputs the chaining value of the words passed: the
chaining value, the block swapped by the swap bits, the block length and the flags. -/
theorem compress_spec (cv : Vector (Value 32) 8)
    (block : Vector (Value 32) 16) (bl fl : Value 32) (swap : Swap) :
    Spec (compress cv block bl fl swap) (fun r env => wordsOf env r =
        _root_.Blake3.chainingValue (wordsOf env cv)
          (swapBlock (swap.values.2.term.eval env 0)
            (swap.values.1.term.eval env 0) (wordsOf env block))
          0 (wordOf env bl) (wordOf env fl)) := by
  unfold compress
  refine Spec.seq (callTyped_spec compression _) fun outs => Spec.pure
    fun env ⟨k, houts, hholds, hcv, hblock, hbl, hfl, hwide, hnarrow, _⟩ => ?_
  rw [houts]
  dsimp only [compression, compressionInterface, Values.of]
  rw [wordsOf_outputs, wordsOf_of_inputs hcv, wordsOf_of_inputs hblock, wordOf_of_input hbl,
    wordOf_of_input hfl, bit_of_input hwide, bit_of_input hnarrow]
  exact compression_sound (fun id => env (.call k id)) hholds

/-! ## Hashing, in a circuit -/

/-- A block of the message's values holds the specification's block of its words. -/
theorem wordsOf_blockValues (env : Env) (message : List (Value 32))
    (index : Nat) :
    wordsOf env (blockValues message index) =
      _root_.Blake3.block ((message.map (wordOf env)).drop (16 * index)) := by
  apply Vector.ext; intro j hj
  have hl : (blockValues message index)[j] =
      (message[index * 16 + j]?).getD (Value.constant 32 0) := by
    simp only [blockValues, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_take,
      hj, ↓reduceIte, List.getElem?_drop]
  have hr : (_root_.Blake3.block ((message.map (wordOf env)).drop (16 * index)))[j] =
      ((message[index * 16 + j]?).map (wordOf env)).getD 0 := by
    simp only [_root_.Blake3.block, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_drop, List.getElem?_map, Nat.mul_comm 16 index]
  simp only [wordsOf, Vector.getElem_ofFn, Fin.getElem_fin, hl, hr]
  cases message[index * 16 + j]? <;> simp [wordOf_constant]

theorem block_swapFirst (narrow wide : Bool) (words : List (BitVec 32)) :
    _root_.Blake3.block (swapFirst narrow wide words) =
      swapBlock narrow wide (_root_.Blake3.block words) := by
  apply Vector.ext; intro j hj
  simp [swapFirst, _root_.Blake3.block, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show j < (swapBlock narrow wide _).toList.length by simpa using hj),
    hj]

theorem drop_swapFirst (narrow wide : Bool) (words : List (BitVec 32)) (i : Nat) :
    (swapFirst narrow wide words).drop (16 * (i + 1)) = words.drop (16 * (i + 1)) := by
  rw [swapFirst, List.drop_append, List.drop_eq_nil_of_le (by simp; omega),
    List.nil_append, List.drop_drop]
  simp only [Vector.length_toList]
  congr 1
  omega

/-- **One block of a hash.** Compressing block `index` of a message of `length` bytes, at most
one chunk, is the specification's compression of that block: of the message's words with the
first block swapped as `swap` says. -/
theorem hashBlock_spec (message : List (Value 32))
    (length : Nat) (swap : Swap) (cv : Vector (Value 32) 8) (index : Nat) :
    Spec (hashBlock message length (max 1 ((length + 63) / 64)) swap cv index)
      (fun r env => wordsOf env r =
        _root_.Blake3.chunkStep _root_.Blake3.KEYED_HASH _root_.Blake3.ROOT 0
          (swapFirst (swap.values.2.term.eval env 0) (swap.values.1.term.eval env 0)
            (message.map (wordOf env))) length true (wordsOf env cv) index) := by
  unfold hashBlock
  refine (compress_spec _ _ _ _ _).mono fun r env h => ?_
  have hlen : blockLength length (max 1 ((length + 63) / 64)) index =
      if index + 1 = _root_.Blake3.blockCount length then length - 64 * index else 64 := by
    simp only [blockLength, _root_.Blake3.blockCount, Nat.mul_comm index 64]
  have hflags : BitVec.ofNat 32 (blockFlags index (max 1 ((length + 63) / 64))) =
      (_root_.Blake3.KEYED_HASH ||| (if (true && index == 0) then _root_.Blake3.CHUNK_START
        else 0) ||| (if index + 1 = _root_.Blake3.blockCount length then
          _root_.Blake3.CHUNK_END ||| _root_.Blake3.ROOT else 0)) := by
    simp [blockFlags, _root_.Blake3.blockCount]
  rw [h, wordOf_constant, wordOf_constant, _root_.Blake3.chunkStep, hlen, hflags,
    wordsOf_blockValues]
  cases index with
  | zero => simp [block_swapFirst]
  | succ i =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Swap.values, eval_constant, Nat.zero_testBit,
      Bool.and_false, drop_swapFirst, swapBlock, swapWords_false]

/-- **A hash.** Hashing a message of at most one chunk outputs BLAKE3's keyed hash of its words,
with the first block swapped as `swap` says. -/
theorem hash_spec (key : Vector (Value 32) 8)
    (message : List (Value 32)) (length : Nat) (swap : Swap) (h₁ : length ≤ 1024) :
    Spec (hash key message length swap h₁) (fun r env => wordsOf env r =
        _root_.Blake3.hashWords (wordsOf env key) _root_.Blake3.KEYED_HASH
          (swapFirst (swap.values.2.term.eval env 0) (swap.values.1.term.eval env 0)
            (message.map (wordOf env))) length) := by
  unfold hash
  refine (Spec.foldlM (fun r env => wordsOf env r)
    (fun env cv index => _root_.Blake3.chunkStep _root_.Blake3.KEYED_HASH _root_.Blake3.ROOT 0
      (swapFirst (swap.values.2.term.eval env 0) (swap.values.1.term.eval env 0)
        (message.map (wordOf env))) length true cv index)
    (fun cv i => hashBlock_spec message length swap cv i) _ key).mono fun r env h => ?_
  rw [h, _root_.Blake3.hashWords_eq_foldl _ _ _ _ h₁]

/-- With no swap, a hash's message is its words. -/
theorem hashWords_swapFirst_false (key : Vector (BitVec 32) 8) (words : List (BitVec 32))
    (length : Nat) (h₁ : length ≤ 1024) :
    _root_.Blake3.hashWords key _root_.Blake3.KEYED_HASH (swapFirst false false words) length =
      _root_.Blake3.hashWords key _root_.Blake3.KEYED_HASH words length := by
  have hstep : _root_.Blake3.chunkStep _root_.Blake3.KEYED_HASH _root_.Blake3.ROOT 0
      (swapFirst false false words) length true =
      _root_.Blake3.chunkStep _root_.Blake3.KEYED_HASH _root_.Blake3.ROOT 0 words length true := by
    funext cv i
    cases i with
    | zero =>
      simp only [_root_.Blake3.chunkStep, Nat.mul_zero, List.drop_zero, block_swapFirst,
        swapBlock, swapWords_false]
    | succ i => simp only [_root_.Blake3.chunkStep, drop_swapFirst]
  rw [_root_.Blake3.hashWords_eq_foldl _ _ _ _ h₁,
    _root_.Blake3.hashWords_eq_foldl _ _ _ _ h₁, hstep]

/-- **A keyed hash.** Hashing a message of `length` bytes, at most 1024, held as one word per 4
bytes, outputs BLAKE3 `keyed_hash` of its first `length` bytes, under the key's bytes. -/
theorem keyedHash_spec (key : Vector (Value 32) 8) (message : List (Value 32)) (length : Nat)
    (h₁ : length ≤ 1024) (hlen : message.length = (length + 3) / 4) :
    Spec (keyedHash key message length h₁) fun r env =>
      _root_.Blake3.digest (wordsOf env r) =
        _root_.Blake3.keyedHash (_root_.Blake3.digest (wordsOf env key))
          (((message.map (wordOf env)).flatMap _root_.Blake3.bytesOfWord).take length) := by
  -- The keyed hash of the bytes, from the hash of the words and the unused bytes' zeros.
  have bytes : ∀ (env : Env) (r : Vector (Value 32) 8),
      wordsOf env r = _root_.Blake3.hashWords (wordsOf env key) _root_.Blake3.KEYED_HASH
        (message.map (wordOf env)) length →
      (length % 4 ≠ 0 → ∀ i, 8 * (length % 4) ≤ i → i < 32 →
        (message.getD (length / 4) default).term.eval env i = false) →
      _root_.Blake3.digest (wordsOf env r) =
        _root_.Blake3.keyedHash (_root_.Blake3.digest (wordsOf env key))
          (((message.map (wordOf env)).flatMap _root_.Blake3.bytesOfWord).take length) := by
    intro env r hr hz
    have hlen' : (message.map (wordOf env)).length = (length + 3) / 4 := by simp [hlen]
    rw [hr, _root_.Blake3.keyedHash, _root_.Blake3.keyWords_digest,
      _root_.Blake3.wordsOfBytes_take_flatMap _ _ hlen' ?_,
      _root_.Blake3.length_take_flatMap_bytesOfWord _ hlen']
    intro hu i h₁ h₂
    have hin : length / 4 < message.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hin]
    simp only [Option.map_some, Option.getD_some, getLsbD_toWord, h₂, decide_true,
      Bool.true_and]
    have := hz hu i h₁ h₂
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin, Option.getD_some] at this
  -- The hash's words, with no swap.
  have hnone : ∀ env : Env,
      swapFirst (Swap.none.values.2.term.eval env 0) (Swap.none.values.1.term.eval env 0)
        (message.map (wordOf env)) = swapFirst false false (message.map (wordOf env)) := by
    intro env; simp [Swap.values, eval_constant]
  unfold keyedHash
  refine Spec.seq (hash_spec key message length .none h₁) fun r => ?_
  by_cases hu : length % 4 = 0
  · simp only [hu, ne_eq, not_true_eq_false, ↓reduceIte]
    refine Spec.pure fun env hr => ?_
    rw [hnone, hashWords_swapFirst_false _ _ _ h₁] at hr
    exact bytes env r hr fun h => absurd hu h
  · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte]
    refine Spec.seq (assertValueZero_spec _) fun _ => Spec.pure fun env hz hr => ?_
    rw [hnone, hashWords_swapFirst_false _ _ _ h₁] at hr
    refine bytes env r hr fun _ i h₁ h₂ => ?_
    have := hz (i - 8 * (length % 4)) (by omega)
    rwa [eval_slice, show 8 * (length % 4) + (i - 8 * (length % 4)) = i by omega,
      decide_eq_true (show i - 8 * (length % 4) < 32 - 8 * (length % 4) by omega),
      Bool.true_and] at this

theorem toList_block {words : List (BitVec 32)} (h : words.length = 16) :
    (_root_.Blake3.block words).toList = words := by
  apply List.ext_getElem (by simp [h]); intro j h₁ h₂
  simp [_root_.Blake3.block, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

theorem block_halves (x y : Vector (BitVec 32) 8) :
    _root_.Blake3.block (x.toList ++ y.toList) =
      Vector.ofFn fun j : Fin 16 => if h : j.val < 8 then x[j.val] else y[j.val - 8] := by
  apply Vector.ext; intro j hj
  simp only [_root_.Blake3.block, Vector.getElem_ofFn, getD_halves x y hj]

/-- The two children of a node, first block swapped by the wide bit `b`: in the order `b` says. -/
theorem swapFirst_halves (b : Bool) (x y : Vector (BitVec 32) 8) :
    swapFirst false b (x.toList ++ y.toList) =
      (if b then y else x).toList ++ (if b then x else y).toList := by
  rw [swapFirst, block_halves, swapBlock_halves, toList_block (by cases b <;> simp),
    List.drop_eq_nil_of_le (by simp), List.append_nil]

/-- **A Merkle node.** Its words are the node above the child's and the sibling's, in the order
the bit says. -/
theorem merkleNode_spec
    (key child sibling : Vector (Value 32) 8) (bit : Value 1) :
    Spec (merkleNode key child sibling bit) (fun r env => wordsOf env r =
        if bit.term.eval env 0 then
          keyedNode (wordsOf env key) (wordsOf env sibling)
            (wordsOf env child)
        else
          keyedNode (wordsOf env key) (wordsOf env child)
            (wordsOf env sibling)) := by
  unfold merkleNode
  refine composite_spec ((hash_spec key _ 64 (.wide bit) (by decide)).mono fun r env h => ?_)
  have hchildren : (child.toList ++ sibling.toList).map (wordOf env) =
      (wordsOf env child).toList ++ (wordsOf env sibling).toList := by
    rw [List.map_append]
    congr 1 <;> apply List.ext_getElem (by simp) <;> intro j h₁ h₂ <;> simp [wordsOf]
  rw [h, hchildren]
  simp only [Swap.values, eval_constant, Nat.zero_testBit, Bool.and_false, swapFirst_halves]
  cases bit.term.eval env 0 <;> rfl

/-- One layer of a Merkle root over words: the node above `node` and the sibling, in the order
the bit says. -/
def layerStep (node : Vector (BitVec 32) 8)
    (layer : Vector (BitVec 32) 8 × Vector (BitVec 32) 8 × Bool) : Vector (BitVec 32) 8 :=
  if layer.2.2 then keyedNode layer.1 layer.2.1 node else keyedNode layer.1 node layer.2.1

/-- A node's bytes are BLAKE3 `keyed_hash` of its children's bytes, under the key's. -/
theorem digest_keyedNode (key : Vector _root_.Blake3.Byte 32) (left right : Vector (BitVec 32) 8) :
    _root_.Blake3.digest (keyedNode (_root_.Blake3.keyWords key) left right) =
      _root_.Blake3.keyedHash key
        ((_root_.Blake3.digest left).toList ++ (_root_.Blake3.digest right).toList) := by
  rw [_root_.Blake3.toList_digest, _root_.Blake3.toList_digest, ← List.flatMap_append,
    _root_.Blake3.keyedHash_flatMap]
  simp [keyedNode]

/-- The tree's layers from height `l`, each a key, sibling and bit, hash `x` to the Merkle root
from there, in bytes, if each key is its layer's and each bit is its position's. -/
theorem foldl_layers (pos : Nat) :
    ∀ (layers : List (Vector (BitVec 32) 8 × Vector (BitVec 32) 8 × Bool)) (l : Nat)
      (x : Vector (BitVec 32) 8),
      (∀ i (h : i < layers.length),
        layers[i].1 = _root_.Blake3.keyWords
          (Transaction.domainKey (Transaction.nodeDomain (l + i))) ∧
        layers[i].2.2 = pos.testBit (l + i)) →
      _root_.Blake3.digest (layers.foldl layerStep x) =
        Transaction.merkleRootFrom l (_root_.Blake3.digest x) pos
          (layers.map fun layer => _root_.Blake3.digest layer.2.1)
  | [], _, _, _ => rfl
  | (key, sibling, bit) :: rest, l, x, h => by
    obtain ⟨hk, hb⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hk hb
    subst hk hb
    rw [List.foldl_cons, List.map_cons, Transaction.merkleRootFrom, foldl_layers pos rest (l + 1)]
    · cases pos.testBit l <;> simp [layerStep, digest_keyedNode, Transaction.nodeHash]
    · intro i hi
      have := h (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- A domain key's words are its key words. -/
theorem wordsOf_domainKeyValues (env : Env) (name : String) :
    wordsOf env (domainKeyValues name) =
      _root_.Blake3.keyWords (_root_.Transaction.domainKey name) := by
  apply Vector.ext; intro i hi
  simp [wordsOf, domainKeyValues, wordOf_constant]

/-- **A Merkle root.** Its bytes are the transaction statement's Merkle root above the leaf's
bytes, with the siblings' bytes as the path, if each layer's key is the words of the domain key
of its height and each bit is its position's bit of `pos`. -/
theorem merkleRoot_spec {n : Nat}
    (keys : Vector (Vector (Value 32) 8) n) (leaf : Vector (Value 32) 8)
    (path : Vector (Vector (Value 32) 8 × Value 1) n) :
    Spec (merkleRoot keys leaf path) (fun r env => ∀ pos : Nat, (∀ l (h : l < n),
          wordsOf env keys[l] =
            _root_.Blake3.keyWords (Transaction.domainKey (Transaction.nodeDomain l)) ∧
          pos.testBit l = path[l].2.term.eval env 0) →
        _root_.Blake3.digest (wordsOf env r) =
          Transaction.merkleRoot (_root_.Blake3.digest (wordsOf env leaf)) pos
            (path.toList.map fun layer => _root_.Blake3.digest (wordsOf env layer.1))) := by
  -- Each layer, as words.
  let words (env : Env)
      (layer : Vector (Value 32) 8 × Vector (Value 32) 8 × Value 1) :=
    (wordsOf env layer.1, wordsOf env layer.2.1, layer.2.2.term.eval env 0)
  unfold merkleRoot
  refine composite_spec ((Spec.foldlM (fun r env => wordsOf env r)
    (fun env node layer => layerStep node (words env layer))
    (fun node _ => merkleNode_spec _ node _ _) _ leaf).mono fun r env h pos hlayers => ?_)
  rw [h, ← List.foldl_map (f := words env), Transaction.merkleRoot, foldl_layers pos _ 0]
  · congr 1
    apply List.ext_getElem (by simp)
    intro l h₁ h₂
    simp [words]
  · intro i hi
    simp only [List.length_map, List.length_zip, Vector.length_toList, Nat.min_self] at hi
    obtain ⟨hk, hb⟩ := hlayers i hi
    simp [words, hk, hb]

end Gadgets.Blake3
