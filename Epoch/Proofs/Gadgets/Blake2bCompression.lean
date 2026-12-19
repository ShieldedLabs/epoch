import Epoch.Gadgets.Blake2bCompression
import Epoch.Proofs.Arithmetization.Builder

/-!
# The BLAKE2b compression chip, proved

`compression_sound`: if the chip's constraints hold on committed vectors, its outputs are
BLAKE2b's compression function of its inputs.
-/

namespace Gadgets.Blake2b

open Arithmetization Arithmetization.Builder

/-- The words of a state of 16 vectors. -/
def words (F : BuildState) (v : Nat → Bits) (st : Vector (Vec 64) 16) : Vector (BitVec 64) 16 :=
  st.map (F.word v)

@[simp] theorem getElem_words (F : BuildState) (v : Nat → Bits) (st : Vector (Vec 64) 16)
    (i : Nat) (h : i < 16) : (words F v st)[i] = F.word v st[i] := by
  simp [words]

/-! ## `G` and the rounds -/

/-- Half of `G` computes `a + b + m`, `(d ⊕ a') ⋙ r₁`, `c + d'` and `(b ⊕ c') ⋙ r₂`. -/
theorem halfStep_spec (a b c d m : Vec 64) {r₁ r₂ : Nat} (hr₁ : r₁ < 64) (hr₂ : r₂ < 64) :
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
  have wd' : toWord 64 (F.val v d'.expr) =
      (toWord 64 (F.val v d.expr) ^^^ toWord 64 (F.val v a'.expr)).rotateRight r₁ := by
    rw [ed', toWord_rotateRight hr₁, ea'.2, ea'.1, BitVec.xor_comm]
  refine ⟨by rw [ea'.1, esum], wd', ec'.1, ?_⟩
  rw [eb', toWord_rotateRight hr₂, ec'.2, ec'.1, BitVec.xor_comm]

/-- `G` on the circuit's state is `G` on its words. -/
theorem mix_spec (st : Vector (Vec 64) 16) (a b c d : Fin 16) (mx my : Vec 64) :
    ChipSpec (mix st a b c d mx my)
      (fun r F v => words F v r =
        _root_.Blake2b.g (words F v st) a b c d (F.word v mx) (F.word v my)) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold mix
  refine ChipSpec.step (halfStep_spec st[a] st[b] st[c] st[d] mx (r₁ := 32) (r₂ := 24) (by decide)
    (by decide)) wf fun ⟨a₁, b₁, c₁, d₁⟩ s wf => ?_
  refine ChipSpec.step (halfStep_spec a₁ b₁ c₁ d₁ my (r₁ := 16) (r₂ := 63) (by decide)
    (by decide)) wf fun ⟨a₂, b₂, c₂, d₂⟩ s wf => ?_
  refine ChipSpec.done wf fun F v e₁ e₂ => ?_
  obtain ⟨e₁a, e₁d, e₁c, e₁b⟩ := e₁
  obtain ⟨e₂a, e₂d, e₂c, e₂b⟩ := e₂
  simp only [words, Fin.getElem_fin, Vector.map_set, _root_.Blake2b.g, Vector.getElem_map]
  rw [e₂b, e₂c, e₂d, e₂a, e₁b, e₁c, e₁d, e₁a]
  simp only [Fin.getElem_fin]

/-- A round on the circuit's state is a round on its words. -/
theorem applyRound_spec (st m : Vector (Vec 64) 16) :
    ChipSpec (applyRound st m)
      (fun r F v => words F v r = _root_.Blake2b.round (words F v st) (words F v m)) := by
  refine ChipSpec.mono (ChipSpec.foldlM (fun r F v => words F v r)
      (fun F v s (step : Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16) =>
        _root_.Blake2b.g s step.1 step.2.1 step.2.2.1 step.2.2.2.1
          (words F v m)[step.2.2.2.2.1] (words F v m)[step.2.2.2.2.2])
      (fun acc _ => ChipSpec.mono (mix_spec acc _ _ _ _ _ _)
        fun _ F v h => by simpa using h)
      roundSteps st) fun r F v h => ?_
  rw [h]
  rfl

/-- The scheduled message's words are the words in the round's order. -/
theorem words_scheduled (F : BuildState) (v : Nat → Bits) (m : Vector (Vec 64) 16) (r : Nat) :
    words F v (scheduled m r) = _root_.Blake2b.schedule (words F v m) r := by
  apply Vector.ext; intro i hi
  simp [words, scheduled, _root_.Blake2b.schedule, Vector.getElem_map, Vector.getElem_ofFn]

/-- `n` rounds on the circuit's state are `n` rounds on its words. -/
theorem applyRounds_spec (n : Nat) : ∀ (r : Nat) (st m : Vector (Vec 64) 16),
    ChipSpec (applyRounds n r st m)
      (fun out F v => words F v out =
        _root_.Blake2b.rounds n r (words F v st) (words F v m)) := by
  induction n with
  | zero => exact fun r st m => Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun _ _ => rfl
  | succ n ih =>
    intro r st m
    refine Logic.Spec.intro fun s wf _ => ?_
    rw [applyRounds]
    refine ChipSpec.step (applyRound_spec st (scheduled m r)) wf fun st' s wf => ?_
    refine ChipSpec.last (ih (r + 1) st' m) wf fun out F v e₁ e₂ => ?_
    rw [e₂, e₁, words_scheduled]
    rfl

/-! ## Inputs and constants -/

/-- The inputs are the chip's named inputs. -/
def Inputs.Named (inp : Inputs) (F : BuildState) (v : Nat → Bits) : Prop :=
  (∀ k : Fin 8, F.Input v ("chaining_value" ++ "_" ++ toString k.val) inp.cv[k]) ∧
  (∀ k : Fin 16, F.Input v ("block" ++ "_" ++ toString k.val) inp.block[k]) ∧
  F.Input v "counter" inp.counter ∧ F.Input v "final" inp.final

theorem readInputs_spec : ChipSpec readInputs (fun inp F v => inp.Named F v) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold readInputs
  refine ChipSpec.step (inputs_spec "chaining_value" 8 64) wf fun cv s wf => ?_
  refine ChipSpec.step (inputs_spec "block" 16 64) wf fun block s wf => ?_
  refine ChipSpec.step (input_spec "counter" 64) wf fun counter s wf => ?_
  refine ChipSpec.step (input_spec "final" 64) wf fun final s wf => ?_
  exact ChipSpec.done wf fun _ _ ecv eblock ecounter efinal => ⟨ecv, eblock, ecounter, efinal⟩

theorem ivConstants_spec :
    ChipSpec ivConstants (fun r F v => ∀ i : Fin 8, F.word v r[i] = _root_.Blake2b.IV[i]) :=
  ChipSpec.mono (ChipSpec.ofFnM fun i => constant_spec 64 _root_.Blake2b.IV[i].toNat)
    fun r F v h i => by
    show toWord 64 (F.val v r[i].expr) = _
    rw [h i, toWord_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The whole compression -/

/-- The words of the circuit's state before the rounds are BLAKE2b's. -/
theorem words_initialState (F : BuildState) (v : Nat → Bits) (cv iv : Vector (Vec 64) 8)
    (v12 v14 : Vec 64) (t f : BitVec 64)
    (hiv : ∀ i : Fin 8, F.word v iv[i] = _root_.Blake2b.IV[i])
    (h12 : F.word v v12 = _root_.Blake2b.IV[4] ^^^ t)
    (h14 : F.word v v14 = _root_.Blake2b.IV[6] ^^^ f) :
    words F v #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2],
        iv[3], v12, iv[5], v14, iv[7]] =
      _root_.Blake2b.initialState (Vector.ofFn fun k => F.word v cv[k]) t f := by
  have h0 : F.word v iv[0] = _root_.Blake2b.IV[0] := hiv 0
  have h1 : F.word v iv[1] = _root_.Blake2b.IV[1] := hiv 1
  have h2 : F.word v iv[2] = _root_.Blake2b.IV[2] := hiv 2
  have h3 : F.word v iv[3] = _root_.Blake2b.IV[3] := hiv 3
  have h5 : F.word v iv[5] = _root_.Blake2b.IV[5] := hiv 5
  have h7 : F.word v iv[7] = _root_.Blake2b.IV[7] := hiv 7
  simp only [words, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil,
    _root_.Blake2b.initialState, Vector.getElem_ofFn, Fin.getElem_fin, h0, h1, h2, h3, h5, h7,
    h12, h14]

theorem words_eq_ofFn (F : BuildState) (v : Nat → Bits) (st : Vector (Vec 64) 16) :
    words F v st = Vector.ofFn fun j => F.word v st[j] := by
  apply Vector.ext; intro j hj; simp

/-- Output `k` is word `k` of the next chaining value. -/
theorem outputWord_spec (cv : Vector (Vec 64) 8) (st : Vector (Vec 64) 16) (k : Fin 8) :
    ChipSpec (do
        let word ← xor (← xor cv[k] st[k]) st[k.val + 8]
        output (outputName k) word)
      (fun _ F v => ∃ x : Vec 64, F.Output v (outputName k) x ∧
        F.word v x = F.word v cv[k] ^^^ F.word v st[k] ^^^ F.word v st[k.val + 8]) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (xor_spec cv[k] st[k]) wf fun inner s wf => ?_
  refine ChipSpec.step (xor_spec inner st[k.val + 8]) wf fun word s wf => ?_
  refine ChipSpec.last (output_spec (outputName k) word) wf
    fun _ F v einner eword eout => ⟨word, eout, ?_⟩
  show toWord 64 (F.val v word.expr) = _
  rw [eword, toWord_xor, einner, toWord_xor]

/-- The outputs are the next chaining value's words. -/
theorem outputWords_spec (cv : Vector (Vec 64) 8) (st : Vector (Vec 64) 16) :
    ChipSpec (outputWords cv st)
      (fun _ F v => ∀ k : Fin 8, ∃ x : Vec 64, F.Output v (outputName k) x ∧
        F.word v x = F.word v cv[k] ^^^ F.word v st[k] ^^^ F.word v st[k.val + 8]) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold outputWords
  refine ChipSpec.step (ChipSpec.ofFnM fun k => outputWord_spec cv st k) wf fun _ s wf => ?_
  exact ChipSpec.done wf fun _ _ houts => houts

/-- **The compression, of its inputs**: the outputs are BLAKE2b's compression function of the
inputs' words. -/
theorem compression_spec (inp : Inputs) :
    ChipSpec (compression inp)
      (fun _ F v => ∀ k : Fin 8, ∃ x : Vec 64, F.Output v (outputName k) x ∧
        F.word v x = (_root_.Blake2b.compress (Vector.ofFn fun i => F.word v inp.cv[i])
          (Vector.ofFn fun j => F.word v inp.block[j]) (F.word v inp.counter)
          (F.word v inp.final))[k]) := by
  refine Logic.Spec.intro fun s wf _ => ?_
  unfold compression
  refine ChipSpec.step ivConstants_spec wf fun iv s wf => ?_
  refine ChipSpec.step (xor_spec iv[4] inp.counter) wf fun v12 s wf => ?_
  refine ChipSpec.step (xor_spec iv[6] inp.final) wf fun v14 s wf => ?_
  refine ChipSpec.step (applyRounds_spec 12 0 _ inp.block) wf fun st s wf => ?_
  refine ChipSpec.last (outputWords_spec inp.cv st) wf
    fun _ F v eiv e12 e14 erounds houts k => ?_
  obtain ⟨x, hout, hword⟩ := houts k
  refine ⟨x, hout, ?_⟩
  have h12 : F.word v v12 = _root_.Blake2b.IV[4] ^^^ F.word v inp.counter := by
    show toWord 64 (F.val v v12.expr) = _
    rw [e12, toWord_xor]
    exact congrArg (· ^^^ _) (eiv 4)
  have h14 : F.word v v14 = _root_.Blake2b.IV[6] ^^^ F.word v inp.final := by
    show toWord 64 (F.val v v14.expr) = _
    rw [e14, toWord_xor]
    exact congrArg (· ^^^ _) (eiv 6)
  dsimp only at erounds
  rw [words_initialState F v inp.cv iv v12 v14 _ _ eiv h12 h14,
    words_eq_ofFn F v inp.block] at erounds
  have e₁ := congrArg (fun st : Vector (BitVec 64) 16 => st[k.val]) erounds
  have e₂ := congrArg (fun st : Vector (BitVec 64) 16 => st[k.val + 8]) erounds
  rw [getElem_words] at e₁ e₂
  rw [hword]
  simp only [_root_.Blake2b.compress, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [e₁, e₂]
  rfl

/-- **The chip's program**: its inputs are named, and its outputs are the compression of
them. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ inp : Inputs, inp.Named F v ∧
      ∀ k : Fin 8, ∃ x : Vec 64, F.Output v (outputName k) x ∧
        F.word v x = (_root_.Blake2b.compress (Vector.ofFn fun i => F.word v inp.cv[i])
          (Vector.ofFn fun j => F.word v inp.block[j]) (F.word v inp.counter)
          (F.word v inp.final))[k]) := by
  unfold program
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step readInputs_spec wf fun inp s wf => ?_
  exact ChipSpec.last (compression_spec inp) wf fun _ _ _ hnamed houts => ⟨inp, hnamed, houts⟩

theorem compressionChip_sound : compressionChip.Sound = true := compressionTyped.sound.2.1

/-- **Soundness of the BLAKE2b compression chip.** If its constraints hold on committed vectors
`v`, its outputs are BLAKE2b's compression function of its chaining value, block, counter and
final block's mask. -/
theorem compression_sound (v : Nat → Bits) (h : compressionChip.Holds v) :
    (Vector.ofFn fun k : Fin 8 => toWord 64 (v (compressionChip.output (outputName k)))) =
      _root_.Blake2b.compress
        (Vector.ofFn fun k : Fin 8 =>
          toWord 64 (v (compressionChip.input ("chaining_value" ++ "_" ++ toString k.val))))
        (Vector.ofFn fun j : Fin 16 =>
          toWord 64 (v (compressionChip.input ("block" ++ "_" ++ toString j.val))))
        (toWord 64 (v (compressionChip.input "counter")))
        (toWord 64 (v (compressionChip.input "final"))) := by
  obtain ⟨-, F, hF, inp, ⟨hcv, hblock, hcounter, hfinal⟩, houts⟩ :=
    program_spec.holds_declared compressionChip_eq.symm compressionChip_sound v h
  have hsound := compressionChip_sound
  apply Vector.ext; intro k hk
  obtain ⟨x, hout, hword⟩ := houts ⟨k, hk⟩
  simp only [Vector.getElem_ofFn]
  rw [hout.word hF hsound, hword, BuildState.words_of_inputs hcv hF hsound,
    BuildState.words_of_inputs hblock hF hsound, hcounter.word hF hsound,
    hfinal.word hF hsound]
  rfl

/-! ## The specification on a known digest -/

/-- The block of the three-byte message `abc`. -/
def abcBlock : Vector (BitVec 64) 16 := #v[0x636261, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- **The specification gives BLAKE2b-512 of `abc`** (RFC 7693, appendix A): one compression of
the message's block, from the hash's first chaining value, as the final block of three bytes. -/
theorem compress_abc :
    _root_.Blake2b.compress _root_.Blake2b.initial512 abcBlock 3 0xffffffffffffffff =
      #v[0x0d4d1c983fa580ba, 0xe9f6129fb697276a, 0xb7c45a68142f214c, 0xd1a2ffdb6fbb124b,
         0x2d79ab2a39c5877d, 0x95cc3345ded552c2, 0x5a92f1dba88ad318, 0x239900d4ed8623b9] := by
  decide +kernel

end Gadgets.Blake2b
