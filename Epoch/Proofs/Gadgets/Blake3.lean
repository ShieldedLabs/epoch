import Epoch.Gadgets.Blake3
import Epoch.Proofs.Arithmetization.Builder
import Epoch.Arithmetization.Layout

/-!
# Soundness of the BLAKE3 compression chip

If every constraint of `compressionChip` holds, its outputs are the BLAKE3 chaining value of its
inputs, with the block swapped as the swap bits say (`compression_sound`). Each part of the
builder program has a `Spec`, and the parts compose with `Spec.bind`, `Spec.ofFnM` and
`Spec.foldlM`.
-/

namespace Gadgets.Blake3

open Arithmetization Arithmetization.Builder

/-- The words of a state of 16 vectors. -/
def words (F : BuildState) (v : Nat → Bits) (st : Vector Vec 16) : Vector (BitVec 32) 16 :=
  st.map (F.word v 32)

@[simp] theorem getElem_words (F : BuildState) (v : Nat → Bits) (st : Vector Vec 16) (i : Nat)
    (h : i < 16) : (words F v st)[i] = F.word v 32 st[i] := by
  simp [words]

/-! ## `G` and the rounds -/

/-- Half of `G` computes `a + b + m`, `(d ⊕ a') ⋙ r₁`, `c + d'` and `(b ⊕ c') ⋙ r₂`. -/
theorem halfStep_spec (a b c d m : Vec) (ha : a.width = 32) (hb : b.width = 32)
    (hc : c.width = 32) (hm : m.width = 32) {r₁ r₂ : Nat} (hr₁ : r₁ < 32)
    (hr₂ : r₂ < 32) :
    Spec (halfStep a b c d m r₁ r₂)
      (fun r => r.1.width = 32 ∧ r.2.1.width = 32 ∧ r.2.2.1.width = 32 ∧ r.2.2.2.width = 32)
      (fun r F v =>
        F.word v 32 r.1 = F.word v 32 a + F.word v 32 b + F.word v 32 m ∧
        F.word v 32 r.2.2.2 = (F.word v 32 d ^^^ F.word v 32 r.1).rotateRight r₁ ∧
        F.word v 32 r.2.2.1 = F.word v 32 c + F.word v 32 r.2.2.2 ∧
        F.word v 32 r.2.1 = (F.word v 32 b ^^^ F.word v 32 r.2.2.1).rotateRight r₂) := by
  refine Spec.mono
    (Spec.bind (wrappingAdd_spec a b 32 ha hb (by decide)) fun sum hsum =>
      Spec.bind (wrappingAddXor_spec sum m d 32 hsum hm (by decide)) fun p hp =>
        Spec.bind (rotateRight_spec p.2 r₁) fun d' hd' =>
          Spec.bind (wrappingAddXor_spec c d' b 32 hc (hd'.trans hp.2) (by decide)) fun q hq =>
            Spec.bind (rotateRight_spec q.2 r₂) fun b' _ =>
              Spec.pure_eq (p.1, b', q.1, d')) ?_ ?_
  · rintro r ⟨sum, -, p, hp, d', hd', q, hq, b', hb', rfl⟩
    exact ⟨hp.1, hb'.trans hq.2, hq.1, hd'.trans hp.2⟩
  · rintro r F v - ⟨sum, -, -, esum, p, hp, -, ep, d', hd', -, ed', q, hq, -, eq, b', hb', rfl,
      eb', -⟩
    rw [hp.2] at ed'
    rw [hq.2] at eb'
    simp only [BuildState.word] at esum ep eq ⊢
    have wd' : toWord 32 (F.val v d'.expr) =
        (toWord 32 (F.val v d.expr) ^^^ toWord 32 (F.val v p.1.expr)).rotateRight r₁ := by
      rw [ed', toWord_rotateRight hr₁, ep.2, ep.1, BitVec.xor_comm]
    refine ⟨by rw [ep.1, esum], wd', eq.1, ?_⟩
    rw [eb', toWord_rotateRight hr₂, eq.2, eq.1, BitVec.xor_comm]

/-- `G` on the circuit's state is `G` on its words. -/
theorem quarterRound_spec (st : Vector Vec 16) (a b c d : Fin 16) (mx my : Vec)
    (hst : ∀ i : Fin 16, st[i].width = 32) (hmx : mx.width = 32) (hmy : my.width = 32) :
    Spec (quarterRound st a b c d mx my) (fun r => ∀ i : Fin 16, r[i].width = 32)
      (fun r F v => words F v r =
        _root_.Blake3.g (words F v st) a b c d (F.word v 32 mx) (F.word v 32 my)) := by
  refine Spec.mono
    (Spec.bind (halfStep_spec st[a] st[b] st[c] st[d] mx (hst a) (hst b) (hst c) hmx
        (r₁ := 16) (r₂ := 12) (by decide) (by decide)) fun p hp =>
      Spec.bind (halfStep_spec p.1 p.2.1 p.2.2.1 p.2.2.2 my hp.1 hp.2.1 hp.2.2.1 hmy
          (r₁ := 8) (r₂ := 7) (by decide) (by decide)) fun q _ =>
        Spec.pure_eq
          (((st.set a q.1).set b q.2.1 |>.set c q.2.2.1).set d q.2.2.2)) ?_ ?_
  · rintro r ⟨p, -, q, hq, rfl⟩ i
    simp only [Fin.getElem_fin, Vector.getElem_set]
    repeat' split
    all_goals first | exact hq.2.2.2 | exact hq.2.2.1 | exact hq.2.1 | exact hq.1 | exact hst i
  · rintro r F v - ⟨p, -, -, ep, q, -, rfl, eq, -⟩
    obtain ⟨e₁a, e₁d, e₁c, e₁b⟩ := ep
    obtain ⟨e₂a, e₂d, e₂c, e₂b⟩ := eq
    simp only [words, Fin.getElem_fin, Vector.map_set, _root_.Blake3.g, Vector.getElem_map]
    rw [e₂b, e₂c, e₂d, e₂a, e₁b, e₁c, e₁d, e₁a]
    simp only [Fin.getElem_fin]

/-- A round on the circuit's state is a round on its words. -/
theorem applyRound_spec (st m : Vector Vec 16) (hst : ∀ i : Fin 16, st[i].width = 32)
    (hm : ∀ i : Fin 16, m[i].width = 32) :
    Spec (applyRound st m) (fun r => ∀ i : Fin 16, r[i].width = 32)
      (fun r F v => words F v r = _root_.Blake3.round (words F v st) (words F v m)) := by
  refine Spec.mono (Spec.foldlM (fun r : Vector Vec 16 => ∀ i : Fin 16, r[i].width = 32)
      (fun r F v => words F v r)
      (fun F v s (step : Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16 × Fin 16) =>
        _root_.Blake3.g s step.1 step.2.1 step.2.2.1 step.2.2.2.1
          (words F v m)[step.2.2.2.2.1] (words F v m)[step.2.2.2.2.2])
      (fun acc step hacc => Spec.mono (quarterRound_spec acc _ _ _ _ _ _ hacc (hm _) (hm _))
        (fun _ h => h) fun _ F v _ h => by simpa using h)
      roundSteps st hst) (fun _ h => h) ?_
  rintro r F v - h
  rw [h]
  rfl

/-- The permuted message's words are the permuted words. -/
theorem words_permute (F : BuildState) (v : Nat → Bits) (m : Vector Vec 16) :
    words F v (Vector.ofFn fun i => m[_root_.Blake3.MSG_PERMUTATION[i]]) =
      _root_.Blake3.permute (words F v m) := by
  apply Vector.ext; intro i hi
  simp [words, _root_.Blake3.permute, Vector.getElem_map, Vector.getElem_ofFn]

/-- `n` rounds on the circuit's state are `n` rounds on its words. -/
theorem applyRounds_spec (n : Nat) : ∀ (st m : Vector Vec 16),
    (∀ i : Fin 16, st[i].width = 32) → (∀ i : Fin 16, m[i].width = 32) →
    Spec (applyRounds n st m) (fun r => ∀ i : Fin 16, r[i].width = 32)
      (fun r F v => words F v r = _root_.Blake3.rounds n (words F v st) (words F v m)) := by
  induction n with
  | zero => intro st m hst _; exact Spec.pure hst fun _ _ => rfl
  | succ n ih =>
    intro st m hst hm
    refine Spec.mono (Spec.bind (applyRound_spec st m hst hm) fun s hs =>
      ih s _ hs fun i => by simpa using hm _) (fun r ⟨_, _, h⟩ => h) ?_
    rintro r F v - ⟨s, -, -, e₁, e₂⟩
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

theorem swapPair_spec (mask : Vec) (st : Vector Vec 16) (i j : Fin 16)
    (hst : ∀ k : Fin 16, st[k].width = 32) (hmask : mask.width = 32) :
    Spec (swapPair mask st i j) (fun r => ∀ k : Fin 16, r[k].width = 32)
      (fun r F v => words F v r = maskedSwap (F.word v 32 mask) (words F v st) (i, j)) := by
  refine Spec.mono
    (Spec.bind (xor_spec st[i] st[j]) fun diff hdiff =>
      Spec.bind (and_spec mask diff) fun t ht =>
        Spec.bind (xor_spec st[i] t) fun x hx =>
          Spec.bind (xor_spec st[j] t) fun y hy =>
            Spec.pure_eq ((st.set i x).set j y)) ?_ ?_
  · rintro r ⟨diff, -, t, -, x, hx, y, hy, rfl⟩ k
    simp only [Fin.getElem_fin, Vector.getElem_set]
    repeat' split
    all_goals first | (rw [hy]; exact hst j) | (rw [hx]; exact hst i) | exact hst k
  · rintro r F v - ⟨diff, -, -, ediff, t, -, -, et, x, -, -, ex, y, -, rfl, ey, -⟩
    rw [hmask] at et
    have wt : F.word v 32 t = F.word v 32 mask &&& (F.word v 32 st[i] ^^^ F.word v 32 st[j]) := by
      show toWord 32 (F.val v t.expr) = _
      rw [toWord_congr (g := fun k => F.val v mask.expr k && F.val v diff.expr k) et, toWord_and,
        ediff, toWord_xor]
    simp only [words, Fin.getElem_fin, Vector.map_set, maskedSwap, Vector.getElem_map]
    show (((st.map (F.word v 32)).set i (toWord 32 (F.val v x.expr))).set j
      (toWord 32 (F.val v y.expr))) = _
    rw [ex, ey, toWord_xor, toWord_xor]
    simp only [BuildState.word, Fin.getElem_fin] at wt ⊢
    rw [wt]

theorem swapPairs_spec (mask : Vec) (pairs : List (Fin 16 × Fin 16)) (st : Vector Vec 16)
    (hst : ∀ k : Fin 16, st[k].width = 32) (hmask : mask.width = 32) :
    Spec (swapPairs mask pairs st) (fun r => ∀ k : Fin 16, r[k].width = 32)
      (fun r F v => words F v r = pairs.foldl (maskedSwap (F.word v 32 mask)) (words F v st)) :=
  Spec.foldlM (fun r : Vector Vec 16 => ∀ k : Fin 16, r[k].width = 32) (fun r F v => words F v r)
    (fun F v => maskedSwap (F.word v 32 mask))
    (fun acc p hacc => swapPair_spec mask acc p.1 p.2 hacc hmask) pairs st hst

/-- `swapIf bit pairs` swaps each pair of words if `bit` is 1. -/
theorem swapIf_spec (bit : Vec) (pairs : List (Fin 16 × Fin 16)) (st : Vector Vec 16)
    (hst : ∀ k : Fin 16, st[k].width = 32) :
    Spec (swapIf bit pairs st) (fun r => ∀ k : Fin 16, r[k].width = 32)
      (fun r F v => words F v r = swapWords (F.val v bit.expr 0) pairs (words F v st)) := by
  refine Spec.mono (Spec.bind (broadcast_spec bit 32) fun mask hmask =>
    swapPairs_spec mask pairs st hst hmask) (fun r ⟨_, _, h⟩ => h) ?_
  rintro r F v - ⟨mask, -, -, emask, e⟩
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
  (∀ k : Fin 8, F.Input v ("chaining_value_" ++ toString k.val) inp.cv[k]) ∧
  (∀ k : Fin 16, F.Input v ("block_" ++ toString k.val) inp.block[k]) ∧
  F.Input v "block_length" inp.blockLength ∧ F.Input v "flags" inp.flags ∧
  F.Input v "swap_wide" inp.swapWide ∧ F.Input v "swap_narrow" inp.swapNarrow

theorem readInputs_spec :
    Spec readInputs
      (fun inp => (∀ k : Fin 8, inp.cv[k].width = 32) ∧ (∀ k : Fin 16, inp.block[k].width = 32) ∧
        inp.blockLength.width = 32 ∧ inp.flags.width = 32)
      (fun inp F v => inp.Named F v) := by
  refine Spec.mono
    (Spec.bind (inputs_spec "chaining_value" 8 32) fun cv _ =>
      Spec.bind (inputs_spec "block" 16 32) fun block _ =>
        Spec.bind (input_spec "block_length" 32) fun blockLength _ =>
          Spec.bind (input_spec "flags" 32) fun flags _ =>
            Spec.bind (input_spec "swap_wide" 1) fun swapWide _ =>
              Spec.bind (input_spec "swap_narrow" 1) fun swapNarrow _ =>
                Spec.pure_eq (⟨cv, block, blockLength, flags, swapWide, swapNarrow⟩ : Inputs)) ?_ ?_
  · rintro r ⟨cv, hcv, block, hblock, len, hlen, flags, hflags, -, -, -, -, rfl⟩
    exact ⟨hcv, hblock, hlen, hflags⟩
  · rintro r F v - ⟨cv, -, -, ecv, block, -, -, eblock, len, -, -, elen, flags, -, -, eflags,
      wide, -, -, ewide, narrow, -, rfl, enarrow, -⟩
    exact ⟨ecv, eblock, elen, eflags, ewide, enarrow⟩

theorem ivConstants_spec :
    Spec ivConstants (fun r => ∀ i : Fin 8, r[i].width = 32)
      (fun r F v => ∀ i : Fin 8, F.word v 32 r[i] = _root_.Blake3.IV[i]) :=
  Spec.mono (Spec.ofFnM fun i => constant_spec 32 _root_.Blake3.IV[i].toNat) (fun _ h => h)
    fun r F v _ h i => by
      show toWord 32 (F.val v r[i].expr) = _
      rw [h i, toWord_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The whole compression -/

/-- The words of the circuit's initial state are BLAKE3's. -/
theorem words_initialState (F : BuildState) (v : Nat → Bits) (cv : Vector Vec 8)
    (iv : Vector Vec 8) (counter len flags : Vec)
    (hiv : ∀ i : Fin 8, F.word v 32 iv[i] = _root_.Blake3.IV[i])
    (hcounter : F.word v 32 counter = 0) :
    words F v #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2], iv[3],
        counter, counter, len, flags] =
      _root_.Blake3.initialState (Vector.ofFn fun k => F.word v 32 cv[k]) 0 (F.word v 32 len)
        (F.word v 32 flags) := by
  have h0 : F.word v 32 iv[0] = _root_.Blake3.IV[0] := hiv 0
  have h1 : F.word v 32 iv[1] = _root_.Blake3.IV[1] := hiv 1
  have h2 : F.word v 32 iv[2] = _root_.Blake3.IV[2] := hiv 2
  have h3 : F.word v 32 iv[3] = _root_.Blake3.IV[3] := hiv 3
  have e₀ : (0 : BitVec 64).extractLsb' 0 32 = 0 := by decide
  have e₁ : (0 : BitVec 64).extractLsb' 32 32 = 0 := by decide
  simp only [words, Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil,
    _root_.Blake3.initialState, Vector.getElem_ofFn, Fin.getElem_fin, h0, h1, h2, h3, hcounter,
    e₀, e₁]

theorem state_widths (cv iv : Vector Vec 8) (counter len flags : Vec)
    (hcv : ∀ k : Fin 8, cv[k].width = 32) (hiv : ∀ k : Fin 8, iv[k].width = 32)
    (hcounter : counter.width = 32) (hlen : len.width = 32) (hflags : flags.width = 32) :
    ∀ i : Fin 16, (#v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2],
      iv[3], counter, counter, len, flags] : Vector Vec 16)[i].width = 32 := by
  have hall : ∀ x ∈ [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], iv[0], iv[1], iv[2],
      iv[3], counter, counter, len, flags], x.width = 32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hcv 0, hcv 1, hcv 2, hcv 3, hcv 4, hcv 5, hcv 6, hcv 7, hiv 0, hiv 1, hiv 2, hiv 3,
      hcounter, hcounter, hlen, hflags⟩
  intro i
  exact hall _ (List.getElem_mem i.isLt)

theorem words_eq_ofFn (F : BuildState) (v : Nat → Bits) (st : Vector Vec 16) :
    words F v st = Vector.ofFn fun j => F.word v 32 st[j] := by
  apply Vector.ext; intro j hj; simp

/-- The state after the rounds is BLAKE3's, from the named inputs with the block swapped. -/
theorem compressionState_spec :
    Spec compressionState (fun r => ∀ i : Fin 16, r[i].width = 32)
      (fun r F v => ∃ inp : Inputs, inp.Named F v ∧
        words F v r = _root_.Blake3.rounds 7
          (_root_.Blake3.initialState (Vector.ofFn fun k => F.word v 32 inp.cv[k]) 0
            (F.word v 32 inp.blockLength) (F.word v 32 inp.flags))
          (swapBlock (F.val v inp.swapNarrow.expr 0) (F.val v inp.swapWide.expr 0)
            (Vector.ofFn fun j => F.word v 32 inp.block[j]))) := by
  refine Spec.mono
    (Spec.bind readInputs_spec fun inp hinp =>
      Spec.bind (swapIf_spec inp.swapNarrow narrowPairs inp.block hinp.2.1) fun block₁ h₁ =>
        Spec.bind (swapIf_spec inp.swapWide widePairs block₁ h₁) fun block₂ h₂ =>
          Spec.bind ivConstants_spec fun iv hiv =>
            Spec.bind (constant_spec 32 0) fun counter hcounter =>
              applyRounds_spec 7 _ block₂
                (state_widths inp.cv iv counter inp.blockLength inp.flags hinp.1 hiv hcounter
                  hinp.2.2.1 hinp.2.2.2) h₂) ?_ ?_
  · rintro r ⟨-, -, -, -, -, -, -, -, -, -, h⟩; exact h
  · rintro r F v - ⟨inp, -, -, enamed, block₁, -, -, e₁, block₂, -, -, e₂, iv, -, -, eiv,
      counter, -, -, ecounter, erounds⟩
    have wcounter : F.word v 32 counter = 0 := by
      show toWord 32 (F.val v counter.expr) = _
      rw [ecounter, toWord_ofNat]; rfl
    refine ⟨inp, enamed, ?_⟩
    rw [erounds, words_initialState F v inp.cv iv counter inp.blockLength inp.flags eiv wcounter,
      e₂, e₁, swapBlock, words_eq_ofFn]

/-- The outputs are the chaining value words of the state. -/
theorem outputWords_spec (st : Vector Vec 16) (hst : ∀ i : Fin 16, st[i].width = 32) :
    Spec (outputWords st) (fun _ => True)
      (fun _ F v => ∀ k : Fin 8, ∃ x : Vec, x.width = 32 ∧ F.Output v (outputName k) x ∧
        F.word v 32 x = F.word v 32 st[k] ^^^ F.word v 32 st[k.val + 8]) := by
  refine Spec.mono
    (Spec.bind (Spec.ofFnM fun k => Spec.bind (xor_spec st[k] st[k.val + 8]) fun word _ =>
        output_spec (outputName k) word) fun _ _ =>
      Spec.pure_eq ())
    (fun _ _ => trivial) ?_
  rintro r F v - ⟨us, -, -, eouts, -⟩ k
  obtain ⟨word, hword, -, eword, eout⟩ := eouts k
  refine ⟨word, hword.trans (hst ⟨k.val, by omega⟩), eout, ?_⟩
  show toWord 32 (F.val v word.expr) = _
  rw [eword, toWord_xor]

theorem compressionProgram_spec :
    Spec compressionProgram (fun _ => True)
      (fun _ F v => ∃ st : Vector Vec 16, ∃ inp : Inputs, inp.Named F v ∧
        words F v st = _root_.Blake3.rounds 7
          (_root_.Blake3.initialState (Vector.ofFn fun k => F.word v 32 inp.cv[k]) 0
            (F.word v 32 inp.blockLength) (F.word v 32 inp.flags))
          (swapBlock (F.val v inp.swapNarrow.expr 0) (F.val v inp.swapWide.expr 0)
            (Vector.ofFn fun j => F.word v 32 inp.block[j])) ∧
        ∀ k : Fin 8, ∃ x : Vec, x.width = 32 ∧ F.Output v (outputName k) x ∧
          F.word v 32 x = F.word v 32 st[k] ^^^ F.word v 32 st[k.val + 8]) :=
  Spec.mono (Spec.bind compressionState_spec fun st hst => outputWords_spec st hst)
    (fun _ _ => trivial) fun _ _ _ _ ⟨st, _, _, ⟨inp, hnamed, hrounds⟩, houts⟩ =>
      ⟨st, inp, hnamed, hrounds, houts⟩

/-- The chip is well formed: one linear pass over its expressions, and its names are distinct. -/
theorem compressionChip_wellFormed : compressionChip.WellFormed = true := by decide +kernel

/-- **Soundness of the compression chip.** If its constraints hold, its outputs are the BLAKE3
chaining value of its inputs: the chaining value, the block swapped as the narrow and wide swap
bits say, the block length and the flags, with counter zero. -/
theorem compression_sound (v : Nat → Bits) (h : compressionChip.Holds v) :
    (Vector.ofFn fun k => toWord 32 (v (outputId k))) =
      _root_.Blake3.chainingValue (Vector.ofFn fun k => toWord 32 (v (cvId k)))
        (swapBlock (v swapNarrowId 0) (v swapWideId 0)
          (Vector.ofFn fun j => toWord 32 (v (blockId j))))
        0 (toWord 32 (v blockLengthId)) (toWord 32 (v flagsId)) := by
  -- The final state, kept opaque so that nothing evaluates the builder program.
  obtain ⟨-, -, sem⟩ := compressionProgram_spec {} ⟨rfl, rfl⟩
  have hchip : (compressionProgram.run {}).2.finish = compressionChip := compressionChip_eq.symm
  generalize (compressionProgram.run {}).2 = F at sem hchip
  have hwf : F.finish.WellFormed = true := hchip ▸ compressionChip_wellFormed
  have hS : F.Sat v := (holds_finish F v).mp (hchip ▸ h)
  obtain ⟨st, inp, hnamed, hrounds, houts⟩ :=
    sem F v (Grows.refl _) (readsEarlier_of_wellFormed F hwf) hS
  obtain ⟨hcv, hblock, hlen, hflags, hwide, hnarrow⟩ := hnamed
  -- The inputs are the chip's named inputs.
  have word_input : ∀ {name : String} {x : Vec}, F.Input v name x →
      F.word v 32 x = toWord 32 (v (compressionChip.input name)) := fun hx => by
    show toWord 32 (F.val v _) = _
    rw [hx.val_eq hwf, hchip]
  have bit_input : ∀ {name : String} {x : Vec}, F.Input v name x →
      F.val v x.expr 0 = v (compressionChip.input name) 0 := fun hx => by
    rw [hx.val_eq hwf, hchip]
  have ecv : (Vector.ofFn fun k => F.word v 32 inp.cv[k]) =
      Vector.ofFn fun k => toWord 32 (v (cvId k)) := by
    apply Vector.ext; intro k hk
    simp only [Vector.getElem_ofFn]
    exact word_input (hcv ⟨k, hk⟩)
  have eblock : (Vector.ofFn fun j => F.word v 32 inp.block[j]) =
      Vector.ofFn fun j => toWord 32 (v (blockId j)) := by
    apply Vector.ext; intro j hj
    simp only [Vector.getElem_ofFn]
    exact word_input (hblock ⟨j, hj⟩)
  have elen : F.word v 32 inp.blockLength = toWord 32 (v blockLengthId) := word_input hlen
  have eflags : F.word v 32 inp.flags = toWord 32 (v flagsId) := word_input hflags
  have ewide : F.val v inp.swapWide.expr 0 = v swapWideId 0 := bit_input hwide
  have enarrow : F.val v inp.swapNarrow.expr 0 = v swapNarrowId 0 := bit_input hnarrow
  rw [ecv, eblock, elen, eflags, ewide, enarrow] at hrounds
  -- The outputs are the chip's named outputs.
  apply Vector.ext; intro k hk
  obtain ⟨x, hx, hout, hword⟩ := houts ⟨k, hk⟩
  have eout : toWord 32 (v (outputId ⟨k, hk⟩)) = F.word v 32 x := by
    have e := hout.val_eq hwf
    rw [hchip] at e
    exact toWord_congr fun i hi => e i (by rw [hx]; exact hi)
  simp only [Vector.getElem_ofFn]
  rw [eout, hword]
  have e₁ := congrArg (·[k]) hrounds
  have e₂ := congrArg (·[k + 8]) hrounds
  simp only [getElem_words] at e₁ e₂
  simp only [Fin.getElem_fin]
  rw [e₁, e₂]
  simp [_root_.Blake3.chainingValue, _root_.Blake3.compress]

/-- The compression chip's rows fit its gates: one linear pass over its constraints. -/
theorem compression_rowsFit : compressionChip.RowsFit = true := by decide +kernel

/-- An invocation of the compression chip has `2 ^ 14` columns, `2 ^ 8` words. -/
theorem compression_columnBits : compressionChip.columnBits = 14 := by decide +kernel

/-- An invocation of the compression chip has `2 ^ 14` rows, `2 ^ 8` gates. -/
theorem compression_rowBits : compressionChip.rowBits = 14 := by decide +kernel

end Gadgets.Blake3
