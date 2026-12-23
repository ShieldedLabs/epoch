import Epoch.Gadgets.Compression
import Epoch.Proofs.Arithmetization.Honest
import Epoch.Proofs.Spec.Blake3

/-!
# The compression gadget is BLAKE3's compression

`compress_spec`: the program's result is the BLAKE3 chaining value of its inputs.
`compression_spec`: so is the result of every call of the chip,
by the call rule, with nothing proved again.
-/

namespace Gadgets.Blake3

open Arithmetization

@[simp] theorem getElem_wordsOf {w n : Nat} (env : Env) (v : Vector (Value w) n) (i : Nat)
    (h : i < n) : (wordsOf env v)[i] = wordOf env v[i] := by
  simp [wordsOf]

theorem wordsOf_set {w n : Nat} (env : Env) (v : Vector (Value w) n) (i : Nat) (x : Value w)
    (h : i < n) : wordsOf env (v.set i x) = (wordsOf env v).set i (wordOf env x) := by
  apply Vector.ext; intro j hj
  simp only [getElem_wordsOf, Vector.getElem_set]
  split <;> rfl

/-! ## `G` and the rounds -/

/-- Half of `G`, of state words `g` and message word `m`, in `r`: `a + b + m`,
`(d ⊕ a') ⋙ r₁`, `c + d'` and `(b ⊕ c') ⋙ r₂`. -/
def HalfOf (env : Env) (g : Mixed) (m : Value 32) (r₁ r₂ : Nat) (r : Mixed) : Prop :=
  wordOf env r.a = wordOf env g.a + wordOf env g.b + wordOf env m ∧
    wordOf env r.d = (wordOf env g.d ^^^ wordOf env r.a).rotateRight r₁ ∧
    wordOf env r.c = wordOf env g.c + wordOf env r.d ∧
    wordOf env r.b = (wordOf env g.b ^^^ wordOf env r.c).rotateRight r₂

theorem halfOf_intro (env : Env) (g : Mixed) (m sum : Value 32) (first second : Value 32 × Value 32)
    {r₁ r₂ : Nat} (hr₁ : r₁ < 32) (hr₂ : r₂ < 32)
    (es : wordOf env sum = wordOf env g.a + wordOf env g.b)
    (e₁ : wordOf env first.1 = wordOf env sum + wordOf env m ∧
      wordOf env first.2 = (wordOf env sum + wordOf env m) ^^^ wordOf env g.d)
    (e₂ : wordOf env second.1 = wordOf env g.c + wordOf env (first.2.rotateRight r₁) ∧
      wordOf env second.2 =
        (wordOf env g.c + wordOf env (first.2.rotateRight r₁)) ^^^ wordOf env g.b) :
    HalfOf env g m r₁ r₂
      ⟨first.1, second.2.rotateRight r₂, second.1, first.2.rotateRight r₁⟩ := by
  have wd : wordOf env (first.2.rotateRight r₁) =
      (wordOf env g.d ^^^ wordOf env first.1).rotateRight r₁ := by
    rw [wordOf_rotateRight env _ hr₁, e₁.2, e₁.1, BitVec.xor_comm]
  refine ⟨by rw [e₁.1, es], wd, e₂.1, ?_⟩
  show wordOf env (second.2.rotateRight r₂) = _
  rw [wordOf_rotateRight env _ hr₂, e₂.2, e₂.1, BitVec.xor_comm]

/-- Half of `G` on two sets of state words is half of `G` on each. -/
theorem halfPair_spec (g h : Mixed) (m n : Value 32) {r₁ r₂ : Nat} (hr₁ : r₁ < 32)
    (hr₂ : r₂ < 32) :
    Spec (halfPair g h m n r₁ r₂) fun r env =>
      HalfOf env g m r₁ r₂ r.1 ∧ HalfOf env h n r₁ r₂ r.2 := by
  unfold halfPair
  exact Spec.seq (align_spec _ _) fun _ =>
    Spec.seq (wrappingAdd_spec g.a g.b (by decide)) fun sum =>
      Spec.seq (wrappingAdd_spec h.a h.b (by decide)) fun sum' =>
        Spec.seq (wrappingAddXor_spec sum m g.d (by decide)) fun first =>
          Spec.seq (wrappingAddXor_spec sum' n h.d (by decide)) fun first' =>
            Spec.seq (wrappingAddXor_spec g.c (first.2.rotateRight r₁) g.b (by decide))
              fun second =>
                Spec.seq (wrappingAddXor_spec h.c (first'.2.rotateRight r₁) h.b (by decide))
                  fun second' => Spec.pure fun env e₂' e₂ e₁' e₁ es' es _ =>
                    ⟨halfOf_intro env g m sum first second hr₁ hr₂ es e₁ e₂,
                      halfOf_intro env h n sum' first' second' hr₁ hr₂ es' e₁' e₂'⟩

/-- `G` leaves the state words it does not mix. -/
theorem getElem_g_of_ne (s : _root_.Blake3.State) (a b c d : Fin 16) (mx my : BitVec 32)
    (i : Fin 16) (h : i ∉ [a, b, c, d]) : (_root_.Blake3.g s a b c d mx my)[i] = s[i] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨ha, hb, hc, hd⟩ := h
  have ha := Fin.val_ne_of_ne ha
  have hb := Fin.val_ne_of_ne hb
  have hc := Fin.val_ne_of_ne hc
  have hd := Fin.val_ne_of_ne hd
  simp only [_root_.Blake3.g, Fin.getElem_fin, Vector.getElem_set]
  simp [Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd]

/-- `G` from the words of its two halves. -/
theorem g_of_halves (env : Env) (s : _root_.Blake3.State) (a b c d : Fin 16)
    (g first second : Mixed) (mx my : Value 32)
    (ha : s[a] = wordOf env g.a) (hb : s[b] = wordOf env g.b) (hc : s[c] = wordOf env g.c)
    (hd : s[d] = wordOf env g.d) (e₁ : HalfOf env g mx 16 12 first)
    (e₂ : HalfOf env first my 8 7 second) :
    _root_.Blake3.g s a b c d (wordOf env mx) (wordOf env my) =
      ((s.set a (wordOf env second.a)).set b (wordOf env second.b) |>.set c
        (wordOf env second.c)).set d (wordOf env second.d) := by
  obtain ⟨e₁a, e₁d, e₁c, e₁b⟩ := e₁
  obtain ⟨e₂a, e₂d, e₂c, e₂b⟩ := e₂
  simp only [_root_.Blake3.g, ha, hb, hc, hd]
  rw [e₂b, e₂c, e₂d, e₂a, e₁b, e₁c, e₁d, e₁a]

/-- Two `G`s at once on the circuit's state are the two `G`s, one after the other, on its
words. -/
theorem quarterPair_spec (st : Vector (Value 32) 16) (p : PairStep) (m : Vector (Value 32) 16) :
    Spec (quarterPair st p m) fun r env =>
      wordsOf env r =
        _root_.Blake3.g (_root_.Blake3.g (wordsOf env st) p.a p.b p.c p.d (wordOf env m[p.x])
          (wordOf env m[p.y])) p.a' p.b' p.c' p.d' (wordOf env m[p.x']) (wordOf env m[p.y']) := by
  unfold quarterPair
  refine Spec.seq (halfPair_spec ⟨st[p.a], st[p.b], st[p.c], st[p.d]⟩
      ⟨st[p.a'], st[p.b'], st[p.c'], st[p.d']⟩ m[p.x] m[p.x'] (r₁ := 16) (r₂ := 12) (by decide)
      (by decide)) fun first =>
    Spec.seq (halfPair_spec first.1 first.2 m[p.y] m[p.y'] (r₁ := 8) (r₂ := 7) (by decide)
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

/-- A round on the circuit's state is a round on its words. -/
theorem applyRound_spec (st m : Vector (Value 32) 16) :
    Spec (applyRound st m) fun r env =>
      wordsOf env r = _root_.Blake3.round (wordsOf env st) (wordsOf env m) := by
  refine Spec.mono (Spec.foldlM (fun r env => wordsOf env r)
      (fun env s (p : PairStep) =>
        _root_.Blake3.g (_root_.Blake3.g s p.a p.b p.c p.d (wordsOf env m)[p.x]
          (wordsOf env m)[p.y]) p.a' p.b' p.c' p.d' (wordsOf env m)[p.x'] (wordsOf env m)[p.y'])
      (fun acc p => Spec.mono (quarterPair_spec acc p m) fun _ env h => by simpa using h)
      roundSteps st) fun r env h => ?_
  rw [h]
  rfl

/-- The permuted message's words are the permuted words. -/
theorem wordsOf_permute (env : Env) (m : Vector (Value 32) 16) :
    wordsOf env (Vector.ofFn fun i => m[_root_.Blake3.MSG_PERMUTATION[i]]) =
      _root_.Blake3.permute (wordsOf env m) := by
  apply Vector.ext; intro i hi
  simp [_root_.Blake3.permute, Vector.getElem_ofFn]

/-- `n` rounds on the circuit's state are `n` rounds on its words. -/
theorem applyRounds_spec (n : Nat) : ∀ st m : Vector (Value 32) 16,
    Spec (applyRounds n st m) fun r env =>
      wordsOf env r = _root_.Blake3.rounds n (wordsOf env st) (wordsOf env m) := by
  induction n with
  | zero => exact fun st m => Spec.pure fun _ => rfl
  | succ n ih =>
    intro st m
    rw [applyRounds]
    refine Spec.seq (applyRound_spec st m) fun st' =>
      Spec.mono (ih st' _) fun r env e₂ e₁ => ?_
    rw [e₂, e₁, wordsOf_permute, _root_.Blake3.rounds]

/-! ## The whole compression -/

/-- The words of the circuit's initial state are BLAKE3's. -/
theorem wordsOf_initialState (env : Env) (cv : Vector (Value 32) 8) (counter : Value 64)
    (len flags : Value 32) :
    wordsOf env #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        Value.constant 32 _root_.Blake3.IV[0].toNat, Value.constant 32 _root_.Blake3.IV[1].toNat,
        Value.constant 32 _root_.Blake3.IV[2].toNat, Value.constant 32 _root_.Blake3.IV[3].toNat,
        counter.slice 0 32, counter.slice 32 32, len, flags] =
      _root_.Blake3.initialState (wordsOf env cv) (wordOf env counter) (wordOf env len)
        (wordOf env flags) := by
  apply Vector.ext; intro i hi
  simp only [_root_.Blake3.initialState, getElem_wordsOf]
  have hc : ∀ x : BitVec 32, wordOf env (Value.constant 32 x.toNat) = x := fun x => by
    rw [wordOf_constant, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | 8, _ | 9, _ | 10, _ | 11, _ => exact hc _
  | 12, _ => exact wordOf_slice env counter (by decide)
  | 13, _ => exact wordOf_slice env counter (by decide)
  | 14, _ | 15, _ => rfl
  | n + 16, h => exact absurd h (by omega)

/-- **The compression program is BLAKE3's compression.** Its result is the chaining value of its
inputs: the chaining value, the block, the counter, the block length and the flags. -/
theorem compress_spec (inputs : Inputs) :
    Spec (compress inputs) fun out env =>
      Wires.read env out = compressWords (Wires.read env inputs) := by
  obtain ⟨cv, block, counter, blockLength, flags⟩ := inputs
  unfold compress
  refine Spec.seq (applyRounds_spec 7 _ block) fun st => Spec.seq (align_spec _ _) fun _ =>
    Spec.mono (Spec.ofFnM fun k : Fin 8 => materialize_spec (st[k.val].xor st[k.val + 8]))
      fun out env hout _ erounds => ?_
  simp only [show ∀ (i : Nat) (h : i < 8), (Vector.ofFn fun i : Fin 8 =>
      Value.constant 32 _root_.Blake3.IV[i].toNat)[i] =
        Value.constant 32 _root_.Blake3.IV[i].toNat from fun i h => by simp] at erounds
  rw [wordsOf_initialState] at erounds
  apply Vector.ext; intro k hk
  show (wordsOf env out)[k] = _
  have ek := congrArg (·[k]) erounds
  have ek' := congrArg (·[k + 8]) erounds
  simp only [getElem_wordsOf] at ek ek'
  have eout : wordOf env out[k] = wordOf env (st[k].xor st[k + 8]) := (hout ⟨k, hk⟩).2
  rw [getElem_wordsOf, eout, wordOf_xor, ek, ek']
  simp only [compressWords, Wires.read, _root_.Blake3.chainingValue, _root_.Blake3.compress,
    Vector.getElem_ofFn, hk, ↓reduceDIte, Fin.getElem_fin]
  rfl

/-- **Every call of the compression chip is BLAKE3's compression**: the call rule, of the
program's specification. -/
theorem compression_spec (inputs : Inputs) :
    Spec (call compression inputs) fun out env =>
      Wires.read env out = compressWords (Wires.read env inputs) :=
  call_spec (I := Inputs) (O := Vector (Value 32) 8) (program := compress)
    (R := fun i o => o = compressWords i) compress_spec _ inputs

/-! ## An honest prover can run it -/

/-- The state words `G` mixes are in scope. -/
structure MixedBelow (cs : Counters) (g : Mixed) : Prop where
  /-- The word `a` is in scope. -/
  a : g.a.term.Below cs
  /-- The word `b` is in scope. -/
  b : g.b.term.Below cs
  /-- The word `c` is in scope. -/
  c : g.c.term.Below cs
  /-- The word `d` is in scope. -/
  d : g.d.term.Below cs

theorem halfPair_honest (g h : Mixed) (m n : Value 32) (r₁ r₂ : Nat) {cs : Counters}
    {pre : Env → Prop} (hg : MixedBelow cs g) (hh : MixedBelow cs h) (hm : m.term.Below cs)
    (hn : n.term.Below cs) :
    Honest (halfPair g h m n r₁ r₂) cs pre
      (fun r c' => MixedBelow c' r.1 ∧ MixedBelow c' r.2) fun _ _ => True := by
  unfold halfPair
  obtain ⟨ga, gb, gc, gd⟩ := hg
  obtain ⟨ha, hb, hc, hd⟩ := hh
  exact Honest.seq (align_honest true false) fun _ c₀ h₀ _ =>
    Honest.seq (wrappingAdd_honest g.a g.b (by decide) (by scope) (by scope))
      fun sum c₁ h₁ hsum =>
        Honest.seq (wrappingAdd_honest h.a h.b (by decide) (by scope) (by scope))
          fun sum' c₂ h₂ hsum' =>
            Honest.seq (wrappingAddXor_honest sum m g.d (by decide) (by scope) (by scope)
                (by scope)) fun first c₃ h₃ hfirst =>
              Honest.seq (wrappingAddXor_honest sum' n h.d (by decide) (by scope) (by scope)
                  (by scope)) fun first' c₄ h₄ hfirst' =>
                Honest.seq (wrappingAddXor_honest g.c (first.2.rotateRight r₁) g.b (by decide)
                    (by scope) (by scope) (by scope)) fun second c₅ h₅ hsecond =>
                  Honest.seq (wrappingAddXor_honest h.c (first'.2.rotateRight r₁) h.b
                      (by decide) (by scope) (by scope) (by scope))
                    fun second' c₆ h₆ hsecond' =>
                      Honest.pure
                        ⟨⟨by scope, by scope, by scope, by scope⟩,
                          ⟨by scope, by scope, by scope, by scope⟩⟩ fun _ _ => trivial

theorem quarterPair_honest (st : Vector (Value 32) 16) (p : PairStep) (m : Vector (Value 32) 16)
    {cs : Counters} {pre : Env → Prop} (hst : Wires.Below cs st) (hm : Wires.Below cs m) :
    Honest (quarterPair st p m) cs pre (fun r c' => Wires.Below c' r) fun _ _ => True := by
  unfold quarterPair
  have at' : ∀ i : Fin 16, st[i].term.Below cs := fun i => below_getElem hst i.val i.isLt
  have msg : ∀ i : Fin 16, m[i].term.Below cs := fun i => below_getElem hm i.val i.isLt
  exact Honest.seq (halfPair_honest ⟨st[p.a], st[p.b], st[p.c], st[p.d]⟩
      ⟨st[p.a'], st[p.b'], st[p.c'], st[p.d']⟩ m[p.x] m[p.x'] 16 12
      ⟨at' _, at' _, at' _, at' _⟩ ⟨at' _, at' _, at' _, at' _⟩ (msg _) (msg _))
    fun first c₁ h₁ hfirst =>
      Honest.seq (halfPair_honest first.1 first.2 m[p.y] m[p.y'] 8 7 hfirst.1 hfirst.2
          (by scope) (by scope)) fun second c₂ h₂ hsecond =>
        Honest.pure (below_set (below_set (below_set (below_set (below_set (below_set (below_set
          (below_set (by scope) hsecond.1.a p.a.val p.a.isLt)
          hsecond.1.b p.b.val p.b.isLt) hsecond.1.c p.c.val p.c.isLt)
          hsecond.1.d p.d.val p.d.isLt) hsecond.2.a p.a'.val p.a'.isLt)
          hsecond.2.b p.b'.val p.b'.isLt) hsecond.2.c p.c'.val p.c'.isLt)
          hsecond.2.d p.d'.val p.d'.isLt) fun _ _ => trivial

theorem applyRound_honest (st m : Vector (Value 32) 16) {c : Counters} {pre : Env → Prop}
    (hst : Wires.Below c st) (hm : Wires.Below c m) :
    Honest (applyRound st m) c pre (fun r c' => Wires.Below c' r) fun _ _ => True := by
  unfold applyRound
  exact Honest.foldlM (fun (r : Vector (Value 32) 16) c' => Wires.Below c' r) roundSteps st c hst
    fun acc p c₁ _ hle hacc => quarterPair_honest acc p m hacc (by scope)

theorem applyRounds_honest (n : Nat) : ∀ (st m : Vector (Value 32) 16) {c : Counters}
    {pre : Env → Prop}, Wires.Below c st → Wires.Below c m →
    Honest (applyRounds n st m) c pre (fun r c' => Wires.Below c' r) fun _ _ => True := by
  induction n with
  | zero => exact fun st m _ _ hst _ => Honest.pure hst fun _ _ => trivial
  | succ n ih =>
    intro st m c pre hst hm
    rw [applyRounds]
    exact Honest.seq (applyRound_honest st m hst hm) fun st' c₁ h₁ hst' =>
      (ih st' _ hst' (below_ofFn fun i => by scope)).mono
        (fun _ _ => trivial) (fun _ _ h => h) (fun _ _ _ h => h)

/-- **An honest prover can run the compression program**, on inputs in scope. -/
theorem compress_honest (inputs : Inputs) {c : Counters} {pre : Env → Prop}
    (hin : Wires.Below c inputs) :
    Honest (compress inputs) c pre (fun r c' => Wires.Below c' r) fun _ _ => True := by
  obtain ⟨cv, block, counter, blockLength, flags⟩ := inputs
  simp only [below_prod, below_value] at hin
  obtain ⟨hcv, hblock, hcounter, hlen, hflags⟩ := hin
  unfold compress
  refine Honest.seq (applyRounds_honest 7 _ block (below_of_getElem fun i hi => ?_) hblock)
    fun st c₁ h₁ hst => Honest.seq (align_honest true true) fun _ c₂ h₂ _ =>
      (Honest.ofFnM (fun (r : Value 32) c' => r.term.Below c')
        (fun _ _ _ hle h => h.mono hle) (Q := fun _ _ _ => True) c₂ fun k c₃ h₃ =>
          have hst₃ : Wires.Below c₃ st := by scope
          materialize_honest _ (below_xor (below_getElem hst₃ _ _)
            (below_getElem hst₃ _ _))).mono (fun _ h => h)
        (fun r c' h => below_of_getElem fun i hi => h ⟨i, hi⟩) fun _ _ _ _ => trivial
  have hcv' := fun (j : Nat) (hj : j < 8) => below_getElem hcv j hj
  match i, hi with
  | 0, _ => exact hcv' 0 (by decide)
  | 1, _ => exact hcv' 1 (by decide)
  | 2, _ => exact hcv' 2 (by decide)
  | 3, _ => exact hcv' 3 (by decide)
  | 4, _ => exact hcv' 4 (by decide)
  | 5, _ => exact hcv' 5 (by decide)
  | 6, _ => exact hcv' 6 (by decide)
  | 7, _ => exact hcv' 7 (by decide)
  | 8, _ | 9, _ | 10, _ | 11, _ =>
    simp only [Vector.getElem_ofFn]
    exact below_constant _ _ _
  | 12, _ | 13, _ => exact below_slice hcounter _ _
  | 14, _ => exact hlen
  | 15, _ => exact hflags
  | n + 16, h => exact absurd h (by omega)

/-- **An honest prover can run every call of the compression chip**, on arguments in scope: the
call rule, of the program's judgment. -/
theorem compression_honest (inputs : Inputs) {c : Counters} {pre : Env → Prop}
    (hin : Wires.Below c inputs) :
    Honest (call compression inputs) c pre (fun r c' => Wires.Below c' r) fun _ _ => True :=
  (call_honest (I := Inputs) (O := Vector (Value 32) 8) (program := compress)
    (P := fun _ => True) (R := fun _ _ => True) (compress_honest _ (below_ofVectors Inputs)) _
    inputs hin fun _ _ => trivial)

end Gadgets.Blake3
