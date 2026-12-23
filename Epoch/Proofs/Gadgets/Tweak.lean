import Epoch.Gadgets.Tweak
import Epoch.Proofs.Gadgets.Merkle

/-!
# The tweakable hash is one compression under the seed and the address
-/

namespace Gadgets.Blake3

open Arithmetization

/-- What the tweakable hash of a block means: the BLAKE3 chaining value of the block, as the
only block of a keyed hash of `length` bytes, under the seed's words and then the address's. -/
def tweakWords (seed adrs : Vector (BitVec 32) 4) (block : Vector (BitVec 32) 16)
    (length : Nat) : Vector (BitVec 32) 8 :=
  _root_.Blake3.chainingValue (seed ++ adrs) block 0 (BitVec.ofNat 32 length)
    (BitVec.ofNat 32 tweakFlags)

theorem wordsOf_append (env : Env) {m n : Nat} (x : Vector (Value 32) m)
    (y : Vector (Value 32) n) : wordsOf env (x ++ y) = wordsOf env x ++ wordsOf env y := by
  apply Vector.ext; intro j hj
  rw [getElem_wordsOf, Vector.getElem_append, Vector.getElem_append]
  split <;> rw [getElem_wordsOf]

/-- What the compression of a tweakable hash's inputs means. -/
theorem read_tweakInputs (env : Env) (seed adrs : Vector (Value 32) 4)
    (block : Vector (Value 32) 16) (length : Nat) :
    compressWords (Wires.read env (tweakInputs seed adrs block length)) =
      tweakWords (wordsOf env seed) (wordsOf env adrs) (wordsOf env block) length := by
  show _root_.Blake3.chainingValue (wordsOf env (seed ++ adrs)) (wordsOf env block)
    (wordOf env (Value.constant 64 0)) (wordOf env (Value.constant 32 length))
    (wordOf env (Value.constant 32 tweakFlags)) = _
  rw [wordsOf_append, wordOf_constant, wordOf_constant, wordOf_constant]
  rfl

/-- **The tweakable hash**: its words are the hash's. -/
theorem tweakHash_spec (seed adrs : Vector (Value 32) 4) (block : Vector (Value 32) 16)
    (length : Nat) :
    Spec (tweakHash seed adrs block length) fun out env =>
      wordsOf env out =
        tweakWords (wordsOf env seed) (wordsOf env adrs) (wordsOf env block) length :=
  (compression_spec _).mono fun out env h => by
    rw [← read_tweakInputs]
    exact h

/-- The words of a block that begins with `words`. -/
theorem wordsOf_blockOf (env : Env) (words : List (Value 32)) :
    wordsOf env (blockOf words) = _root_.Blake3.block (words.map (wordOf env)) := by
  apply Vector.ext; intro j hj
  rw [getElem_wordsOf]
  simp only [blockOf, _root_.Blake3.block, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases words[j]? <;> simp [wordOf_constant]

/-- **A chain step**: its result is the first 16 bytes of the tweakable hash of its value. -/
theorem chainStep_spec (seed adrs : Vector (Value 32) 4) :
    Spec (chainStep seed adrs) fun r env =>
      wordsOf env r.2 = firstHalf (tweakWords (wordsOf env seed) (wordsOf env adrs)
        (_root_.Blake3.block (wordsOf env r.1).toList) 16) := by
  unfold chainStep
  refine Spec.seq (callWhere_spec_args (I := Inputs) (O := Vector (Value 32) 8)
    (R := fun i o => o = compressWords i) compress_spec "blake3Compress" _) fun r =>
      Spec.pure fun env h => ?_
  obtain ⟨⟨cv, block, rest⟩, out⟩ := r
  have hout : wordsOf env out = _ := h
  rw [read_tweakInputs, wordsOf_blockOf] at hout
  show wordsOf env (firstHalf out) = _
  have hfirst : wordsOf env (firstHalf out) = firstHalf (wordsOf env out) := by
    apply Vector.ext; intro j hj
    simp only [firstHalf, getElem_wordsOf]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  rw [hfirst, hout]
  have hlist : (wordsOf env #v[block[0], block[1], block[2], block[3]]).toList =
      List.map (wordOf env) [block[0], block[1], block[2], block[3]] := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    have hj : j < 4 := by simpa using h₂
    rw [Vector.getElem_toList, getElem_wordsOf]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  exact congrArg (fun l => firstHalf (tweakWords _ _ (_root_.Blake3.block l) 16)) hlist.symm

/-! ## An honest prover can run them -/

theorem below_append {c : Counters} {w m n : Nat} {x : Vector (Value w) m}
    {y : Vector (Value w) n} (hx : Wires.Below c x) (hy : Wires.Below c y) :
    Wires.Below c (x ++ y) :=
  below_of_getElem fun i hi => by
    rw [Vector.getElem_append]
    split
    · exact below_getElem hx _ _
    · exact below_getElem hy _ _

theorem below_blockOf {c : Counters} {words : List (Value 32)}
    (h : ∀ v ∈ words, v.term.Below c) : Wires.Below c (blockOf words) :=
  below_ofFn fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases hj : words[j.val]? with
    | none => exact below_constant _ _ _
    | some v => exact h v (List.mem_of_getElem? hj)

theorem below_tweakInputs {c : Counters} {seed adrs : Vector (Value 32) 4}
    {block : Vector (Value 32) 16} (hs : Wires.Below c seed) (ha : Wires.Below c adrs)
    (hb : Wires.Below c block) (length : Nat) :
    Wires.Below c (tweakInputs seed adrs block length) := by
  simp only [tweakInputs, below_prod, below_value]
  exact ⟨below_append hs ha, hb, below_constant _ _ _, below_constant _ _ _,
    below_constant _ _ _⟩

/-- **An honest prover can run the tweakable hash**, of values in scope. -/
theorem tweakHash_honest (seed adrs : Vector (Value 32) 4) (block : Vector (Value 32) 16)
    (length : Nat) {c : Counters} {pre : Env → Prop} (hs : Wires.Below c seed)
    (ha : Wires.Below c adrs) (hb : Wires.Below c block) :
    Honest (tweakHash seed adrs block length) c pre (fun r c' => Wires.Below c' r)
      fun _ _ => True :=
  compression_honest _ (below_tweakInputs hs ha hb length)

/-- A chain step's block, the chip's own first four words and zeros after them, gives the chip
the words `v` as private inputs. -/
theorem argsGiven_stepBlock (k : Nat) (v : Vector (BitVec 32) 4) :
    ArgsGiven k 8 (Wires.widths (Vector (Value 32) 16))
      (Wires.terms (blockOf [(Wires.shift k (Wires.ofVectors 0 0 : Inputs)).2.1[0],
        (Wires.shift k (Wires.ofVectors 0 0 : Inputs)).2.1[1],
        (Wires.shift k (Wires.ofVectors 0 0 : Inputs)).2.1[2],
        (Wires.shift k (Wires.ofVectors 0 0 : Inputs)).2.1[3]]))
      (Wires.terms (blockOf [Value.constant 32 v[0].toNat, Value.constant 32 v[1].toNat,
        Value.constant 32 v[2].toNat, Value.constant 32 v[3].toNat])) (bitsOf v) := by
  simp only [Wires.terms, Wires.widths, blockOf, bitsOf, Vector.toList_ofFn, List.ofFn_succ,
    List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.replicate, List.flatten_cons,
    List.flatten_nil, List.cons_append, List.nil_append, Wires.shift, Wires.ofVectors,
    Vector.getElem_map, Vector.getElem_ofFn, Fin.val_zero, Fin.val_succ, List.getD_cons_zero,
    List.getD_cons_succ]
  have hown : ∀ first : Nat, isOwnInput
      (Value.shift k (Value.whole 32 (.vec 0 first))).term k first 32 = true :=
    fun first => (LawfulWires.inputs_own (α := Value 32) k first).1
  have hval : ∀ (e : Env) (m : BitVec 32),
      (Value.constant 32 m.toNat).term.eval e = fun i => m.getLsbD i :=
    fun e m => (List.cons.inj (LawfulWires.bits_constant (α := Value 32) e m)).1
  have hconst : ∀ (n first : Nat), isOwnInput (Value.constant 32 n).term k first 32 = false :=
    fun _ _ => rfl
  refine .own (hown 8) (fun e => hval e _) (.own (hown 9) (fun e => hval e _)
    (.own (hown 10) (fun e => hval e _) (.own (hown 11) (fun e => hval e _) ?_)))
  repeat' first | exact .nil _ | refine .given (hconst _ _) ?_

/-- **A chain step**, of the value `v`: the next four of the private inputs. -/
theorem chainStep_honest (seed adrs : Vector (Value 32) 4) (v : Vector (BitVec 32) 4)
    {c : Counters} {pre : Env → Prop} (hs : Wires.Below c seed) (ha : Wires.Below c adrs) :
    Honest (chainStep seed adrs) c pre
      (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => wordsOf e r.1 = v) (bitsOf v) := by
  unfold chainStep
  obtain ⟨given, hgiven⟩ : ∃ given : Inputs, given = tweakInputs seed adrs
    (blockOf [Value.constant 32 v[0].toNat, Value.constant 32 v[1].toNat,
      Value.constant 32 v[2].toNat, Value.constant 32 v[3].toNat]) 16 := ⟨_, rfl⟩
  refine Honest.seq (callWhere_honest_given (I := Inputs) (O := Vector (Value 32) 8)
    (program := compress) (P := fun _ => True) (R := fun _ _ => True) (ps := bitsOf v)
    (compress_honest _ (below_ofVectors Inputs)) _ _ given ?_ (fun hpos => ?_)
    fun _ _ => trivial) (fun ⟨⟨_, block, _⟩, out⟩ c₁ h₁ hscope =>
      Honest.pure ?_ fun e he => ?_) (by simp)
  · rw [hgiven]
    exact below_tweakInputs hs ha (below_blockOf fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact below_constant _ _ _) 16
  · have h := argsGiven_prod (argsGiven_given hpos 0 (below_append hs ha))
      (argsGiven_prod (argsGiven_stepBlock c.frames v)
        (argsGiven_given (a := (Value.constant 64 0, Value.constant 32 16,
          Value.constant 32 tweakFlags)) hpos _ (by
            simp only [below_prod, below_value]
            exact ⟨below_constant _ _ _, below_constant _ _ _, below_constant _ _ _⟩)))
    rw [List.append_nil, List.nil_append] at h
    rw [hgiven]
    exact h
  · simp only [below_prod] at hscope
    obtain ⟨⟨-, hb, -⟩, hout⟩ := hscope
    refine ⟨below_of_getElem fun i hi => ?_, below_of_getElem fun i hi => ?_⟩
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact below_getElem hb _ _
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact below_getElem hout _ _
  · have hread : wordsOf e block = wordsOf e (blockOf [Value.constant 32 v[0].toNat,
        Value.constant 32 v[1].toNat, Value.constant 32 v[2].toNat,
        Value.constant 32 v[3].toNat]) := by
      have h := he.1.2
      rw [hgiven] at h
      exact congrArg (fun m => m.2.1) h
    have hword : ∀ (i : Nat) (hi : i < 16), wordOf e block[i] =
        wordOf e ([Value.constant 32 v[0].toNat, Value.constant 32 v[1].toNat,
          Value.constant 32 v[2].toNat, Value.constant 32 v[3].toNat].getD i
            (Value.constant 32 0)) := fun i hi => by
      rw [← getElem_wordsOf, hread, getElem_wordsOf]
      simp only [blockOf, Vector.getElem_ofFn]
    have hconst : ∀ m : BitVec 32, wordOf e (Value.constant 32 m.toNat) = m :=
      LawfulWires.read_constant (α := Value 32) e
    apply Vector.ext; intro i hi
    rw [getElem_wordsOf]
    match i, hi with
    | 0, _ => exact (hword 0 (by omega)).trans (hconst _)
    | 1, _ => exact (hword 1 (by omega)).trans (hconst _)
    | 2, _ => exact (hword 2 (by omega)).trans (hconst _)
    | 3, _ => exact (hword 3 (by omega)).trans (hconst _)

end Gadgets.Blake3
