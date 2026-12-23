import Epoch.Circuits.TransactionWithoutSpendAuthority
import Epoch.Proofs.Gadgets.Balance
import Epoch.Proofs.Gadgets.KeyedHash

/-!
# An Action's chip checks an Action

`action_spec`: whatever satisfies the chip holds an Action, whose nullifier and new commitment
are the chip's results, whose spent note is in the anchor's tree unless its value is zero, whose
values are zero unless enabled, and which moves the sums by its values (`ActionStep`).
`action_honest`: an honest prover can run the chip on any such Action.
-/

namespace TransactionWithoutSpendAuthority

open Arithmetization Gadgets Gadgets.Blake3 Transaction

/-! ## The zero-value rule -/

/-- Adding `2 ^ 64 - 1` to a 64-bit word carries if and only if the word is not zero. -/
theorem carry_iff (v : BitVec 64) :
    (v.setWidth 65 + BitVec.ofNat 65 (2 ^ 64 - 1)).getLsbD 64 = true ↔ v ≠ 0 := by
  have h := v.isLt
  have e : v ≠ 0 ↔ 1 ≤ v.toNat := by
    rw [ne_eq, ← BitVec.toNat_inj]
    exact Nat.one_le_iff_ne_zero.symm
  rw [e, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem isNonZero_spec (value : Value 64) :
    Spec (isNonZero value) fun r env => r.term.eval env 0 = true ↔ wordOf env value ≠ 0 := by
  unfold isNonZero
  refine Spec.seq (wrappingAdd_spec _ _ (by decide)) fun sum => Spec.pure fun env h => ?_
  have hv : wordOf env (value.place 0 64 0 65) = (wordOf env value).setWidth 65 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [wordOf, getLsbD_toWord, eval_place, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  rw [wordOf_constant, hv] at h
  rw [← carry_iff, ← h]
  simp [wordOf, eval_slice]

theorem isNonZero_honest (value : Value 64) {c : Counters} {pre : Env → Prop}
    (hv : value.term.Below c) :
    Honest (isNonZero value) c pre (fun r c' => r.term.Below c') fun _ _ => True := by
  unfold isNonZero
  exact Honest.seq (wrappingAdd_honest _ _ (by decide) (by scope) (by scope))
    fun sum c₁ h₁ hsum => Honest.pure (by scope) fun _ _ => trivial

/-- `assertZeroOrEqual value x y`: `value` is zero, or `x` and `y` are the same. -/
theorem assertZeroOrEqual_spec (value : Value 64) (x y : DigestValue) :
    Spec (assertZeroOrEqual value x y) fun _ env =>
      wordOf env value = 0 ∨ wordsOf env x = wordsOf env y := by
  unfold assertZeroOrEqual
  refine Spec.seq (isNonZero_spec value) fun nz =>
    Spec.seq (Spec.ofFnM (φ := fun (i : Fin 8) _ env => wordOf env (nz.broadcast 32) &&&
        wordOf env (x[i].xor y[i]) = 0) fun i => Spec.seq (own_spec x[i]) fun x' =>
      (assertAndZero_spec _ _).mono fun _ env h hx => ?_) fun _ =>
      Spec.pure fun env hrows hnz => ?_
  · rw [← h]
    congr 1
    refine toWord_congr fun k hk => ?_
    rw [eval_xor, eval_xor, hx.2 k hk]
  by_cases h : wordOf env value = 0
  · exact .inl h
  refine .inr (Vector.ext fun i hi => ?_)
  have hrow := hrows ⟨i, hi⟩
  rw [getElem_wordsOf, getElem_wordsOf]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have := congrArg (·.getLsbD k) hrow
  simp only [Fin.getElem_fin, wordOf, BitVec.getLsbD_and, getLsbD_toWord, eval_broadcast,
    eval_xor, hk, decide_true, Bool.true_and, hnz.mpr h] at this
  simp only [wordOf, getLsbD_toWord, hk, decide_true, Bool.true_and]
  simpa using this

theorem assertZeroOrEqual_honest (value : Value 64) (x y : DigestValue) {c : Counters}
    {pre : Env → Prop} (hv : value.term.Below c) (hx : Wires.Below c x) (hy : Wires.Below c y)
    (h : ∀ e, pre e → wordOf e value = 0 ∨ wordsOf e x = wordsOf e y) :
    Honest (assertZeroOrEqual value x y) c pre (fun _ _ => True) fun _ _ => True := by
  unfold assertZeroOrEqual
  refine Honest.seqSpec (isNonZero_honest value hv) (isNonZero_spec value) fun nz c₁ h₁ hnz =>
    Honest.seq (Honest.ofFnM (fun (_ : Unit) _ => True) (fun _ _ _ _ _ => trivial) c₁
      fun i c₂ h₂ => Honest.seqSpec (own_honest x[i] (by scope)) (own_spec x[i])
        fun x' c₃ h₃ hx' => assertAndZero_honest _ _ (by scope) (below_xor hx'.1 (by scope))
          fun e he => ?_)
      fun _ _ _ _ => Honest.pure trivial fun _ _ => trivial
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  obtain ⟨hown, -, he⟩ := he
  simp only [wordOf, BitVec.getLsbD_and, getLsbD_toWord, eval_broadcast, eval_xor, hk,
    decide_true, Bool.true_and, hown.2 k hk]
  rcases h e he.2.2 with hz | hxy
  · have : nz.term.eval e 0 = false := by
      cases hb : nz.term.eval e 0 with
      | false => rfl
      | true => exact absurd hz (he.1.mp hb)
    simp [this]
  · have := congrArg (fun v : Vector (BitVec 32) 8 => v[i.val].getLsbD k) hxy
    simp only [getElem_wordsOf, wordOf, getLsbD_toWord, hk, decide_true, Bool.true_and] at this
    simp [this]

/-! ## What an Action's chip means -/

/-- The commitment of the note Action `a` spends, derived from `ivk` and its private inputs. -/
def spentCommitment (ivk : Digest) (a : ActionWitness) : Digest :=
  Transaction.noteCommitment (Transaction.payingKey ivk a.diversifier) a.valueOld a.rhoOld a.rcmOld

/-- The spent note is in the tree of `anchor`, unless its value is zero. -/
def InTree (ivk anchor : Digest) (a : ActionWitness) : Prop :=
  a.valueOld = 0 ∨
    merkleRoot (spentCommitment ivk a) a.position.toNat a.siblings.toList = anchor

/-- The program's position bits are the bits of the position they hold. -/
theorem testBit_position (spent : SpentWords) (new : NewWords) (l : Nat) (h : l < 32) :
    (actionOf spent new).position.toNat.testBit l = ((Spent.path spent)[l]).2.getLsbD 0 := by
  rw [BitVec.testBit_toNat, actionOf, getLsbD_toWord]
  simp [h]

/-- The words of a layer of the path a spent note's private inputs hold. -/
theorem read_path {env : Env} {inputs : SpentInputs} {s : SpentWords}
    (hs : Wires.read env inputs = s) (l : Nat) (hl : l < 32) :
    (wordsOf env (Spent.path inputs)[l].1, wordOf env (Spent.path inputs)[l].2) =
      (Spent.path s)[l] := by
  have h : Wires.read env (Spent.path inputs) = Spent.path s := by rw [← hs]; rfl
  rw [← h]
  simp only [Wires.read, Vector.getElem_ofFn]
  rfl

/-- Values that hold the words `s` hold the parts of an Action's spent note: if the results of
the program's hashes are the hashes, the commitment is the note's, and the root is that above it
at its position. -/
theorem spent_of_read {env : Env} {d : Value 88} {value : Value 64} {rho rcm : DigestValue}
    {path : Vector (DigestValue × Value 1) 32} {s : SpentWords} (new : NewWords)
    (hs : Wires.read env ((d, value, rho, rcm, path) : SpentInputs) = s)
    {ivk apk cm root : DigestValue}
    (hapk : bytesOf env apk =
      Transaction.payingKey (bytesOf env ivk) (diversifierBytes (wordOf env d)))
    (hcm : bytesOf env cm = Transaction.noteCommitment (bytesOf env apk) (wordOf env value)
      (bytesOf env rho) (bytesOf env rcm))
    (hroot : ∀ pos : Nat, (∀ l (h : l < 32), pos.testBit l = path[l].2.term.eval env 0) →
      bytesOf env root = merkleRoot (bytesOf env cm) pos
        (List.ofFn fun l : Fin 32 => bytesOf env path[l].1)) :
    bytesOf env cm = spentCommitment (bytesOf env ivk) (actionOf s new) ∧
      bytesOf env root = merkleRoot (spentCommitment (bytesOf env ivk) (actionOf s new))
        (actionOf s new).position.toNat (actionOf s new).siblings.toList := by
  have hd : wordOf env d = s.1 := congrArg (·.1) hs
  have hv : wordOf env value = s.2.1 := congrArg (·.2.1) hs
  have hrho : wordsOf env rho = Spent.rho s := congrArg Spent.rho hs
  have hrcm : wordsOf env rcm = Spent.rcm s := congrArg Spent.rcm hs
  have hpath : ∀ (l : Nat) (hl : l < 32),
      (wordsOf env path[l].1, wordOf env path[l].2) = (Spent.path s)[l] := fun l hl => by
    have h := read_path hs l hl
    simp only [Spent.path] at h ⊢
    exact h
  have hspent : bytesOf env cm = spentCommitment (bytesOf env ivk) (actionOf s new) := by
    rw [hcm, hapk]
    simp only [bytesOf, hd, hv, hrho, hrcm, spentCommitment, actionOf]
  refine ⟨hspent, ?_⟩
  rw [← hspent, hroot (actionOf s new).position.toNat fun l hl => by
    rw [testBit_position _ _ l hl, ← hpath l hl]
    simp]
  congr 1
  refine List.ext_getElem (by simp) fun l h₁ h₂ => ?_
  have hl : l < 32 := by simpa using h₂
  simp only [List.getElem_ofFn, actionOf, Vector.getElem_toList, Vector.getElem_map,
    ← hpath l hl, Fin.getElem_fin]

/-- **The spent note**: its commitment is derived from the private inputs and `ivk`, and is in
the anchor's tree unless its value is zero. An Action holds them whatever note it makes. -/
theorem spentNote_spec (ivk anchor : DigestValue) :
    Spec (spentNote ivk anchor) fun r env => ∀ new : NewWords,
      bytesOf env r.2 =
          spentCommitment (bytesOf env ivk) (actionOf (Wires.read env r.1) new) ∧
        InTree (bytesOf env ivk) (bytesOf env anchor) (actionOf (Wires.read env r.1) new) := by
  unfold spentNote
  refine Spec.seq (Spec.true _) fun d => Spec.seq (Spec.true _) fun value =>
    Spec.seq (Spec.true _) fun rho => Spec.seq (Spec.true _) fun rcm =>
    Spec.seq (payingKey_spec ivk d) fun apk =>
    Spec.seq (noteCommitment_spec apk value rho rcm) fun cm =>
    Spec.seq (notePath_spec 32 cm) fun r => ?_
  obtain ⟨path, root⟩ := r
  refine Spec.seq (assertZeroOrEqual_spec value root anchor) fun _ =>
    Spec.pure fun env hanchor hroot hcm hapk _ _ _ _ new => ?_
  obtain ⟨s, hs⟩ : ∃ s : SpentWords,
      Wires.read env ((d, value, rho, rcm, path) : SpentInputs) = s := ⟨_, rfl⟩
  obtain ⟨hspent, htree⟩ := spent_of_read new hs hapk hcm hroot
  have hv : wordOf env value = s.2.1 := congrArg (·.2.1) hs
  show bytesOf env cm = spentCommitment (bytesOf env ivk) (actionOf (Wires.read env
      ((d, value, rho, rcm, path) : SpentInputs)) new) ∧ InTree (bytesOf env ivk)
    (bytesOf env anchor) (actionOf (Wires.read env
      ((d, value, rho, rcm, path) : SpentInputs)) new)
  rw [hs]
  exact ⟨hspent, hanchor.imp (fun h => hv.symm.trans h) fun h => by rw [← htree, bytesOf, h]⟩

/-- **The new note**: its commitment is derived from the private inputs and its `ρ`. -/
theorem newNote_spec (rho : DigestValue) :
    Spec (newNote rho) fun r env => ∀ spent : SpentWords,
      let a := actionOf spent (Wires.read env r.1)
      bytesOf env r.2 =
        Transaction.noteCommitment a.apkNew a.valueNew (bytesOf env rho) a.rcmNew := by
  unfold newNote
  exact Spec.seq (Spec.true _) fun apk => Spec.seq (Spec.true _) fun value =>
    Spec.seq (Spec.true _) fun rcm =>
    Spec.seq (noteCommitment_spec apk value rho rcm) fun cm =>
    Spec.pure fun env h _ _ _ _ => h

/-- What the chip shows of its inputs' digests, flags and sums, and of the Action, nullifier,
new commitment and sums it returns. -/
structure ActionStep (ivk nk anchor : Digest) (flags : BitVec 64) (sums : BitVec 128 × BitVec 128)
    (a : ActionWitness) (nf commitment : Digest) (sums' : BitVec 128 × BitVec 128) : Prop where
  /-- The spent note is in the anchor's tree, unless its value is zero. -/
  inTree : InTree ivk anchor a
  /-- The nullifier is the spent note's. -/
  nullifier : Transaction.nullifier nk (spentCommitment ivk a) = nf
  /-- The new commitment is of a note whose `ρ` is the nullifier. -/
  commitment : Transaction.noteCommitment a.apkNew a.valueNew nf a.rcmNew = commitment
  /-- Each value is zero unless its kind is enabled. -/
  enabled : Enabled flags a.valueOld a.valueNew
  /-- Each sum has its value added. -/
  sums : sums' = balanceNext sums (a.valueOld, a.valueNew)

/-- `ActionStep`, of what the chip's inputs and results mean. -/
def ActionMeans : Wires.Meaning ActionInputs → Wires.Meaning ActionOutputs → Prop
  | (ivk, nk, anchor, flags, sums), ((spent, new), (nf, commitment), sums') =>
    ActionStep (_root_.Blake3.digest ivk) (_root_.Blake3.digest nk) (_root_.Blake3.digest anchor)
      flags sums (actionOf spent new) (_root_.Blake3.digest nf) (_root_.Blake3.digest commitment)
      sums'

/-- **The Action's program** shows `ActionStep` of its inputs and results. -/
theorem action_spec (inputs : ActionInputs) :
    Spec (action inputs) fun out env =>
      ActionMeans (Wires.read env inputs) (Wires.read env out) := by
  obtain ⟨ivk, nk, anchor, flags, sums⟩ := inputs
  unfold action
  exact Spec.seq (spentNote_spec ivk anchor) fun ⟨spent, cm⟩ =>
    Spec.seq (nullifier_spec nk cm) fun nf =>
    Spec.seq (newNote_spec nf) fun ⟨new, cmNew⟩ =>
    Spec.seq (addValues_spec spent.2.1 new.2.1 sums.1 sums.2 flags) fun sums' =>
    Spec.pure fun env hsums hnew hnf hspent =>
      have hs := hspent (Wires.read env new)
      ⟨hs.2, (congrArg (Transaction.nullifier (bytesOf env nk)) hs.1.symm).trans hnf.symm,
        (hnew (Wires.read env spent)).symm, hsums.2, hsums.1⟩

/-! ## An honest prover can run it -/

/-- An Action's words are its own. -/
theorem actionOf_words (a : ActionWitness) : actionOf (spentWords a) (newWords a) = a := by
  obtain ⟨d, vOld, rho, rcm, position, siblings, apkNew, vNew, rcmNew⟩ := a
  simp only [actionOf, spentWords, newWords, _root_.Blake3.digest_keyWords,
    ActionWitness.mk.injEq, true_and, and_true]
  refine ⟨diversifierBytes_word d, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro l hl
    simp [hl]
  · apply Vector.ext; intro l hl
    simp [_root_.Blake3.digest_keyWords]

/-- A digest's words, as the bits of private inputs. -/
theorem bits_digest (X : Vector (BitVec 32) 8) :
    Wires.bits (α := DigestValue) X = bitsOf X :=
  flatten_ofFn_singleton fun i : Fin 8 => fun j => X[i].getLsbD j

/-- The private inputs of a Merkle path, as the bits of its words. -/
theorem bits_path (path : Vector (Vector (BitVec 32) 8 × BitVec 1) 32) :
    Wires.bits (α := Vector (DigestValue × Value 1) 32) path =
      pathInputs (path.map (·.1)) (path.map (·.2)) := by
  simp only [pathInputs, ← bits_digest]
  show (List.ofFn fun i : Fin 32 => _).flatten = _
  congr 2
  funext l
  simp [Wires.bits]

/-- Values that hold a digest's words, one by one, hold them. -/
theorem wordsOf_eq {e : Env} {v : DigestValue} {X : Vector (BitVec 32) 8}
    (h : ∀ (i : Nat) (hi : i < 8), wordOf e v[i] = X[i]) : wordsOf e v = X :=
  Vector.ext fun i hi => by rw [getElem_wordsOf]; exact h i hi

/-- The private inputs of the note spent, in the order the program takes them. -/
theorem bits_spent (s : SpentWords) :
    Wires.bits (α := SpentInputs) s =
      [fun i => s.1.getLsbD i] ++ ([fun i => s.2.1.getLsbD i] ++ (bitsOf (Spent.rho s) ++
        (bitsOf (Spent.rcm s) ++
          pathInputs ((Spent.path s).map (·.1)) ((Spent.path s).map (·.2))))) := by
  rw [← bits_digest, ← bits_digest, ← bits_path]
  rfl

/-- Values that hold the words of a spent note, one by one, hold them. -/
theorem read_spent {e : Env} {d : Value 88} {value : Value 64} {rho rcm : DigestValue}
    {path : Vector (DigestValue × Value 1) 32} {s : SpentWords}
    (hd : wordOf e d = s.1) (hv : wordOf e value = s.2.1)
    (hrho : ∀ (i : Nat) (h : i < 8), wordOf e rho[i] = (Spent.rho s)[i])
    (hrcm : ∀ (i : Nat) (h : i < 8), wordOf e rcm[i] = (Spent.rcm s)[i])
    (hpath : ∀ l : Fin 32, wordsOf e path[l].1 = ((Spent.path s).map (·.1))[l] ∧
      wordOf e path[l].2 = ((Spent.path s).map (·.2))[l]) :
    Wires.read e ((d, value, rho, rcm, path) : SpentInputs) = s :=
  Prod.ext hd (Prod.ext hv (Prod.ext (wordsOf_eq hrho) (Prod.ext (wordsOf_eq hrcm)
    (Vector.ext fun l hl => by
      have h := hpath ⟨l, hl⟩
      simp only [Fin.getElem_fin, Vector.getElem_map] at h
      exact (Vector.getElem_ofFn _).trans (Prod.ext h.1 h.2)))))

/-- **An honest prover can take the spent note's inputs** `s`, if the note is in the tree unless
its value is zero. -/
theorem spentNote_honest (s : SpentWords) (new : NewWords) (ivk anchor : DigestValue)
    {c : Counters} {pre : Env → Prop} (hivk : Wires.Below c ivk) (hanchor : Wires.Below c anchor)
    (hpre : ∀ e, pre e → InTree (bytesOf e ivk) (bytesOf e anchor) (actionOf s new)) :
    Honest (spentNote ivk anchor) c pre (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => Wires.read e r.1 = s) (Wires.bits (α := SpentInputs) s) := by
  rw [bits_spent]
  unfold spentNote
  refine Honest.seq (privateInput_honest 88 s.1) fun d c₁ h₁ hd =>
    Honest.seq (privateInput_honest 64 s.2.1) fun value c₂ h₂ hv =>
    Honest.seq (privateInputs_honest 8 32 (Spent.rho s)) fun rho c₃ h₃ hrho =>
    Honest.seq (privateInputs_honest 8 32 (Spent.rcm s)) fun rcm c₄ h₄ hrcm =>
    Honest.seqSpec (ps₁ := []) (payingKey_honest ivk d (by scope) (by scope))
      (payingKey_spec ivk d) fun apk c₅ h₅ hapk =>
    Honest.seqSpec (ps₁ := []) (noteCommitment_honest apk value rho rcm (by scope) (by scope)
      (by scope) (by scope)) (noteCommitment_spec apk value rho rcm) fun cm c₆ h₆ hcm =>
    Honest.seqSpec (notePath_honest ((Spent.path s).map (·.1)) ((Spent.path s).map (·.2)) cm hcm)
      (notePath_spec 32 cm) (fun ⟨path, root⟩ c₇ h₇ hroot =>
    Honest.seq (assertZeroOrEqual_honest value root anchor (by scope) hroot.2 (by scope)
      fun e he => ?_) fun _ c₈ h₈ _ => Honest.pure ?_ fun e he => ?_)
    (List.append_nil _).symm
  · obtain ⟨hroot, hpath, hcm, -, hapk, -, hrcm, hrho, hv, hd, hp⟩ := he
    have hs := read_spent hd hv hrho hrcm hpath
    obtain ⟨-, htree⟩ := spent_of_read new hs hapk hcm hroot
    refine (hpre e hp).imp (fun h => hv.trans h) fun h => ?_
    have h := htree.trans h
    rw [← _root_.Blake3.keyWords_digest (wordsOf e root),
      ← _root_.Blake3.keyWords_digest (wordsOf e anchor)]
    exact congrArg _ h
  · simp only [below_prod, below_value]
    exact ⟨⟨by scope, by scope, by scope, by scope,
      (below_vector _).mpr fun l hl => (hroot.1 ⟨l, hl⟩).mono h₈⟩, by scope⟩
  · obtain ⟨-, hroot, hpath, hcm, -, hapk, -, hrcm, hrho, hv, hd, hp⟩ := he
    exact read_spent hd hv hrho hrcm hpath

/-- The private inputs of the new note, in the order the program takes them. -/
theorem bits_new (n : NewWords) :
    Wires.bits (α := NewInputs) n =
      bitsOf n.1 ++ ([fun i => n.2.1.getLsbD i] ++ bitsOf n.2.2) := by
  rw [← bits_digest, ← bits_digest]
  rfl

theorem newNote_honest (n : NewWords) (rho : DigestValue) {c : Counters} {pre : Env → Prop}
    (hrho : Wires.Below c rho) :
    Honest (newNote rho) c pre (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => Wires.read e r.1 = n) (Wires.bits (α := NewInputs) n) := by
  rw [bits_new]
  unfold newNote
  refine Honest.seq (privateInputs_honest 8 32 n.1) fun apk c₁ h₁ hapk =>
    Honest.seq (privateInput_honest 64 n.2.1) fun value c₂ h₂ hv =>
    Honest.seq (privateInputs_honest 8 32 n.2.2) (fun rcm c₃ h₃ hrcm =>
    Honest.seq (noteCommitment_honest apk value rho rcm (by scope) (by scope) (by scope)
      (by scope)) fun cm c₄ h₄ hcm => Honest.pure ?_ fun e he => ?_)
    (List.append_nil _).symm
  · simp only [below_prod, below_value]
    exact ⟨⟨by scope, by scope, by scope⟩, by scope⟩
  · obtain ⟨-, hrcm, hv, hapk, -⟩ := he
    exact Prod.ext (wordsOf_eq hapk) (Prod.ext hv (wordsOf_eq hrcm))

/-- What an honest prover needs of the chip's inputs to run it on Action `a`: its spent note is
in the tree unless its value is zero, and its values are zero unless enabled. -/
def ActionReady (a : ActionWitness) : Wires.Meaning ActionInputs → Prop
  | (ivk, _, anchor, flags, _) =>
    InTree (_root_.Blake3.digest ivk) (_root_.Blake3.digest anchor) a ∧
      Enabled flags a.valueOld a.valueNew

/-- **An honest prover can run the Action's program** on any Action the chip's inputs are
ready for, and it returns that Action's private inputs. -/
theorem action_honest (a : ActionWitness) (inputs : ActionInputs) {c : Counters}
    {pre : Env → Prop} (hin : Wires.Below c inputs)
    (hpre : ∀ e, pre e → ActionReady a (Wires.read e inputs)) :
    Honest (action inputs) c pre (fun r c' => Wires.Below c' r)
      (fun r e => Wires.read e r.1.1 = spentWords a ∧ Wires.read e r.1.2 = newWords a)
      (actionInputs a) := by
  obtain ⟨ivk, nk, anchor, flags, sums⟩ := inputs
  simp only [below_prod, below_value] at hin
  obtain ⟨hivk, hnk, hanchor, hflags, hso, hsn⟩ := hin
  have hready : ∀ e, pre e → InTree (bytesOf e ivk) (bytesOf e anchor) a ∧
      Enabled (wordOf e flags) a.valueOld a.valueNew := hpre
  unfold action actionInputs
  refine Honest.seq (spentNote_honest (spentWords a) (newWords a) ivk anchor hivk hanchor
      fun e he => by rw [actionOf_words]; exact (hready e he).1) (fun ⟨spent, cm⟩ c₁ h₁ hs =>
    Honest.seq (ps₁ := []) (nullifier_honest nk cm (by scope) hs.2) fun nf c₂ h₂ hnf =>
    Honest.seq (newNote_honest (newWords a) nf hnf) (fun ⟨new, cmNew⟩ c₃ h₃ hn =>
    Honest.seq (addValues_honest spent.2.1 new.2.1 sums.1 sums.2 flags ?_ ?_ (by scope)
      (by scope) (by scope) fun e he => ?_) fun sums' c₄ h₄ hsums =>
    Honest.pure ?_ fun e he => ?_) (List.append_nil _).symm)
  · have := hs.1
    simp only [below_prod, below_value] at this
    exact this.2.1.mono (Counters.le_trans h₂ h₃)
  · have := hn.1
    simp only [below_prod, below_value] at this
    exact this.2.1
  · obtain ⟨hnew, -, hspent, hp⟩ := he
    have h₁ : wordOf e spent.2.1 = a.valueOld := congrArg (·.2.1) hspent
    have h₂ : wordOf e new.2.1 = a.valueNew := congrArg (·.2.1) hnew
    rw [h₁, h₂]
    exact (hready e hp).2
  · exact (below_prod _).mpr ⟨(below_prod _).mpr
        ⟨hs.1.mono (Counters.le_trans h₂ (Counters.le_trans h₃ h₄)), hn.1.mono h₄⟩,
      (below_prod _).mpr ⟨(below_prod _).mpr ⟨by scope, hn.2.mono h₄⟩,
        (below_prod _).mpr ⟨(below_value _).mpr hsums.1, (below_value _).mpr hsums.2⟩⟩⟩
  · obtain ⟨-, hnew, -, hspent, -⟩ := he
    exact ⟨hspent, hnew⟩

end TransactionWithoutSpendAuthority
