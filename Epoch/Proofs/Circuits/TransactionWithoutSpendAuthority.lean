import Epoch.Proofs.Arithmetization.Compiled
import Epoch.Proofs.Arithmetization.Complete
import Epoch.Proofs.Arithmetization.Reads
import Epoch.Proofs.Arithmetization.Sound
import Epoch.Proofs.Circuits.Held

/-!
# The transaction's circuit, without spend authority, checks its relation

**No spend is authorized by what is proved here**: the specification's relation has a signature
by `ak` over `sighash`, which `Relation` leaves out, so the circuit accepts any `sighash`.

For fewer than `2 ^ 63` Actions, whatever satisfies the chip system the circuit compiles to holds
a witness of the statement whose public words it is satisfied on, and it is satisfied on no other
words (`relation_of_holds`, `public_encodes`); and of every statement and witness in the relation,
some satisfying vector holds the witness (`holds`). `decodes` is the two together, of the system
as it is exported.

Soundness is the program's specification (`program_spec`) and the compiler's soundness;
completeness is an honest prover's run of the program (`program_honest`) and the compiler's
completeness. Nothing is evaluated.
-/

namespace TransactionWithoutSpendAuthority

open Arithmetization Gadgets Gadgets.Blake3 Transaction

variable {N : Nat}

/-! ## The public words -/

/-- The public words, in this environment, are the statement's. -/
def PublicsAre (env : Env) (publics : Vector (Value 64) (publicWordCount N))
    (x : Statement N) : Prop :=
  ∀ j : Fin (publicWordCount N), wordOf env publics[j] = encodePublic x j

/-- A word of the bytes eight values hold is the join of two of them. -/
theorem digestWord_bytesOf (env : Env) (v : DigestValue) (j : Fin 4) :
    digestWord (bytesOf env v) j =
      joined (wordOf env v[2 * j.val]) (wordOf env v[2 * j.val + 1]) := by
  simp only [digestWord, bytesOf, _root_.Blake3.keyWords_digest, getElem_wordsOf]

/-- The bytes of the halves of four words are the words' bytes. -/
theorem digestWord_splitWords (env : Env) (words : Vector (Value 64) 4) (j : Fin 4) :
    digestWord (bytesOf env (splitWords words)) j = wordOf env words[j] := by
  have h₀ : 2 * j.val / 2 = j.val := by omega
  have h₁ : (2 * j.val + 1) / 2 = j.val := by omega
  rw [digestWord_bytesOf]
  simp only [splitWords, Vector.getElem_ofFn, h₀, h₁, show 2 * j.val % 2 = 0 by omega,
    show (2 * j.val + 1) % 2 = 1 by omega]
  rw [wordOf_slice env _ (by decide), wordOf_slice env _ (by decide)]
  exact joined_halves _

theorem PublicsAre.word {env : Env} {publics : Vector (Value 64) (publicWordCount N)}
    {x : Statement N} (h : PublicsAre env publics x) (first : Nat)
    (hf : first + 4 ≤ publicWordCount N) (j : Fin 4) :
    wordOf env (publicDigest publics first hf)[j] =
      encodePublic x ⟨first + j.val, by omega⟩ := by
  rw [← h ⟨first + j.val, by omega⟩]
  simp only [publicDigest, Fin.getElem_fin, Vector.getElem_ofFn]

theorem PublicsAre.anchor {env : Env} {publics : Vector (Value 64) (publicWordCount N)}
    {x : Statement N} (h : PublicsAre env publics x) (hf : 4 + 4 ≤ publicWordCount N) :
    bytesOf env (splitWords (publicDigest publics 4 hf)) = x.anchor :=
  digestWord_inj fun j => by rw [digestWord_splitWords, h.word, encodePublic_anchor]

theorem PublicsAre.balance {env : Env} {publics : Vector (Value 64) (publicWordCount N)}
    {x : Statement N} (h : PublicsAre env publics x) :
    wordOf env (balanceWord publics) = x.valueBalance :=
  (h ⟨8, by unfold publicWordCount; omega⟩).trans (encodePublic_balance x)

theorem PublicsAre.flags {env : Env} {publics : Vector (Value 64) (publicWordCount N)}
    {x : Statement N} (h : PublicsAre env publics x) :
    wordOf env (flagsWord publics) = flagsOf x.enableSpends x.enableOutputs :=
  (h ⟨9, by unfold publicWordCount; omega⟩).trans (encodePublic_flags x)

/-- Each value is zero unless its kind is enabled, of the word of a statement's flags. -/
theorem enabled_flagsOf (spends outputs : Bool) (old new : BitVec 64) :
    Enabled (flagsOf spends outputs) old new ↔
      (old = 0 ∨ spends = true) ∧ (new = 0 ∨ outputs = true) := by
  have h₀ : (flagsOf spends outputs).extractLsb' 0 1 = 1 ↔ spends = true := by
    cases spends <;> cases outputs <;> decide
  have h₁ : (flagsOf spends outputs).extractLsb' 1 1 = 1 ↔ outputs = true := by
    cases spends <;> cases outputs <;> decide
  rw [Enabled, h₀, h₁, or_comm, or_comm (a := outputs = true)]

/-! ## Soundness -/

/-- The Action whose private inputs an Action's handles hold. -/
def heldAction (env : Env) (p : ActionPrivate) : ActionWitness :=
  actionOf (Wires.read env p.1) (Wires.read env p.2)

/-- What Action `i`'s step shows of the Action it holds, with the public words as they are. -/
structure ActionShown (env : Env) (publics : Vector (Value 64) (publicWordCount N))
    (ivk nk : Digest) (i : Fin N) (a : ActionWitness) : Prop where
  /-- The spent note is in the anchor's tree, unless its value is zero. -/
  inTree : InTree ivk (bytesOf env (splitWords
    (publicDigest publics 4 (by unfold publicWordCount; omega)))) a
  /-- The public nullifier is the spent note's. -/
  nullifier : ∀ j : Fin 4,
    wordOf env (publicDigest publics (10 + 8 * i.val) (by unfold publicWordCount; omega))[j] =
      digestWord (Transaction.nullifier nk (spentCommitment ivk a)) j
  /-- The public new commitment is of a note whose `ρ` is the nullifier. -/
  commitment : ∀ j : Fin 4,
    wordOf env (publicDigest publics (14 + 8 * i.val) (by unfold publicWordCount; omega))[j] =
      digestWord (Transaction.noteCommitment a.apkNew a.valueNew
        (Transaction.nullifier nk (spentCommitment ivk a)) a.rcmNew) j
  /-- Each value is zero unless its kind is enabled. -/
  enabled : Enabled (wordOf env (flagsWord publics)) a.valueOld a.valueNew

/-- On a statement's public words, what a step shows is the relation of its Action. -/
theorem ActionShown.holds {env : Env} {publics : Vector (Value 64) (publicWordCount N)}
    {x : Statement N} (hx : PublicsAre env publics x) {ivk nk : Digest} {i : Fin N}
    {a : ActionWitness} (h : ActionShown env publics ivk nk i a) : ActionHolds x ivk nk i a := by
  have hnf : Transaction.nullifier nk (spentCommitment ivk a) = x.nullifiers[i] :=
    digestWord_inj fun j => by rw [← h.nullifier, hx.word, encodePublic_nullifier]
  have hcm : Transaction.noteCommitment a.apkNew a.valueNew
      (Transaction.nullifier nk (spentCommitment ivk a)) a.rcmNew = x.newCommitments[i] :=
    digestWord_inj fun j => by rw [← h.commitment, hx.word, encodePublic_commitment]
  have htree := h.inTree
  rw [hx.anchor] at htree
  have henabled := h.enabled
  rw [hx.flags, enabled_flagsOf] at henabled
  exact ⟨htree, hnf, hnf ▸ hcm, henabled⟩

/-- What a pair of sums means. -/
def sumsOf (sums : Value 128 × Value 128) (env : Env) : BitVec 128 × BitVec 128 :=
  (wordOf env sums.1, wordOf env sums.2)

/-- **A step of the root** shows its Action, and adds its values to the sums. -/
theorem actionStep_spec (publics : Vector (Value 64) (publicWordCount N))
    (ivk nk : DigestValue) (i : Fin N) (sums : Value 128 × Value 128) :
    Spec (actionStep publics ivk nk i sums) fun r env =>
      sumsOf r.2 env = balanceNext (sumsOf sums env)
          ((heldAction env r.1).valueOld, (heldAction env r.1).valueNew) ∧
        ActionShown env publics (bytesOf env ivk) (bytesOf env nk) i (heldAction env r.1) := by
  unfold actionStep
  refine Spec.seq (call_spec action_spec "action" _) fun ⟨inputs, ⟨nf, cm⟩, sums'⟩ =>
    Spec.seq (assertPublicWords_spec nf _) fun _ =>
    Spec.seq (assertPublicWords_spec cm _) fun _ => Spec.pure fun env hcm hnf hstep => ?_
  have hstep : ActionStep (bytesOf env ivk) (bytesOf env nk) (bytesOf env (splitWords
      (publicDigest publics 4 (by unfold publicWordCount; omega))))
      (wordOf env (flagsWord publics)) (sumsOf sums env) (heldAction env inputs) (bytesOf env nf)
      (bytesOf env cm) (sumsOf sums' env) := hstep
  refine ⟨hstep.sums, hstep.inTree, fun j => ?_, fun j => ?_, hstep.enabled⟩
  · rw [hstep.nullifier, digestWord_bytesOf]
    exact hnf j
  · rw [hstep.nullifier, hstep.commitment, digestWord_bytesOf]
    exact hcm j

/-- The values of the Actions, a pair each. -/
def valuesOf (actions : Vector ActionWitness N) : List (BitVec 64 × BitVec 64) :=
  actions.toList.map fun a => (a.valueOld, a.valueNew)

/-- The Actions the handles hold. -/
def heldActions (env : Env) (actions : Vector ActionPrivate N) : Vector ActionWitness N :=
  Vector.ofFn fun i => heldAction env actions[i]

theorem valuesOf_held (env : Env) (actions : Vector ActionPrivate N) :
    valuesOf (heldActions env actions) = List.ofFn fun i : Fin N =>
      ((heldAction env actions[i]).valueOld, (heldAction env actions[i]).valueNew) := by
  simp only [valuesOf, heldActions, Vector.toList_ofFn, List.map_ofFn]
  rfl

/-- The chain of steps: the sums it ends with, and what each step shows. -/
theorem actionSteps_spec (publics : Vector (Value 64) (publicWordCount N))
    (ivk nk : DigestValue) (init : Value 128 × Value 128) :
    Spec (chainM (actionStep publics ivk nk) init) fun r env =>
      sumsOf r.2 env = (valuesOf (heldActions env r.1)).foldl balanceNext (sumsOf init env) ∧
        ∀ i : Fin N, ActionShown env publics (bytesOf env ivk) (bytesOf env nk) i
          (heldAction env r.1[i]) :=
  (Spec.chainM sumsOf balanceNext
    (fun _ p env => ((heldAction env p).valueOld, (heldAction env p).valueNew))
    (fun i p env => ActionShown env publics (bytesOf env ivk) (bytesOf env nk) i
      (heldAction env p))
    (actionStep_spec publics ivk nk) init).mono fun r env h => by
      rw [valuesOf_held]; exact h

/-- **What the program shows.** In every environment its log holds in, the word of flags is zero
above its two flags, each step shows its Action, with `ivk` derived from `ak` and `nk`, and the
sums of the balance end equal. -/
theorem program_spec (N : Nat) (publics : Vector (Value 64) (publicWordCount N)) :
    Spec (program N publics) fun h env =>
      (wordOf env (flagsWord publics)).extractLsb' 2 62 = 0 ∧
      (∀ i : Fin N, ActionShown env publics
        (Transaction.incomingViewingKey (bytesOf env h.ak) (bytesOf env h.nk)) (bytesOf env h.nk)
        i (heldAction env h.actions[i])) ∧
      (balanceEnds (wordOf env (balanceWord publics))
          (valuesOf (heldActions env h.actions))).1 =
        (balanceEnds (wordOf env (balanceWord publics))
          (valuesOf (heldActions env h.actions))).2 := by
  unfold program
  refine Spec.seq (assertFlags_spec _) fun _ => Spec.seq (Spec.true _) fun ak =>
    Spec.seq (Spec.true _) fun nk => Spec.seq (incomingViewingKey_spec ak nk) fun ivk =>
    Spec.seq (actionSteps_spec publics ivk nk _) fun ⟨actions, sums⟩ =>
    Spec.seq (assertEqual_spec sums.1 sums.2) fun _ => Spec.seq (Spec.true _) fun _ =>
    Spec.pure fun env _ heq hchain hivk _ _ hflags => ⟨hflags, ?_, ?_⟩
  · rw [← hivk]
    exact hchain.2
  · have hsums := hchain.1
    rw [show sumsOf (startSums (balanceWord publics)) env = _ from wordOf_start env _] at hsums
    rw [balanceEnds, ← hsums]
    exact heq

theorem extract_eq (N : Nat) (env : Env) : extract N env =
    ⟨bytesOf env (handles N).ak, bytesOf env (handles N).nk,
      heldActions env (handles N).actions⟩ := rfl

/-- What the program shows, of its handles. -/
theorem handles_spec (env : Env)
    (hlog : Entry.HoldsAll env ((program N (publicValues (publicWordCount N))).run
      (Circuit.start (publicWordCount N))).2.2) :
    let publics := publicValues (publicWordCount N)
    let w := extract N env
    (wordOf env (flagsWord publics)).extractLsb' 2 62 = 0 ∧
      (∀ i : Fin N, ActionShown env publics (Transaction.incomingViewingKey w.ak w.nk) w.nk i
        w.actions[i]) ∧
      (balanceEnds (wordOf env (balanceWord publics)) (valuesOf w.actions)).1 =
        (balanceEnds (wordOf env (balanceWord publics)) (valuesOf w.actions)).2 := by
  have h := program_spec N (publicValues (publicWordCount N)) (Circuit.start _) env hlog
  rw [← handles_eq] at h
  refine ⟨h.1, fun i => ?_, h.2.2⟩
  have hi : (extract N env).actions[i] = heldAction env (handles N).actions[i] := by
    simp only [extract_eq, heldActions, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [hi]
  exact h.2.1 i

/-- The value balance, as the sums of the pairs of values. -/
theorem balance_valuesOf (x : Statement N) (w : Witness N) :
    ValueBalanceHolds x w ↔
      (((valuesOf w.actions).map (·.1.toNat)).sum : Int) -
        (((valuesOf w.actions).map (·.2.toNat)).sum : Int) = x.valueBalance.toInt := by
  simp only [ValueBalanceHolds, valuesOf, List.map_map]
  rfl

/-- In an environment where the public words are a statement's and the program's log holds, the
program's handles hold a witness in the relation with the statement. -/
theorem relation_of_holds (hN : N < 2 ^ 63) (x : Statement N) (env : Env)
    (hx : PublicsAre env (publicValues (publicWordCount N)) x)
    (hlog : Entry.HoldsAll env ((program N (publicValues (publicWordCount N))).run
      (Circuit.start (publicWordCount N))).2.2) :
    Relation N x (extract N env) := by
  obtain ⟨-, hactions, hsums⟩ := handles_spec env hlog
  rw [hx.balance] at hsums
  exact ⟨fun i => (hactions i).holds hx, (balance_valuesOf _ _).mpr
    (balance_of_ends _ _ (by simpa [valuesOf] using hN) hsums)⟩

/-! ## Completeness -/

/-- The handles hold Action `a`'s private inputs. -/
def Holds (e : Env) (p : ActionPrivate) (a : ActionWitness) : Prop :=
  Wires.read e p.1 = spentWords a ∧ Wires.read e p.2 = newWords a

theorem Holds.held {e : Env} {p : ActionPrivate} {a : ActionWitness} (h : Holds e p a) :
    heldAction e p = a := by
  rw [heldAction, h.1, h.2, actionOf_words]

/-- The outputs of an Action's chip hold Action `a`'s private inputs. -/
def OutputsHold (a : ActionWitness) (_ : Wires.Meaning ActionInputs)
    (o : Wires.Meaning ActionOutputs) : Prop :=
  o.1.1 = spentWords a ∧ o.1.2 = newWords a

/-- An honest prover can run the root's call of the chip. -/
theorem callAction_honest (a : ActionWitness) (args : ActionInputs) {c : Counters}
    {pre : Env → Prop} (hargs : Wires.Below c args)
    (hpre : ∀ e, pre e → ActionReady a (Wires.read e args)) :
    Honest (call actionChip args) c pre (fun r c' => Wires.Below c' r)
      (fun r e => Holds e r.1 a) (actionInputs a) :=
  call_honest (P := ActionReady a) (R := OutputsHold a)
    (action_honest a _ (below_ofVectors ActionInputs) fun _ h => h) "action" args hargs hpre

theorem below_publicDigest {publics : Vector (Value 64) (publicWordCount N)} {c : Counters}
    (hpub : ∀ (j : Nat) (h : j < publicWordCount N), publics[j].term.Below c) (first : Nat)
    (hf : first + 4 ≤ publicWordCount N) :
    Wires.Below c (splitWords (publicDigest publics first hf)) :=
  below_of_getElem fun k hk => by
    simp only [splitWords, publicDigest, Vector.getElem_ofFn]
    exact below_slice (hpub _ _) _ _

/-- What a step of the root shows of the results of its call of the chip. -/
theorem callAction_spec (publics : Vector (Value 64) (publicWordCount N))
    (ivk nk : DigestValue) (sums : Value 128 × Value 128) :
    Spec (call actionChip (ivk, nk, splitWords
        (publicDigest publics 4 (by unfold publicWordCount; omega)), flagsWord publics, sums))
      fun (inputs, (nf, cm), sums') env => ActionStep (bytesOf env ivk) (bytesOf env nk)
        (bytesOf env (splitWords (publicDigest publics 4 (by unfold publicWordCount; omega))))
        (wordOf env (flagsWord publics)) (sumsOf sums env) (heldAction env inputs)
        (bytesOf env nf) (bytesOf env cm) (sumsOf sums' env) :=
  call_spec action_spec "action" _

/-- **An honest prover can run a step** of the root on an Action whose relations hold. -/
theorem actionStep_honest (publics : Vector (Value 64) (publicWordCount N))
    (ivk nk : DigestValue) (i : Fin N) (sums : Value 128 × Value 128) (x : Statement N)
    (a : ActionWitness) {c : Counters} {pre : Env → Prop}
    (hpub : ∀ (j : Nat) (h : j < publicWordCount N), publics[j].term.Below c)
    (hivk : Wires.Below c ivk) (hnk : Wires.Below c nk) (hsums : Wires.Below c sums)
    (hpre : ∀ e, pre e → PublicsAre e publics x ∧
      ActionHolds x (bytesOf e ivk) (bytesOf e nk) i a) :
    Honest (actionStep publics ivk nk i sums) c pre
      (fun r c' => True ∧ Wires.Below c' r.2) (fun r e => Holds e r.1 a) (actionInputs a) := by
  unfold actionStep
  refine Honest.seqSpec (callAction_honest a _ ?_ fun e he => ?_)
    (callAction_spec publics ivk nk sums) (fun ⟨inputs, ⟨nf, cm⟩, sums'⟩ c₁ h₁ hs =>
      Honest.seq (ps₁ := []) (assertPublicWords_honest nf _ fun e he j => ?_) fun _ c₂ h₂ _ =>
      Honest.seq (ps₁ := []) (assertPublicWords_honest cm _ fun e he j => ?_) fun _ c₃ h₃ _ =>
      Honest.pure ⟨trivial, ?_⟩ fun e ⟨_, _, _, hholds, _⟩ => hholds) (List.append_nil _).symm
  · exact (below_prod _).mpr ⟨hivk, (below_prod _).mpr ⟨hnk, (below_prod _).mpr
      ⟨below_publicDigest hpub _ _, (below_prod _).mpr ⟨(below_value _).mpr (hpub 9 _), hsums⟩⟩⟩⟩
  · obtain ⟨hx, htree, -, -, henabled⟩ := hpre e he
    have h₁ : InTree (bytesOf e ivk) (bytesOf e (splitWords
        (publicDigest publics 4 (by unfold publicWordCount; omega)))) a := by
      rw [hx.anchor]; exact htree
    have h₂ : Enabled (wordOf e (flagsWord publics)) a.valueOld a.valueNew := by
      rw [hx.flags, enabled_flagsOf]; exact henabled
    exact ⟨h₁, h₂⟩
  · obtain ⟨hstep, hholds, hp⟩ := he
    obtain ⟨hx, -, hnf, -, -⟩ := hpre e hp
    have h := hstep.nullifier
    rw [hholds.held] at h
    rw [hx.word, encodePublic_nullifier, ← digestWord_bytesOf, ← h]
    exact congrArg (digestWord · j) hnf.symm
  · obtain ⟨-, hstep, hholds, hp⟩ := he
    obtain ⟨hx, -, hnf, hcm, -⟩ := hpre e hp
    have h := hstep.nullifier
    have h' := hstep.commitment
    rw [hholds.held] at h h'
    have hnf' : bytesOf e nf = x.nullifiers[i] := h.symm.trans hnf
    rw [hx.word, encodePublic_commitment, ← digestWord_bytesOf, ← h']
    exact congrArg (digestWord · j) ((congrArg
      (Transaction.noteCommitment a.apkNew a.valueNew · a.rcmNew) hnf').trans hcm).symm
  · exact ((below_prod _).mp ((below_prod _).mp hs).2).2.mono (Counters.le_trans h₂ h₃)

theorem pad_honest (count : Nat) {c : Counters} {pre : Env → Prop} :
    Honest (pad count) c pre (fun _ _ => True) fun _ _ => True := by
  unfold pad
  exact Honest.seq (Honest.ofFnM (fun (_ : Unit) _ => True) (fun _ _ _ _ _ => trivial) c
    fun _ c₁ _ => assertZero_honest _ fun e _ i _ => by simp [eval_constant])
    fun _ _ _ _ => Honest.pure trivial fun _ _ => trivial

/-- Eight values that hold the words of 32 bytes hold the bytes. -/
theorem bytesOf_eq {e : Env} {v : DigestValue} {d : Digest}
    (h : ∀ (i : Nat) (hi : i < 8), wordOf e v[i] = (_root_.Blake3.keyWords d)[i]) :
    bytesOf e v = d := by
  rw [bytesOf, wordsOf_eq h, _root_.Blake3.digest_keyWords]

/-- What the handles hold after an honest run on witness `w`. -/
structure HandlesHold (e : Env) (h : Handles N) (w : Witness N) : Prop where
  /-- `ak`. -/
  ak : bytesOf e h.ak = w.ak
  /-- `nk`. -/
  nk : bytesOf e h.nk = w.nk
  /-- Each Action's private inputs. -/
  actions : ∀ i : Fin N, Holds e h.actions[i] w.actions[i]

theorem heldActions_eq {e : Env} {actions : Vector ActionPrivate N}
    {w : Vector ActionWitness N} (h : ∀ i : Fin N, Holds e actions[i] w[i]) :
    heldActions e actions = w :=
  Vector.ext fun i hi => by
    simp only [heldActions, Vector.getElem_ofFn]
    exact (h ⟨i, hi⟩).held

/-- **An honest prover can run the program.** With the public words a statement's, and a witness
in the relation with it, witness generation on the witness's private inputs fills the program's
vectors so that its log holds. -/
theorem program_honest (x : Statement N) (w : Witness N) (hrel : Relation N x w) :
    Honest (program N (publicValues (publicWordCount N))) (Circuit.start (publicWordCount N))
      (fun e => PublicsAre e (publicValues (publicWordCount N)) x) (fun _ _ => True)
      (fun h e => HandlesHold e h w) (privateInputs w) := by
  have hpub : ∀ (j : Nat) (h : j < publicWordCount N),
      (publicValues (publicWordCount N))[j].term.Below (Circuit.start (publicWordCount N)) :=
    fun j h => publics_below j h
  generalize publicValues (publicWordCount N) = publics at hpub ⊢
  unfold program privateInputs
  refine Honest.seq (ps₁ := []) (assertFlags_honest _ (hpub 9 _) fun e he => ?_)
      fun _ c₀ h₀ _ =>
    Honest.seq (privateInputs_honest 8 32 (_root_.Blake3.keyWords w.ak)) fun ak c₁ h₁ hak =>
    Honest.seq (privateInputs_honest 8 32 (_root_.Blake3.keyWords w.nk)) fun nk c₂ h₂ hnk =>
    Honest.seqSpec (ps₁ := []) (incomingViewingKey_honest ak nk (hak.mono h₂) hnk)
      (incomingViewingKey_spec ak nk) fun ivk c₃ h₃ hivk =>
    Honest.seqSpec (Honest.chainM (step := actionStep publics ivk nk)
      (Q := fun i p e => Holds e p w.actions[i])
      (fun (sums : Value 128 × Value 128) c' => Wires.Below c' sums) (fun _ _ => True)
      (fun _ _ _ _ _ => trivial) (fun i => actionInputs w.actions[i])
      (startSums (balanceWord publics)) c₃ (startSums_below ?_)
      fun i sums c₄ h₄ hsums => actionStep_honest publics ivk nk i sums x w.actions[i] ?_
        (hivk.mono h₄) (hnk.mono (Counters.le_trans h₃ h₄)) hsums fun e he => ?_)
      (actionSteps_spec publics ivk nk _) (fun ⟨actions, sums⟩ c₅ h₅ hs =>
    Honest.seq (ps₁ := []) (assertEqual_honest sums.1 sums.2 fun e he => ?_) fun _ c₆ h₆ _ =>
    Honest.seq (ps₁ := []) (pad_honest _) fun _ c₇ h₇ _ =>
    Honest.pure trivial fun e he => ?_) (List.append_nil _).symm
  · rw [he.flags]
    exact (flagsOf_bits _ _).2.2
  · exact (hpub 8 _).mono (Counters.le_trans h₀ (Counters.le_trans h₁ (Counters.le_trans h₂ h₃)))
  · exact fun j h => (hpub j h).mono (Counters.le_trans h₀ (Counters.le_trans h₁
      (Counters.le_trans h₂ (Counters.le_trans h₃ h₄))))
  · obtain ⟨hk, -, hnk', hak', -, hx⟩ := he
    refine ⟨hx, ?_⟩
    rw [hk, bytesOf_eq hak', bytesOf_eq hnk']
    exact hrel.1 i
  · obtain ⟨hchain, hheld, -, -, -, -, -, hx⟩ := he
    have hsums := hchain.1
    rw [heldActions_eq hheld,
      show sumsOf (startSums (balanceWord publics)) e = _ from wordOf_start e _,
      hx.balance] at hsums
    have h := ends_of_balance _ _ ((balance_valuesOf x w).mp hrel.2)
    rw [balanceEnds, ← hsums] at h
    exact h
  · obtain ⟨-, -, -, hheld, -, -, hnk', hak', -⟩ := he
    exact ⟨bytesOf_eq hak', bytesOf_eq hnk', hheld⟩

/-! ## The system holds the witness -/

/-- An environment in which the handles hold the witness is read as it. -/
theorem extract_of {e : Env} {w : Witness N} (h : HandlesHold e (handles N) w) :
    extract N e = w := by
  rw [extract_eq, h.ak, h.nk, heldActions_eq h.actions]

/-- **Of every statement and witness in the relation, some satisfying vector holds the witness.**
It is the one generated from the witness's private inputs. -/
theorem holds (N : Nat) (x : Statement N) (w : Witness N) (hrel : Relation N x w) :
    ∃ W : R1CS.Witness (circuit N).compiled.wordLog,
      (circuit N).compiled.Satisfies (encodePublic x) W ∧
        extract N ((circuit N).env (circuit N).compiled W) = w := by
  have post := Circuit.post_of_honest (publicWordCount N) (program N) (circuit N).valid
    (encodePublic x) (program_honest x w hrel)
  rw [← handles_eq] at post
  exact ⟨_, Circuit.complete_of_honest (publicWordCount N) (program N) (circuit N).valid
    (encodePublic x) (program_honest x w hrel), extract_of post⟩

/-- **The circuit's system holds the transaction's witness, WITHOUT SPEND AUTHORITY.** For fewer
than `2 ^ 63` Actions, it accepts every statement that has a witness in `Relation`; and whatever
satisfies it, on any public words, holds, at fixed places, a witness in `Relation` with the
statement those words are. `Relation` leaves out the signature by `ak` over `sighash`: **that a
spend is authorized is neither checked nor assumed here**. -/
theorem decodes (N : Nat) (hN : N < 2 ^ 63) (forProver : Bool) :
    ((circuit N).exported forProver).Decodes encodePublic (witnessBitCount N) witnessBits
      (Relation N) := by
  refine Circuit.decodes (circuit N) forProver encodePublic (witnessBitCount N) witnessBits
    (Relation N) (extract N) rfl (holds N) encodePublic_distinct witnessBits_distinct
    (witnessBits_extract N) fun pub W hsat => ?_
  have hp := (circuit N).sound_public_compiled pub W hsat
  have hlog := (circuit N).sound_compiled pub W hsat
  have hflags := (handles_spec _ hlog).1
  have h9 : wordOf ((circuit N).env (circuit N).compiled W)
      (flagsWord (publicValues (publicWordCount N))) =
        pub ⟨9, by unfold publicWordCount; omega⟩ :=
    hp ⟨9, by show 9 < publicWordCount N; unfold publicWordCount; omega⟩
  rw [h9] at hflags
  obtain ⟨x, rfl⟩ := public_encodes pub hflags
  exact ⟨x, rfl, relation_of_holds hN x _ hp hlog⟩

end TransactionWithoutSpendAuthority
