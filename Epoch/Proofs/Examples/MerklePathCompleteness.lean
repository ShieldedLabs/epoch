import Epoch.Proofs.Examples.MerklePath
import Epoch.Proofs.Arithmetization.AssemblyCompleteness
import Epoch.Proofs.Gadgets.CompressionCompleteness

/-!
# Completeness of the Merkle path

At every depth `n`, for every chip system `C` the circuit lowers to, every leaf, position and path
whose Merkle root is `root` is encoded as a witness that satisfies `C` on the root's public input
(`complete`): witness generation's environment, from the private inputs the statement's witness
gives, holds the program's log, so the program's specification says its root's words are the
Merkle root's, and assembling is complete.
-/

namespace Examples.MerklePath

open R1CS (ChipSystem PublicInput)
open Arithmetization Gadgets.Blake3 Transaction

/-! ## Where the program's private inputs are -/

/-- `n` private inputs from counters `c`: private inputs `c.privateInputs` onward. -/
theorem privateInputs_run (w : Nat) : ∀ (n : Nat) (c : Counters),
    (privateInputs n w c).2.1 = { c with privateInputs := c.privateInputs + n } ∧
      ∀ k (hk : k < n), ((privateInputs n w c).1[k]).term =
        Term.whole w (.privateInput (c.privateInputs + k))
  | 0, c => by
    simp only [privateInputs, Vector.ofFnM_zero, run_pure, Nat.add_zero]
    exact ⟨trivial, fun k hk => absurd hk (by omega)⟩
  | n + 1, c => by
    obtain ⟨hc, hk⟩ := privateInputs_run w n c
    simp only [privateInputs, Vector.ofFnM_succ, run_bind, run_pure] at hc hk ⊢
    refine ⟨by rw [hc]; simp [privateInput, Nat.add_assoc], fun k hk' => ?_⟩
    rcases Nat.lt_or_ge k n with hlt | hge
    · rw [Vector.getElem_push_lt hlt]; exact hk k hlt
    · have : k = n := by omega
      subst this
      rw [Vector.getElem_push_eq]
      simp [privateInput, hc, Value.whole]

/-- One layer's private inputs from counters `c`: its sibling's words, then its bit. -/
theorem layerInputs_run (c : Counters) :
    (layerInputs c).2.1 = { c with privateInputs := c.privateInputs + 9 } ∧
      (∀ k (hk : k < 8), ((layerInputs c).1.1[k]).term =
        Term.whole 32 (.privateInput (c.privateInputs + k))) ∧
      (layerInputs c).1.2.term = Term.whole 1 (.privateInput (c.privateInputs + 8)) := by
  obtain ⟨h1c, h1k⟩ := privateInputs_run 32 8 c
  obtain ⟨h2c, h2k⟩ := privateInputs_run 1 1 (privateInputs 8 32 c).2.1
  simp only [layerInputs, run_bind, run_pure]
  refine ⟨by rw [h2c, h1c], fun k hk => h1k k hk, ?_⟩
  have := h2k 0 (by decide)
  rw [h1c] at this ⊢
  simpa using this

/-- The layers' private inputs from counters `c`: layer `l` from `c.privateInputs + 9 l`. -/
theorem layers_run : ∀ (n : Nat) (c : Counters),
    (Vector.ofFnM (fun _ : Fin n => layerInputs) c).2.1 =
        { c with privateInputs := c.privateInputs + 9 * n } ∧
      ∀ l (hl : l < n),
        (∀ k (hk : k < 8), (((Vector.ofFnM (fun _ : Fin n => layerInputs) c).1[l]).1[k]).term =
          Term.whole 32 (.privateInput (c.privateInputs + 9 * l + k))) ∧
        ((Vector.ofFnM (fun _ : Fin n => layerInputs) c).1[l]).2.term =
          Term.whole 1 (.privateInput (c.privateInputs + 9 * l + 8))
  | 0, c => by
    simp only [Vector.ofFnM_zero, run_pure, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, fun l hl => absurd hl (by omega)⟩
  | n + 1, c => by
    obtain ⟨hc, hl⟩ := layers_run n c
    obtain ⟨hc', hk', hb'⟩ := layerInputs_run (Vector.ofFnM (fun _ : Fin n => layerInputs) c).2.1
    simp only [Vector.ofFnM_succ, run_bind, run_pure] at hc hl hc' hk' hb' ⊢
    refine ⟨by rw [hc', hc]; simp [Nat.mul_succ, Nat.add_assoc], fun l hl' => ?_⟩
    rcases Nat.lt_or_ge l n with hlt | hge
    · simp only [Vector.getElem_push_lt hlt]; exact hl l hlt
    · have : l = n := by omega
      subst this
      simp only [Vector.getElem_push_eq]
      refine ⟨fun k hk => by rw [hk' k hk, hc], by rw [hb', hc]⟩

/-- Where the handles are: the leaf's words are private inputs 0 to 7, and layer `l`'s sibling's
words and bit are private inputs `8 + 9 l` onward. -/
theorem handles_terms (n : Nat) :
    (∀ k (hk : k < 8), (handles n).leaf[k].term = Term.whole 32 (.privateInput k)) ∧
      ∀ l (hl : l < n),
        (∀ k (hk : k < 8), ((handles n).path[l]).1[k].term =
          Term.whole 32 (.privateInput (8 + 9 * l + k))) ∧
        ((handles n).path[l]).2.term = Term.whole 1 (.privateInput (8 + 9 * l + 8)) := by
  rw [handles_eq]
  obtain ⟨hc, hk⟩ := privateInputs_run 32 8 {}
  obtain ⟨-, hl⟩ := layers_run n (privateInputs 8 32 {}).2.1
  simp only [program, run_bind, run_pure]
  refine ⟨fun k h => by simpa using hk k h, fun l h => ?_⟩
  obtain ⟨h1, h2⟩ := hl l h
  simp only [hc] at h1 h2 ⊢
  exact ⟨fun k hk' => by simpa using h1 k hk', by simpa using h2⟩

/-! ## The program calls only complete chips -/

theorem layerInputs_calls : CallsComplete layerInputs :=
  .bind (CallsComplete.privateInputs _ _) fun _ =>
    .bind (CallsComplete.privateInputs _ _) fun _ => .pure _

theorem program_calls (n : Nat) : CallsComplete (program n) := by
  unfold program
  exact .bind (CallsComplete.privateInputs _ _) fun _ =>
    .bind (CallsComplete.ofFnM fun _ => layerInputs_calls) fun _ =>
      .bind (merkleRoot_calls _ _ _) fun _ => .pure _

/-! ## Completeness -/

/-- The bits of a whole private input's term are the private input's. -/
theorem eval_whole_private (env : Env) (w id : Nat) {row : Nat} (h : row < w) :
    (Term.whole w (.privateInput id)).eval env row = env (.privateInput id) row := by
  simp [Term.whole, Term.eval, termsAt, xorList, Placement.whole, Placement.bitAt, h]

/-- **Completeness of the Merkle path, at every depth.** For every chip system `C` the circuit
lowers to, every leaf, position and path whose Merkle root is `root` is encoded as a witness that
satisfies `C` on the public input of `root`. -/
theorem complete (n : Nat) (C : ChipSystem) (hC : (circuit n).lower = some C) :
    (reduction n C).Complete (Relation n) := by
  intro root w hrel
  have hcalls : Entry.CallsHoldAll (computedEnv (program n) (privatesOf w)) (program n {}).2.2 :=
    callsHoldAll_of_complete _ _ (program_calls n {})
  have hsat := assemble_complete (program n) publics hC (privatesOf w) hcalls
  show C.toSystem.Satisfies (encodePublic C root)
    (assembledWitness (program n) publics C (privatesOf w))
  suffices hpub : assembledPublic (program n) publics C (privatesOf w) = encodePublic C root by
    rw [← hpub]; exact hsat
  obtain ⟨c, hnum, -⟩ := log_of_lower hC
  -- The environment witness generation computes: its private inputs are the witness's.
  let env := computedEnv (program n) (privatesOf w)
  have hlog := holdsAll_computedEnv hnum (privatesOf w) hcalls
  have hpriv : ∀ id, env (.privateInput id) = privatesOf w id := fun id =>
    (computeAll_frame _ {} c _ hnum _ fun _ _ hv => by cases hv).trans rfl
  obtain ⟨hleaf, hpath⟩ := handles_terms n
  have hword : ∀ (id : Nat) (x : BitVec 32), privatesOf w id = (fun i => x.getLsbD i) →
      ∀ (v : Value 32), v.term = Term.whole 32 (.privateInput id) → wordOf env v = x := by
    intro id x hx v hv
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [wordOf, getLsbD_toWord, hi, decide_true, Bool.true_and, hv,
      eval_whole_private env 32 id hi, hpriv, hx]
  -- The leaf's and siblings' words, and the position bits, are the witness's.
  have hleafw : wordsOf env (handles n).leaf = Blake3.keyWords w.leaf := by
    apply Vector.ext; intro k hk
    simp only [wordsOf, Vector.getElem_ofFn]
    exact hword k _ (by funext i; simp [privatesOf, hk]) _ (hleaf k hk)
  have hsibw : ∀ l (hl : l < n), wordsOf env (handles n).path[l].1 = Blake3.keyWords w.sib[l] := by
    intro l hl
    apply Vector.ext; intro k hk
    simp only [wordsOf, Vector.getElem_ofFn]
    refine hword _ _ ?_ _ ((hpath l hl).1 k hk)
    funext i
    have h1 : ¬ (8 + 9 * l + k < 8) := by omega
    have h2 : (8 + 9 * l + k - 8) % 9 = k := by omega
    have h3 : (8 + 9 * l + k - 8) / 9 = l := by omega
    simp [privatesOf, h1, h2, h3, hk, List.getD_eq_getElem?_getD, hl]
  have hbits : ∀ l (hl : l < n), (handles n).path[l].2.term.eval env 0 = w.bits[l] := by
    intro l hl
    rw [(hpath l hl).2, eval_whole_private env 1 _ (by decide), hpriv]
    have h1 : ¬ (8 + 9 * l + 8 < 8) := by omega
    have h2 : (8 + 9 * l + 8 - 8) % 9 = 8 := by omega
    have h3 : (8 + 9 * l + 8 - 8) / 9 = l := by omega
    have h4 : (8 + 9 * l) / 9 = l := by omega
    simp [privatesOf, h1, h4, List.getD_eq_getElem?_getD, hl]
  -- The program's specification: the root's words are the Merkle root's.
  have hroot := program_builds n {} env hlog (posOf w.bits.toList) fun l hl => by
    rw [testBit_posOf _ _ (by simpa using hl), ← handles_eq, hbits l hl]; simp
  rw [← handles_eq, hleafw, Blake3.digest_keyWords] at hroot
  have hsibs : ((handles n).path.toList.map fun layer => Blake3.digest (wordsOf env layer.1)) =
      w.sib.toList := List.ext_getElem (by simp) fun l h₁ h₂ => by
    simp only [List.getElem_map, Vector.getElem_toList]
    rw [hsibw l (by simpa using h₂), Blake3.digest_keyWords]
  rw [hsibs, hrel] at hroot
  have hrootw : wordsOf env (handles n).root = Blake3.keyWords root := by
    rw [← hroot, Blake3.keyWords_digest]
  -- So the public input is the root's encoding.
  have hpw := publicWords_eq n hC
  funext j
  have hj : j.val < 8 := hpw ▸ j.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hts : (publics (program n {}).1)[j.val]? = some (handles n).root[j.val].term := by
    simp [publics, ← handles_eq, hj]
  simp only [assembledPublic, encodePublicBits, assignmentOf, R1CS.getLsbD_pack64 _ ⟨i, hi⟩, hts,
    encodePublic, encodeWords, hj, ↓reduceDIte, BitVec.getLsbD_setWidth]
  have := congrArg (·[j.val]) hrootw
  simp only [wordsOf, Vector.getElem_ofFn] at this
  rw [← this]
  simp only [wordOf, getLsbD_toWord, (handles n).root[j.val].width_eq, hi, decide_true,
    Bool.true_and]
  rfl

end Examples.MerklePath
