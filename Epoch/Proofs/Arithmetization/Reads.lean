import Epoch.Proofs.Arithmetization.Compiled

/-!
# A value's bits are read of the witness at fixed places

Every bit of a term, in the environment of a witness, is the XOR of bits of the witness at
places that do not depend on the witness, and of a constant (`Circuit.isRead_eval`). So what a
circuit's handles hold is read of a witness, and not searched for: `System.decodes_of` makes
`System.Decodes` of a soundness theorem stated with the handles' values.
-/

namespace R1CS

/-- `f` reads its bit of a witness at fixed places within it. -/
def IsRead {wordLog : Nat} (f : Witness wordLog → Bool) : Prop :=
  ∃ r : Read, (∀ p ∈ r.places, p < 64 * 2 ^ wordLog) ∧ ∀ W, r.of W = f W

theorem foldl_xor {wordLog : Nat} (W : Witness wordLog) : ∀ (ps : List Nat) (init : Bool),
    ps.foldl (fun b p => b ^^ W.bit p) init = (init ^^ ps.foldl (fun b p => b ^^ W.bit p) false)
  | [], init => by simp
  | p :: ps, init => by
    rw [List.foldl_cons, List.foldl_cons, foldl_xor W ps (init ^^ W.bit p),
      foldl_xor W ps (false ^^ W.bit p), Bool.false_xor, Bool.xor_assoc]

theorem Read.of_append {wordLog : Nat} (W : Witness wordLog) (ps qs : List Nat) (a b : Bool) :
    (Read.mk (ps ++ qs) (a ^^ b)).of W = ((Read.mk ps a).of W ^^ (Read.mk qs b).of W) := by
  simp only [Read.of, List.foldl_append]
  rw [foldl_xor W qs, foldl_xor W ps (a ^^ b), foldl_xor W ps a, foldl_xor W qs b]
  cases a <;> cases b <;> cases ps.foldl (fun b p => b ^^ W.bit p) false <;>
    cases qs.foldl (fun b p => b ^^ W.bit p) false <;> rfl

theorem IsRead.const {wordLog : Nat} (b : Bool) : IsRead (wordLog := wordLog) fun _ => b :=
  ⟨⟨[], b⟩, by simp, fun _ => rfl⟩

theorem IsRead.congr {wordLog : Nat} {f g : Witness wordLog → Bool} (h : IsRead f)
    (eq : ∀ W, f W = g W) : IsRead g := by
  obtain ⟨r, bound, reads⟩ := h
  exact ⟨r, bound, fun W => (reads W).trans (eq W)⟩

theorem IsRead.xor {wordLog : Nat} {f g : Witness wordLog → Bool} (hf : IsRead f)
    (hg : IsRead g) : IsRead fun W => f W ^^ g W := by
  obtain ⟨⟨ps, a⟩, boundF, readsF⟩ := hf
  obtain ⟨⟨qs, b⟩, boundG, readsG⟩ := hg
  refine ⟨⟨ps ++ qs, a ^^ b⟩, fun p hp => ?_, fun W => ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact boundF p h
    · exact boundG p h
  · rw [Read.of_append, readsF, readsG]

theorem IsRead.and {wordLog : Nat} {f : Witness wordLog → Bool} (c : Bool) (hf : IsRead f) :
    IsRead fun W => c && f W := by
  cases c
  · exact (IsRead.const false).congr fun _ => by simp
  · exact hf.congr fun _ => by simp

/-- A bit of a word of the witness is read. -/
theorem IsRead.word {wordLog : Nat} (u : Fin (2 ^ wordLog)) (k : Nat) :
    IsRead fun W : Witness wordLog => (W u).getLsbD k := by
  by_cases hk : k < 64
  · refine ⟨⟨[64 * u.val + k], false⟩, fun p hp => ?_, fun W => ?_⟩
    · have := u.isLt
      simp only [List.mem_singleton] at hp
      omega
    · have word : (64 * u.val + k) / 64 = u.val := by omega
      have lane : (64 * u.val + k) % 64 = k := by omega
      have : Fin.ofNat (2 ^ wordLog) u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      simp [Read.of, Witness.bit, word, lane, this]
  · exact (IsRead.const false).congr fun W => by
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]

end R1CS

namespace Arithmetization

open R1CS

/-- A column of a frame is read. -/
theorem isRead_frameBit (C : ChipSystem) (r inv c : Nat) :
    IsRead fun W : Witness C.wordLog => frameBit C W r inv c := by
  unfold frameBit
  by_cases hr : r < C.regions.size
  · by_cases hi : inv < C.regions[r].invocations
    · simp only [hr, hi, dite_true]
      unfold columnBit
      by_cases hc : c / 64 < C.regions[r].chip.numWords
      · simp only [hc, dite_true, Region.sliceWitness]
        exact IsRead.word _ _
      · simp only [hc, dite_false]
        exact IsRead.const false
    · simp only [hr, hi, dite_true, dite_false]
      exact IsRead.const false
  · simp only [hr, dite_false]
    exact IsRead.const false

/-- A bit of a committed vector is read. -/
theorem Circuit.isRead_env (circuit : Circuit) (C : ChipSystem) (v : Var) (i : Nat) :
    IsRead fun W : Witness C.wordLog => circuit.env C W v i := by
  obtain ⟨f, id⟩ := v
  cases place : circuit.tables.vector? f id with
  | none => exact (IsRead.const false).congr fun W => by simp [Circuit.env, Tables.env, place]
  | some found =>
    obtain ⟨column, width⟩ := found
    exact (IsRead.and (decide (i < width)) (isRead_frameBit C (circuit.tables.region.getD f 0)
      (circuit.tables.invocation.getD f 0) (column + i))).congr fun W => by
      simp [Circuit.env, Tables.env, place, Circuit.cols]

/-- **A bit of a term is read of the witness**, at places that do not depend on it. -/
theorem Circuit.isRead_eval (circuit : Circuit) (C : ChipSystem) (t : Term) (i : Nat) :
    IsRead fun W : Witness C.wordLog => t.eval (circuit.env C W) i := by
  unfold Linear.eval termsAt
  refine IsRead.xor ?_ (IsRead.const _)
  induction t.terms with
  | nil => exact IsRead.const false
  | cons p ps ih =>
    simp only [List.map_cons, xorList]
    exact IsRead.xor (IsRead.and _ (circuit.isRead_env C _ _)) ih

/-- **A circuit whose handles hold a witness decodes.** If each bit of the semantic witness a
witness's environment holds (`decode`), as `toBits` writes it, is a bit of a term, then the
circuit's system `Decodes`: what satisfies it holds that semantic witness at fixed places. -/
theorem Circuit.decodes {Stmt SemWit : Type} {publicWords : Nat} (circuit : Circuit)
    (encodePublic : Stmt → PublicInput publicWords) (bits : Nat) (toBits : SemWit → Nat → Bool)
    (Spec : Stmt → SemWit → Prop) (decode : Env → SemWit)
    (words : circuit.compiled.toSystem.publicWords = publicWords)
    (complete : ∀ stmt w, Spec stmt w →
      circuit.compiled.toSystem.Accepts (words ▸ encodePublic stmt))
    (distinct : ∀ w w' : SemWit, (∀ i < bits, toBits w i = toBits w' i) → w = w')
    (held : ∀ i < bits, ∃ (t : Term) (j : Nat), ∀ env, toBits (decode env) i = t.eval env j)
    (sound : ∀ (pub : PublicInput publicWords) (W : Witness circuit.compiled.toSystem.wordLog),
      circuit.compiled.toSystem.Satisfies (words ▸ pub) W →
        ∃ stmt, pub = encodePublic stmt ∧ Spec stmt (decode (circuit.env circuit.compiled W))) :
    circuit.flat.Decodes encodePublic bits toBits Spec := by
  rw [Circuit.flat_eq]
  have read : ∀ i, ∃ r : Read, i < bits → (∀ p ∈ r.places, p < 64 * 2 ^ circuit.compiled.wordLog) ∧
      ∀ W, r.of W = toBits (decode (circuit.env circuit.compiled W)) i := fun i => by
    by_cases hi : i < bits
    · obtain ⟨t, j, eq⟩ := held i hi
      obtain ⟨r, bound, reads⟩ := circuit.isRead_eval circuit.compiled t j
      exact ⟨r, fun _ => ⟨bound, fun W => (reads W).trans (eq _).symm⟩⟩
    · exact ⟨⟨[], false⟩, fun h => absurd h hi⟩
  refine ⟨words, complete, distinct, fun i => (read i).choose,
    fun i hi => ((read i).choose_spec hi).1, fun pub W sat => ?_⟩
  obtain ⟨stmt, eq, spec⟩ := sound pub W sat
  exact ⟨stmt, _, eq, spec, fun i hi => ((read i).choose_spec hi).2 W⟩

end Arithmetization
