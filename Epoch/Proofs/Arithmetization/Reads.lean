import Epoch.Proofs.Arithmetization.Compiled
import Epoch.Proofs.Arithmetization.Exported

/-!
# A value's bits are read of the witness at fixed places

Every bit of a term, in the environment of a witness, is the XOR of bits of the witness at
places that do not depend on the witness, and of a constant (`Circuit.isRead_eval`). So what a
circuit's handles hold is read of a witness, and not searched for: `Circuit.decodes` makes
`System.Decodes` of soundness and completeness theorems stated with the handles' values.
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

/-- Witnesses that agree on the words used have the same environment. -/
theorem Circuit.env_of_agree (circuit : Circuit) (C : ChipSystem) (W₁ W₂ : Witness C.wordLog)
    (h : ∀ u : Fin (2 ^ C.wordLog), u.val < wordsUsed C → W₁ u = W₂ u) :
    circuit.env C W₁ = circuit.env C W₂ := by
  have slices := C.sliceWitness_of_agree W₁ W₂ h
  have frames : ∀ r inv c, frameBit C W₁ r inv c = frameBit C W₂ r inv c := fun r inv c => by
    unfold frameBit
    by_cases hr : r < C.regions.size
    · by_cases hi : inv < C.regions[r].invocations
      · simp only [hr, hi, dite_true]
        exact congrArg (columnBit · c) (congrFun (congrFun slices ⟨r, hr⟩) ⟨inv, hi⟩)
      · simp only [hr, hi, dite_true, dite_false]
    · simp only [hr, dite_false]
  unfold Circuit.env
  congr 1
  funext f c
  exact frames _ _ c

/-- A bit of the witness a vector holds is the vector's, `offset` words on, and zero past the
vector's end. -/
theorem bit_fromVector {wordLog k : Nat} (offset p : Nat) (hp : p < 64 * 2 ^ wordLog)
    (z : Witness k) :
    Witness.bit (wordLog := wordLog) (fromVector (2 ^ wordLog) offset z) p =
      if offset + p / 64 < 2 ^ k then z.bit (64 * offset + p) else false := by
  have word : p / 64 < 2 ^ wordLog := by omega
  have at' : (64 * offset + p) / 64 = offset + p / 64 := by omega
  have lane : (64 * offset + p) % 64 = p % 64 := by omega
  unfold Witness.bit fromVector
  simp only [Fin.ofNat, Nat.mod_eq_of_lt word, at', lane]
  split
  · rename_i within
    simp [Nat.mod_eq_of_lt within]
  · simp

/-- The places of a vector at which it holds the bits a read takes of its witness. -/
def moved (k offset : Nat) (r : Read) : Read :=
  ⟨r.places.filterMap fun p => if offset + p / 64 < 2 ^ k then some (64 * offset + p) else none,
    r.flip⟩

theorem moved_of {wordLog k : Nat} (offset : Nat) (z : Witness k) :
    ∀ (places : List Nat) (flip : Bool), (∀ p ∈ places, p < 64 * 2 ^ wordLog) →
      (moved k offset ⟨places, flip⟩).of z =
        (Read.mk places flip).of (wordLog := wordLog) (fromVector (2 ^ wordLog) offset z)
  | [], _, _ => rfl
  | p :: ps, flip, bound => by
    have ih := moved_of offset z ps (flip ^^ Witness.bit (wordLog := wordLog)
      (fromVector (2 ^ wordLog) offset z) p) fun q hq => bound q (List.mem_cons_of_mem _ hq)
    have hp := bit_fromVector offset p (bound p List.mem_cons_self) z
    simp only [moved, Read.of, List.foldl_cons] at ih ⊢
    rw [← ih, hp]
    by_cases within : offset + p / 64 < 2 ^ k
    · simp [within]
    · simp [within]

theorem moved_bound {k : Nat} (offset : Nat) (r : Read) :
    ∀ p ∈ (moved k offset r).places, p < 64 * 2 ^ k := by
  intro p hp
  simp only [moved, List.mem_filterMap] at hp
  obtain ⟨q, -, hq⟩ := hp
  split at hq
  · cases hq
    omega
  · cases hq

/-- **A circuit whose handles hold a witness decodes.** If each bit of the semantic witness a
witness's environment holds (`decode`), as `toBits` writes it, is a bit of a term, every
statement's semantic witness is held by a witness that satisfies the circuit's system, and
whatever satisfies it holds one, then the system the circuit is exported as `Decodes`: the
vector holds the semantic witness at fixed places. -/
theorem Circuit.decodes {Stmt SemWit : Type} {publicWords : Nat} (circuit : Circuit)
    (forProver : Bool)
    (encodePublic : Stmt → PublicInput publicWords) (bits : Nat) (toBits : SemWit → Nat → Bool)
    (Spec : Stmt → SemWit → Prop) (decode : Env → SemWit)
    (words : circuit.compiled.toSystem.publicWords = publicWords)
    (complete : ∀ stmt w, Spec stmt w → ∃ W : Witness circuit.compiled.toSystem.wordLog,
      circuit.compiled.toSystem.Satisfies (words ▸ encodePublic stmt) W ∧
        decode (circuit.env circuit.compiled W) = w)
    (apart : ∀ x y : Stmt, encodePublic x = encodePublic y → x = y)
    (distinct : ∀ w w' : SemWit, (∀ i < bits, toBits w i = toBits w' i) → w = w')
    (held : ∀ i < bits, ∃ (t : Term) (j : Nat), ∀ env, toBits (decode env) i = t.eval env j)
    (sound : ∀ (pub : PublicInput publicWords) (W : Witness circuit.compiled.toSystem.wordLog),
      circuit.compiled.toSystem.Satisfies (words ▸ pub) W →
        ∃ stmt, pub = encodePublic stmt ∧ Spec stmt (decode (circuit.env circuit.compiled W))) :
    (circuit.exported forProver).Decodes encodePublic bits toBits Spec := by
  rw [Circuit.exported_eq]
  subst words
  have read : ∀ i, ∃ r : Read, i < bits → (∀ p ∈ r.places, p < 64 * 2 ^ circuit.compiled.wordLog) ∧
      ∀ W, r.of W = toBits (decode (circuit.env circuit.compiled W)) i := fun i => by
    by_cases hi : i < bits
    · obtain ⟨t, j, eq⟩ := held i hi
      obtain ⟨r, bound, reads⟩ := circuit.isRead_eval circuit.compiled t j
      exact ⟨r, fun _ => ⟨bound, fun W => (reads W).trans (eq _).symm⟩⟩
    · exact ⟨⟨[], false⟩, fun h => absurd h hi⟩
  have at' : ∀ i < bits, ∀ z : Witness (exportWordLog circuit.compiled forProver),
      (moved (exportWordLog circuit.compiled forProver) (exportOffset circuit.compiled forProver)
        (read i).choose).of z = toBits (decode (circuit.env circuit.compiled (fromVector
          (2 ^ circuit.compiled.wordLog) (exportOffset circuit.compiled forProver) z))) i :=
    fun i hi z => (moved_of _ z _ _ ((read i).choose_spec hi).1).trans
      (((read i).choose_spec hi).2 _)
  refine ⟨exportPad circuit.compiled forProver, rfl, apart, distinct,
    fun i => moved (exportWordLog circuit.compiled forProver)
      (exportOffset circuit.compiled forProver) (read i).choose,
    fun i _ => moved_bound _ _, fun stmt w spec v hv => ?_, fun v z unit sat => ?_⟩
  · obtain ⟨W, hW, dec⟩ := complete stmt w spec
    obtain ⟨z, hz, one, fits, agree⟩ := exportedSystem_lifts circuit.compiled forProver hv W hW
    refine ⟨z, hz, one, fits, fun i hi => ?_⟩
    exact (at' i hi z).trans (by rw [circuit.env_of_agree circuit.compiled _ W agree, dec])
  · have hv : Prefixed (exportPad circuit.compiled forProver) v
        (fun j => v ⟨1 + j.val, by omega⟩) := ⟨unit, fun _ => rfl⟩
    obtain ⟨stmt, eq, spec⟩ := sound _ _ (exportedSystem_holds circuit.compiled forProver hv z sat)
    exact ⟨stmt, _, eq ▸ hv, spec, fun i hi => at' i hi z⟩

end Arithmetization

/-- **What satisfies a system on a statement's words holds a witness of that statement**, and
not only of some statement with those words: no two statements have the same. -/
theorem R1CS.System.Decodes.direct {Stmt SemWit : Type} {publicWords : Nat} {S : R1CS.System}
    {encodePublic : Stmt → R1CS.PublicInput publicWords} {bits : Nat}
    {toBits : SemWit → Nat → Bool} {Spec : Stmt → SemWit → Prop}
    (decodes : S.Decodes encodePublic bits toBits Spec) :
    ∃ (pad : Nat) (h : S.publicWords = 1 + publicWords + pad) (reads : Nat → R1CS.Read),
      ∀ (stmt : Stmt) (v : R1CS.PublicInput (1 + publicWords + pad))
        (W : R1CS.Witness S.wordLog), R1CS.Prefixed pad v (encodePublic stmt) →
          S.Satisfies (h ▸ v) W →
            ∃ w : SemWit, Spec stmt w ∧ ∀ i < bits, (reads i).of W = toBits w i := by
  obtain ⟨pad, h, apart, -, reads, -, -, sound⟩ := decodes
  refine ⟨pad, h, reads, fun stmt v W hv sat => ?_⟩
  obtain ⟨stmt', w, hv', spec, held⟩ := sound v W hv.1 sat
  have same : stmt' = stmt :=
    apart _ _ (funext fun j => ((hv'.2 j).symm.trans (hv.2 j)))
  exact ⟨w, same ▸ spec, held⟩
