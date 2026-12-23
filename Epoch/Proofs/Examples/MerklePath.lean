import Epoch.Proofs.Arithmetization.Reads
import Epoch.Proofs.Arithmetization.Complete
import Epoch.Examples.MerklePath
import Epoch.Proofs.Gadgets.Merkle
import Epoch.Proofs.Gadgets.Public
import Epoch.Proofs.Arithmetization.Sound
import Epoch.Proofs.Arithmetization.Compiled

/-!
# Soundness and completeness of the Merkle path

At every depth `n`, for the chip system `C` the circuit compiles to (`Circuit.compiled`), and on
every root: every witness that satisfies `C` on the root's public input holds a leaf, position
and path whose Merkle root, as the transaction statement defines it, is that root (`sound`);
and the witness generated from every such leaf, position and path satisfies `C` on it
(`complete`).
Every public input is some root's (`public_encodes`). With these, the system the circuit is
exported as holds, at fixed places, a leaf, position and path of the root it is satisfied on,
and of every such leaf, position and path some satisfying vector holds them (`decodes`).

Soundness is the program's specification (`program_builds`), composed from those of its
operations, and the compiler's soundness (`Circuit.sound`). Completeness is an honest prover's
run of the program (`program_honest`) and the compiler's completeness. Nothing is evaluated.
-/

namespace Examples.MerklePath

open Arithmetization Gadgets Gadgets.Blake3 Transaction

/-- The witness of a leaf, position and path: what witness generation fills from the root's
public input and their private inputs. -/
def encodeWitness (n : Nat) (root : Digest) (w : PathWitness n) :
    R1CS.Witness (circuit n).compiled.wordLog :=
  (circuit n).generate (circuit n).compiled (encodePublic root) (privateInputs w)

/-- **The Merkle path as a reduction** to the chip system its circuit compiles to: a root is
encoded as four public words, a leaf, position and path as the witness generated from their
private inputs, and a witness decodes to the leaf, position and path its vectors hold. -/
def reduction (n : Nat) : R1CS.Reduction (circuit n).compiled.toSystem Digest (PathWitness n) where
  encodePublic := encodePublic
  encodeWitness := encodeWitness n
  decodeWitness _ W :=
    some (extract n ((circuit n).env (circuit n).compiled W))

theorem testBit_posOf : ∀ (bs : List Bool) (l : Nat) (h : l < bs.length),
    (posOf bs).testBit l = bs[l] := by
  intro bs
  induction bs with
  | nil => intro l h; simp at h
  | cons b bs ih =>
    intro l h
    cases l with
    | zero => cases b <;> simp [posOf, Nat.testBit_zero]
    | succ l =>
      rw [Nat.testBit_succ, show (posOf (b :: bs)) / 2 = posOf bs by
        cases b <;> simp [posOf] <;> omega]
      exact ih l (by simpa using h)

/-- **What the program builds.** In every environment its log holds in, the public words are
the root's words, joined in pairs, and the root's bytes are the Merkle root of the leaf's bytes
with the path's, at any position whose bits are the path's. -/
theorem program_builds (n : Nat) (publics : Vector (Value 64) 4) :
    Spec (program n publics) fun h env =>
      (∀ j : Fin 4, wordOf env publics[j] =
        joined (wordOf env h.root[2 * j.val]) (wordOf env h.root[2 * j.val + 1])) ∧
      ∀ pos : Nat, (∀ l (hl : l < n), pos.testBit l = h.path[l].2.term.eval env 0) →
        Blake3.digest (wordsOf env h.root) =
          merkleRoot (Blake3.digest (wordsOf env h.leaf)) pos
            (List.ofFn fun l : Fin n => Blake3.digest (wordsOf env h.path[l].1)) := by
  unfold program
  refine Spec.seq (Spec.true _) fun leaf =>
    Spec.seq (notePath_spec n leaf) fun ⟨path, root⟩ =>
      Spec.seq (assertPublicWords_spec root publics) fun _ =>
        Spec.pure fun env hpub hroot _ => ⟨hpub, hroot⟩

/-- In an environment where the public words are `root`'s and the program's log holds, the
program's handles hold a leaf, position and path whose Merkle root, as the transaction statement
defines it, is `root`. -/
theorem relation_of_holds (n : Nat) (root : Digest) (env : Env)
    (hp : ∀ j : Fin 4, wordOf env (publicValues 4)[j] = encodePublic root j)
    (hlog : Entry.HoldsAll env ((program n (publicValues 4)).run (Circuit.start 4)).2.2) :
    Relation n root (extract n env) := by
  obtain ⟨hpub, hfold⟩ := program_builds n (publicValues 4) (Circuit.start 4) env hlog
  rw [← handles_eq] at hpub hfold
  have hfold := hfold (posOf (extract n env).bits.toList) fun l hl => by
    rw [testBit_posOf _ _ (by simpa using hl)]
    simp [extract]
  have hsib : (extract n env).sib.toList =
      List.ofFn fun l : Fin n => Blake3.digest (wordsOf env (handles n).path[l].1) := by
    simp [extract, Vector.toList_ofFn]
  -- The root's words are the root's public words, a pair to a word.
  have hhalf : ∀ j : Fin 4,
      wordOf env (handles n).root[2 * j.val] = (Blake3.keyWords root)[2 * j.val] ∧
      wordOf env (handles n).root[2 * j.val + 1] = (Blake3.keyWords root)[2 * j.val + 1] :=
    fun j => by
      obtain ⟨h₁, h₂⟩ := joined_inj ((hpub j).symm.trans (hp j))
      exact ⟨h₁, h₂⟩
  have hwords : wordsOf env (handles n).root = Blake3.keyWords root := by
    apply Vector.ext; intro k hk
    rw [getElem_wordsOf]
    obtain hk2 | hk2 := Nat.mod_two_eq_zero_or_one k
    · have := (hhalf ⟨k / 2, by omega⟩).1
      simpa only [show 2 * (k / 2) = k by omega] using this
    · have := (hhalf ⟨k / 2, by omega⟩).2
      simpa only [show 2 * (k / 2) + 1 = k by omega] using this
  show merkleRoot (extract n env).leaf _ _ = root
  rw [hsib, show (extract n env).leaf = Blake3.digest (wordsOf env (handles n).leaf) from rfl,
    ← hfold, hwords, Blake3.digest_keyWords]

/-- **Every public input is a root's**: the public words are four whole 64-bit words, so
`sound` covers every public input the system can be satisfied on. -/
theorem public_encodes (pub : R1CS.PublicInput 4) : ∃ root, pub = encodePublic root := by
  refine ⟨Blake3.digest (Vector.ofFn fun k : Fin 8 =>
    (pub ⟨k.val / 2, by omega⟩).extractLsb' (32 * (k.val % 2)) 32), ?_⟩
  funext j
  have h₀ : (⟨2 * j.val / 2, by omega⟩ : Fin 4) = j := Fin.ext (by simp)
  have h₁ : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin 4) = j := Fin.ext (by simp; omega)
  simp only [encodePublic, Blake3.keyWords_digest, Vector.getElem_ofFn, h₀, h₁,
    show 2 * j.val % 2 = 0 by omega, show (2 * j.val + 1) % 2 = 1 by omega]
  exact (joined_halves (pub j)).symm

/-! ## Completeness -/

/-- **An honest prover can run the program.** With the public words the words of `root`, and a
leaf, position and path whose Merkle root is `root`, witness generation on their private inputs
fills the program's vectors so that its log holds. -/
theorem program_honest (n : Nat) (root : Digest) (w : PathWitness n) (hrel : Relation n root w) :
    Honest (program n (publicValues 4)) (Circuit.start 4)
      (fun e => ∀ j : Fin 4, wordOf e (publicValues 4)[j] = encodePublic root j)
      (fun _ _ => True)
      (fun r e => (∀ (i : Nat) (h : i < 8), wordOf e r.leaf[i] = (Blake3.keyWords w.leaf)[i]) ∧
        ∀ l : Fin n, wordsOf e r.path[l].1 = (w.sib.map Blake3.keyWords)[l] ∧
          wordOf e r.path[l].2 = (w.bits.map BitVec.ofBool)[l])
      (privateInputs w) := by
  unfold program
  refine Honest.seq (privateInputs_honest 8 32 (Blake3.keyWords w.leaf)) (fun leaf c₁ h₁ hleaf =>
    Honest.seqSpec (notePath_honest (w.sib.map Blake3.keyWords) (w.bits.map BitVec.ofBool)
        leaf hleaf) (notePath_spec n leaf)
      fun ⟨path, rootV⟩ c₂ h₂ hroot =>
        Honest.seq (assertPublicWords_honest rootV (publicValues 4) fun e he j => ?_)
          fun _ c₃ _ _ => Honest.pure trivial fun _ he => by
            obtain ⟨-, -, hpath, hleaf, -⟩ := he
            exact ⟨hleaf, hpath⟩)
      (by simp [privateInputs])
  obtain ⟨hspec, hpaths, hleafs, hpub⟩ := he
  have hwords : wordsOf e rootV = Blake3.keyWords root := by
    have hr := hspec (posOf w.bits.toList) fun l hl => by
      rw [testBit_posOf _ _ (by simpa using hl)]
      have := congrArg (·.getLsbD 0) (hpaths ⟨l, hl⟩).2
      simpa using this.symm
    have hl : wordsOf e leaf = Blake3.keyWords w.leaf :=
      Vector.ext fun i hi => by rw [getElem_wordsOf]; exact hleafs i hi
    have hs : (List.ofFn fun l : Fin n => Blake3.digest (wordsOf e path[l].1)) = w.sib.toList :=
      List.ext_getElem (by simp) fun l h₁ h₂ => by
        have hl : l < n := by simpa using h₂
        have : wordsOf e path[l].1 = Blake3.keyWords w.sib[l] := by
          simpa using (hpaths ⟨l, hl⟩).1
        simp [this, Blake3.digest_keyWords]
    rw [hl, hs, Blake3.digest_keyWords] at hr
    rw [← Blake3.keyWords_digest (wordsOf e rootV), hr]
    exact congrArg _ hrel
  rw [hpub j, encodePublic, ← getElem_wordsOf, ← getElem_wordsOf, hwords]
  rfl

/-! ## The reduction -/

/-- **Soundness of the Merkle path, at every depth.** Every witness that satisfies the chip
system on a root's public input decodes to a leaf, position and path whose Merkle root, as the
transaction statement defines it, is that root. -/
theorem sound (n : Nat) : (reduction n).Sound (Relation n) :=
  fun root W hsat => ⟨_, rfl, relation_of_holds n root _
    (Circuit.sound_public (circuit n) (circuit n).valid (encodePublic root) W hsat)
    (Circuit.sound (circuit n) (circuit n).valid (encodePublic root) W hsat)⟩

/-- **Completeness of the Merkle path, at every depth.** The witness generated from a leaf,
position and path whose Merkle root is `root` satisfies the chip system on `root`'s public
input. -/
theorem complete (n : Nat) : (reduction n).Complete (Relation n) :=
  fun root w hrel => Circuit.complete_of_honest 4 (program n) (circuit n).valid (encodePublic root)
    (program_honest n root w hrel)

/-- An environment in which the handles hold a leaf, position and path decodes to them. -/
theorem extract_of (n : Nat) (e : Env) (w : PathWitness n)
    (hleaf : ∀ (i : Nat) (h : i < 8), wordOf e (handles n).leaf[i] = (Blake3.keyWords w.leaf)[i])
    (hpath : ∀ l : Fin n, wordsOf e (handles n).path[l].1 = (w.sib.map Blake3.keyWords)[l] ∧
      wordOf e (handles n).path[l].2 = (w.bits.map BitVec.ofBool)[l]) :
    extract n e = w := by
  obtain ⟨leaf, bits, sib⟩ := w
  have hl : wordsOf e (handles n).leaf = Blake3.keyWords leaf :=
    Vector.ext fun i hi => by rw [getElem_wordsOf]; exact hleaf i hi
  simp only [extract, hl, Blake3.digest_keyWords, PathWitness.mk.injEq, true_and]
  refine ⟨Vector.ext fun l hl => ?_, Vector.ext fun l hl => ?_⟩
  · have := congrArg (·.getLsbD 0) (hpath ⟨l, hl⟩).2
    simpa using this
  · have : wordsOf e (handles n).path[l].1 = Blake3.keyWords sib[l] := by
      simpa using (hpath ⟨l, hl⟩).1
    simp [this, Blake3.digest_keyWords]

/-- **The witness generated from a leaf, position and path holds them:** it satisfies the chip
system on the root's public input, and decodes to that leaf, position and path. -/
theorem holds (n : Nat) (root : Digest) (w : PathWitness n) (hrel : Relation n root w) :
    ∃ W : R1CS.Witness (circuit n).compiled.toSystem.wordLog,
      (circuit n).compiled.toSystem.Satisfies (encodePublic root) W ∧
        extract n ((circuit n).env (circuit n).compiled W) = w := by
  have post := Circuit.post_of_honest 4 (program n) (circuit n).valid
    (encodePublic root) (program_honest n root w hrel)
  rw [← handles_eq] at post
  exact ⟨encodeWitness n root w, complete n root w hrel, extract_of n _ w post.1 post.2⟩

/-- A digest's bit is its word's. -/
theorem digestBit_digest (d : Vector Blake3.Word 8) (j : Nat) (hj : j < 256) :
    digestBit (Blake3.digest d) j = d[j / 32].getLsbD (j % 32) := by
  have : j / 32 < 8 := by omega
  simp [digestBit, Blake3.keyWords_digest, this]

/-- Digests with the same bits are the same. -/
theorem digest_eq_of_bits {d d' : Digest} (h : ∀ j < 256, digestBit d j = digestBit d' j) :
    d = d' := by
  rw [← Blake3.digest_keyWords d, ← Blake3.digest_keyWords d']
  congr 1
  apply Vector.ext
  intro i hi
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := h (32 * i + k) (by omega)
  have word : (32 * i + k) / 32 = i := by omega
  have lane : (32 * i + k) % 32 = k := by omega
  simpa [digestBit, word, lane, hi] using this

/-- No two roots have the same public words. -/
theorem encodePublic_distinct (root root' : Digest)
    (h : encodePublic root = encodePublic root') : root = root' := by
  rw [← Blake3.digest_keyWords root, ← Blake3.digest_keyWords root']
  congr 1
  apply Vector.ext
  intro i hi
  have word := joined_inj (congrFun h ⟨i / 2, by omega⟩)
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · have at' : 2 * (i / 2) = i := by omega
    simpa only [at'] using word.1
  · have at' : 2 * (i / 2) + 1 = i := by omega
    simpa only [at'] using word.2

/-- No two witnesses are written as the same bits. -/
theorem toBits_distinct (n : Nat) (w w' : PathWitness n)
    (h : ∀ i < PathWitness.bitCount n, w.toBits i = w'.toBits i) : w = w' := by
  obtain ⟨leaf, bits, sib⟩ := w
  obtain ⟨leaf', bits', sib'⟩ := w'
  unfold PathWitness.bitCount at h
  -- Bit `j` of layer `l` is bit `k` of the witness.
  have at' : ∀ (l j k : Nat), l < n → j < 257 → k = 256 + 257 * l + j →
      k < 256 + 257 * n ∧ ¬ k < 256 ∧ (k - 256) / 257 = l ∧ (k - 256) % 257 = j :=
    fun l j k hl hj hk => by
      have : 257 * (l + 1) ≤ 257 * n := Nat.mul_le_mul_left _ hl
      omega
  have hleaf : leaf = leaf' := digest_eq_of_bits fun j hj => by
    have := h j (by omega)
    simpa only [PathWitness.toBits, hj, ↓reduceIte] using this
  have hsib : sib = sib' := Vector.ext fun l hl => digest_eq_of_bits fun j hj => by
    obtain ⟨k, hk⟩ : ∃ k, k = 256 + 257 * l + j := ⟨_, rfl⟩
    obtain ⟨below, past, layer, within⟩ := at' l j k hl (by omega) hk
    have := h k below
    simp only [PathWitness.toBits, past, layer, within, hl, hj, ↓reduceIte, ↓reduceDIte] at this
    exact this
  have hbits : bits = bits' := Vector.ext fun l hl => by
    obtain ⟨k, hk⟩ : ∃ k, k = 256 + 257 * l + 256 := ⟨_, rfl⟩
    obtain ⟨below, past, layer, within⟩ := at' l 256 k hl (by omega) hk
    have := h k below
    simp only [PathWitness.toBits, past, layer, within, hl, Nat.lt_irrefl, ↓reduceIte,
      ↓reduceDIte] at this
    exact this
  rw [hleaf, hsib, hbits]

theorem extract_sib (n : Nat) (env : Env) (l : Nat) (hl : l < n) :
    (extract n env).sib[l] = Blake3.digest (wordsOf env (handles n).path[l].1) := by
  simp [extract]

theorem extract_bits (n : Nat) (env : Env) (l : Nat) (hl : l < n) :
    (extract n env).bits[l] = (handles n).path[l].2.term.eval env 0 := by
  simp [extract]

/-- A bit of a digest of handles is a bit of a handle. -/
theorem digestBit_wordsOf (env : Env) (v : Vector (Value 32) 8) (j : Nat) (hj : j < 256) :
    digestBit (Blake3.digest (wordsOf env v)) j =
      (v[j / 32]'(by omega)).term.eval env (j % 32) := by
  have lane : j % 32 < 32 := Nat.mod_lt _ (by omega)
  rw [digestBit_digest _ _ hj, getElem_wordsOf, getLsbD_toWord]
  simp [lane]

/-- Each bit of the witness a witness's environment holds is a bit of a handle. -/
theorem toBits_extract (n i : Nat) (hi : i < PathWitness.bitCount n) :
    ∃ (t : Term) (j : Nat), ∀ env, (extract n env).toBits i = t.eval env j := by
  unfold PathWitness.bitCount at hi
  by_cases leaf : i < 256
  · refine ⟨((handles n).leaf[i / 32]'(by omega)).term, i % 32, fun env => ?_⟩
    simp only [PathWitness.toBits, leaf, ↓reduceIte]
    exact digestBit_wordsOf env _ i leaf
  · have layer : (i - 256) / 257 < n := by omega
    by_cases sib : (i - 256) % 257 < 256
    · have word : (i - 256) % 257 / 32 < 8 := by omega
      refine ⟨(((handles n).path[(i - 256) / 257]'layer).1[(i - 256) % 257 / 32]'word).term,
        (i - 256) % 257 % 32, fun env => ?_⟩
      simp only [PathWitness.toBits, leaf, layer, sib, ↓reduceIte, ↓reduceDIte]
      rw [extract_sib n env _ layer]
      exact digestBit_wordsOf env _ _ sib
    · refine ⟨((handles n).path[(i - 256) / 257]'layer).2.term, 0, fun env => ?_⟩
      simp only [PathWitness.toBits, leaf, layer, sib, ↓reduceIte, ↓reduceDIte]
      exact extract_bits n env _ layer

/-- **The Merkle path's system holds a path.** It accepts every root that has a leaf, position
and path; and whatever satisfies it holds, at fixed places, a leaf, position and path whose
Merkle root is the public input's root. -/
theorem decodes (n : Nat) (forProver : Bool) :
    ((circuit n).exported forProver).Decodes encodePublic (PathWitness.bitCount n)
      PathWitness.toBits (Relation n) := by
  refine Circuit.decodes (circuit n) forProver encodePublic (PathWitness.bitCount n)
    PathWitness.toBits (Relation n) (extract n) rfl (holds n) encodePublic_distinct
    (toBits_distinct n)
    (toBits_extract n) ?_
  intro pub W hsat
  obtain ⟨root, rfl⟩ := public_encodes pub
  obtain ⟨w, hw, hrel⟩ := sound n root W hsat
  have held : extract n ((circuit n).env (circuit n).compiled W) = w := Option.some.inj hw
  exact ⟨root, rfl, held ▸ hrel⟩

end Examples.MerklePath
