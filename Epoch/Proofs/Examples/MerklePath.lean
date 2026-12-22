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
Every public input is some root's (`public_encodes`).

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
      (fun _ _ => True) (fun _ _ => True) (privateInputs w) := by
  unfold program
  refine Honest.seq (privateInputs_honest 8 32 (Blake3.keyWords w.leaf)) (fun leaf c₁ h₁ hleaf =>
    Honest.seqSpec (notePath_honest (w.sib.map Blake3.keyWords) (w.bits.map BitVec.ofBool)
        leaf hleaf) (notePath_spec n leaf)
      fun ⟨path, rootV⟩ c₂ h₂ hroot =>
        Honest.seq (assertPublicWords_honest rootV (publicValues 4) fun e he j => ?_)
          fun _ c₃ _ _ => Honest.pure trivial fun _ _ => trivial) (by simp [privateInputs])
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

/-- **The Merkle path's system accepts exactly the roots that have a path.** -/
theorem decides (n : Nat) : (circuit n).flat.Decides encodePublic (Relation n) := by
  rw [Circuit.flat_eq]
  refine ⟨rfl, fun pub => ⟨fun ⟨W, hsat⟩ => ?_, ?_⟩⟩
  · obtain ⟨root, rfl⟩ := public_encodes pub
    obtain ⟨w, -, hrel⟩ := sound n root W hsat
    exact ⟨root, w, rfl, hrel⟩
  · rintro ⟨root, w, rfl, hrel⟩
    exact ⟨_, complete n root w hrel⟩

end Examples.MerklePath
