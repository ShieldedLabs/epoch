import Epoch.Proofs.Circuits.Action
import Epoch.Proofs.Spec.TransactionWithoutSpendAuthority

/-!
# Every bit of the witness is a bit of the circuit's vectors

The bytes a witness is written as (`Witness.encode`) are of values the program's handles hold, at
places that do not depend on the environment (`witnessBits_extract`). `Held` is that property of
a byte string, and is kept by joining strings, so the proof follows the encoding.
-/

namespace TransactionWithoutSpendAuthority

open Arithmetization Gadgets Gadgets.Blake3 Transaction

/-- The string is of `n` bytes in every environment, and each bit of it is a term's bit, the same
in every environment. -/
structure Held (n : Nat) (bytes : Env → List _root_.Blake3.Byte) : Prop where
  /-- Its length. -/
  length : ∀ env, (bytes env).length = n
  /-- Where each bit is. -/
  bit : ∀ i < 8 * n, ∃ (t : Term) (j : Nat), ∀ env, bitOf (bytes env) i = t.eval env j

theorem Held.append {m n : Nat} {f g : Env → List _root_.Blake3.Byte} (hf : Held m f)
    (hg : Held n g) : Held (m + n) fun env => f env ++ g env where
  length env := by rw [List.length_append, hf.length, hg.length]
  bit i hi := by
    by_cases h : i < 8 * m
    · obtain ⟨t, j, eq⟩ := hf.bit i h
      exact ⟨t, j, fun env => by rw [bitOf_append_left (by rw [hf.length]; exact h), eq]⟩
    · obtain ⟨t, j, eq⟩ := hg.bit (i - 8 * m) (by omega)
      exact ⟨t, j, fun env => by
        rw [bitOf_append_right (i := i - 8 * m) (by rw [hf.length]; omega), eq]⟩

/-- A run of strings of one length, each held. -/
theorem Held.flatMap {α : Type} {length N : Nat} (f : α → List _root_.Blake3.Byte)
    (hf : ∀ x, (f x).length = length) (v : Env → Vector α N)
    (h : ∀ k : Fin N, Held length fun env => f (v env)[k]) :
    Held (length * N) fun env => (v env).toList.flatMap f where
  length env := by rw [length_flatMap f hf, Vector.length_toList]
  bit i hi := by
    by_cases h0 : length = 0
    · subst h0; omega
    have hpos : 0 < 8 * length := by omega
    have hk : i / (8 * length) < N :=
      (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm N, Nat.mul_assoc]; exact hi)
    obtain ⟨t, j, eq⟩ := (h ⟨_, hk⟩).bit (i % (8 * length)) (Nat.mod_lt _ hpos)
    refine ⟨t, j, fun env => ?_⟩
    rw [bitOf_flatMap f hf (v env).toList (i / (8 * length)) (by simpa using hk)
      (Nat.mod_lt _ hpos) (by rw [← Nat.mul_assoc]; exact (Nat.div_add_mod _ _).symm), ← eq]
    simp

theorem Held.digest (v : DigestValue) : Held 32 fun env => (bytesOf env v).toList where
  length env := by simp
  bit i hi := ⟨(v[i / 32]'(by omega)).term, i % 32, fun env => by
    rw [bitOf_digest _ (by omega), bytesOf, _root_.Blake3.keyWords_digest, getElem_wordsOf, wordOf,
      getLsbD_toWord]
    simp [show i % 32 < 32 by omega]⟩

theorem Held.value (v : Value 64) : Held 8 fun env => littleEndian 8 (wordOf env v).toNat where
  length env := by simp
  bit i hi := ⟨v.term, i, fun env => by
    rw [bitOf_littleEndian _ _ hi, BitVec.testBit_toNat, wordOf, getLsbD_toWord]
    simp [show i < 64 by omega]⟩

theorem Held.diversifier (d : Value 88) :
    Held 11 fun env => (diversifierBytes (wordOf env d)).toList where
  length env := by simp
  bit i hi := ⟨d.term, i, fun env => by
    have h₁ : i / 8 < 11 := by omega
    have h₂ : i % 8 < 8 := by omega
    have h₃ : 8 * (i / 8) + i % 8 = i := by omega
    simp only [bitOf, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h₁), Option.getD_some, Vector.getElem_toList,
      diversifierBytes, Vector.getElem_ofFn, BitVec.getLsbD_extractLsb', h₃, wordOf,
      getLsbD_toWord]
    simp [h₂, show i < 88 by omega]⟩

/-- The position of an Action is held, a bit in each layer of the path. -/
theorem Held.position (s : SpentInputs) (n : NewInputs) :
    Held 4 fun env =>
      littleEndian 4 (actionOf (Wires.read env s) (Wires.read env n)).position.toNat where
  length env := by simp
  bit i hi := ⟨(s.2.2.2.2[i]'(by omega)).2.term, 0, fun env => by
    have h : (Wires.read env s).2.2.2.2 = Wires.read env s.2.2.2.2 := rfl
    rw [bitOf_littleEndian _ _ hi, testBit_position _ _ i (by omega), h]
    simp [Wires.read, wordOf]⟩

theorem siblings_actionOf (env : Env) (s : SpentInputs) (n : NewInputs) (l : Fin 32) :
    (actionOf (Wires.read env s) (Wires.read env n)).siblings[l] =
      bytesOf env s.2.2.2.2[l].1 := by
  have h : (Wires.read env s).2.2.2.2 = Wires.read env s.2.2.2.2 := rfl
  simp only [actionOf, h, Fin.getElem_fin, Vector.getElem_map]
  simp only [Wires.read, Vector.getElem_ofFn]
  rfl

/-- **An Action's private inputs are held.** -/
theorem Held.action (s : SpentInputs) (n : NewInputs) :
    Held 1183 fun env => (actionOf (Wires.read env s) (Wires.read env n)).encode := by
  have siblings : Held (32 * 32) fun env =>
      (actionOf (Wires.read env s) (Wires.read env n)).siblings.toList.flatMap (·.toList) :=
    Held.flatMap (fun d : Digest => d.toList) (fun d => by simp) _ fun l => by
      simp only [siblings_actionOf]
      exact Held.digest _
  exact ((((((((Held.diversifier s.1).append (Held.value s.2.1)).append
    (Held.digest s.2.2.1)).append (Held.digest s.2.2.2.1)).append (Held.position s n)).append
    siblings).append (Held.digest n.1)).append (Held.value n.2.1)).append (Held.digest n.2.2)

/-- **Every bit of the witness an environment holds is a bit of a handle.** -/
theorem witnessBits_extract (N i : Nat) (hi : i < witnessBitCount N) :
    ∃ (t : Term) (j : Nat), ∀ env, witnessBits (extract N env) i = t.eval env j := by
  have action : ∀ k : Fin N, Held 1183 fun env => ((extract N env).actions[k]).encode :=
    fun k => by
      have e : (fun env => ((extract N env).actions[k]).encode) = fun env =>
          (actionOf (Wires.read env (handles N).actions[k].1)
            (Wires.read env (handles N).actions[k].2)).encode := funext fun env => by
        simp only [extract, Fin.getElem_fin, Vector.getElem_ofFn]
      rw [e]
      exact Held.action _ _
  have actions := Held.flatMap ActionWitness.encode length_encode_action
    (fun env => (extract N env).actions) action
  have keys := (Held.digest (handles N).ak).append (Held.digest (handles N).nk)
  obtain ⟨t, j, eq⟩ := (keys.append actions).bit i hi
  refine ⟨t, j, fun env => ?_⟩
  rw [← eq env, witnessBits, Witness.encode]
  rfl

end TransactionWithoutSpendAuthority
