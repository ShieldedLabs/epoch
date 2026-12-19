import Epoch.Proofs.Circuits.RecoveryJoinSplit

/-!
# The Recovery JoinSplit's public input is its statement's

A public input on which a chip system the circuit lowers to is satisfiable is the encoding of
the statement the program's values hold (`encodePublic_eq_of_holds`): each public word's bits
below its value's width are the value's, which are the statement's number's, and its bits above
are zero. So soundness can start from any public input, and not only from a statement's
encoding.
-/

namespace Circuits.RecoveryJoinSplit

open R1CS (ChipSystem)
open Arithmetization Gadgets.FieldProduct Gadgets.JoinSplit

/-! ## The public values, by position -/

theorem publics_eq (h : Handles) :
    publics h = anchor.toList.map (·.term) ++ (fieldTerms h.first.nullifier ++
      (fieldTerms h.second.nullifier ++ (fieldTerms h.first.commitmentX ++
      (fieldTerms h.second.commitmentX ++ ([net.term] ++ sigHash.toList.map (·.term)))))) := by
  simp [publics]

/-- Public values 0 to 7 are the anchor's words. -/
theorem getElem?_publics_anchor (h : Handles) {k : Nat} (hk : k < 8) :
    (publics h)[k]? = some (publicValue 32 k).term := by
  rw [publics_eq, List.getElem?_append_left (by simp; exact hk)]
  simp [anchor, hk]

/-- Public value 24 is the net value. -/
theorem getElem?_publics_net (h : Handles) : (publics h)[24]? = some net.term := by
  rw [publics_eq, List.getElem?_append_right (by simp),
    List.getElem?_append_right (by simp [length_fieldTerms]),
    List.getElem?_append_right (by simp [length_fieldTerms]),
    List.getElem?_append_right (by simp [length_fieldTerms]),
    List.getElem?_append_right (by simp [length_fieldTerms])]
  simp [length_fieldTerms]

/-- Public values 25 to 32 are the signature hash's words. -/
theorem getElem?_publics_sigHash (h : Handles) {k : Nat} (hk : k < 8) :
    (publics h)[25 + k]? = some (publicValue 32 (25 + k)).term := by
  have hindex : 25 + k - 8 - 4 - 4 - 4 - 4 - 1 = k := by omega
  rw [publics_eq, List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [length_fieldTerms]; omega),
    List.getElem?_append_right (by simp [length_fieldTerms]; omega),
    List.getElem?_append_right (by simp [length_fieldTerms]; omega),
    List.getElem?_append_right (by simp [length_fieldTerms]; omega),
    List.getElem?_append_right (by simp [length_fieldTerms]; omega)]
  simp [length_fieldTerms, sigHash, hindex, hk]

/-! ## A statement's numbers, from the values that hold them -/

/-- The bits of a word's number are the word's. -/
theorem testBit_wordOf {w : Nat} (env : Env) (v : Value w) (row : Nat) :
    (wordOf env v).toNat.testBit row = (decide (row < w) && v.term.eval env row) := by
  rw [BitVec.testBit_toNat, wordOf, getLsbD_toWord]

/-- The bits of limb `l` of the number a field value holds are the bits of the value's limb `l`
below its width, and zero above. -/
theorem testBit_limb_value (env : Env) (x : FieldValue) {l : Nat} {t : Term}
    (ht : (fieldTerms x)[l]? = some t) {row : Nat} (hrow : row < 64) :
    (limb (x.value env) l).testBit row = (decide (row < t.width) && t.eval env row) := by
  have hl : l < 4 := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    rwa [length_fieldTerms] at this
  rw [testBit_limb _ _ hrow, Gadgets.ExpandSeed.testBit_value, fieldTerms_eq] at *
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · obtain rfl : x.low[0].term = t := by simpa using ht
    simp [Value.width_eq, hrow]
  · obtain rfl : x.low[1].term = t := by simpa using ht
    simp [Value.width_eq, hrow, show ¬ 64 * 1 + row < 64 by omega,
      show 64 * 1 + row < 128 by omega]
  · obtain rfl : x.low[2].term = t := by simpa using ht
    simp [Value.width_eq, hrow, show ¬ 64 * 2 + row < 64 by omega,
      show ¬ 64 * 2 + row < 128 by omega, show 64 * 2 + row < 192 by omega]
  · obtain rfl : x.top[0].term = t := by simpa using ht
    by_cases h63 : row < 63
    · simp [Value.width_eq, h63, show ¬ 64 * 3 + row < 64 by omega,
        show ¬ 64 * 3 + row < 128 by omega, show ¬ 64 * 3 + row < 192 by omega,
        show 64 * 3 + row < 255 by omega]
    · simp [Value.width_eq, h63, show ¬ 64 * 3 + row < 64 by omega,
        show ¬ 64 * 3 + row < 128 by omega, show ¬ 64 * 3 + row < 192 by omega,
        show ¬ 64 * 3 + row < 255 by omega]

/-- **The statement's numbers are the public values'.** For a statement whose anchor, net value
and signature hash are what the public inputs hold, and whose nullifiers and commitments' `x`
have the numbers the handles' field values hold, the bits of its public number `j` are the bits
of public value `j` below the value's width, and zero above. -/
theorem testBit_publicNat {env : Env} {h : Handles} {s : _root_.RecoveryJoinSplit.Statement}
    (hanchor : s.anchor = Blake3.digest (wordsOf env anchor))
    (hnullifier₀ : (s.nullifier 0).val = h.first.nullifier.value env)
    (hnullifier₁ : (s.nullifier 1).val = h.second.nullifier.value env)
    (hcommitment₀ : (s.commitmentX 0).val = h.first.commitmentX.value env)
    (hcommitment₁ : (s.commitmentX 1).val = h.second.commitmentX.value env)
    (hnet : s.net = wordOf env net)
    (hsigHash : s.sigHash = Blake3.digest (wordsOf env sigHash))
    {j : Nat} {t : Term} (ht : (publics h)[j]? = some t) {row : Nat} (hrow : row < 64) :
    (publicNat s j).testBit row = (decide (row < t.width) && t.eval env row) := by
  have hj : j < 33 := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    rwa [length_publics] at this
  by_cases h8 : j < 8
  · obtain rfl : (publicValue 32 j).term = t :=
      Option.some.inj ((getElem?_publics_anchor h h8).symm.trans ht)
    rw [publicNat_anchor s h8, hanchor, Blake3.keyWords_digest,
      show (wordsOf env anchor)[j] = wordOf env (publicValue 32 j) by simp [wordsOf, anchor],
      testBit_wordOf, Value.width_eq]
  by_cases h12 : j < 12
  · obtain ⟨l, rfl⟩ : ∃ l, j = 8 + l := ⟨j - 8, by omega⟩
    have hl : l < 4 := by omega
    rw [(publicNat_field s hl).1, hnullifier₀]
    exact testBit_limb_value env _ (((getElem?_publics_field h hl).1).symm.trans ht) hrow
  by_cases h16 : j < 16
  · obtain ⟨l, rfl⟩ : ∃ l, j = 12 + l := ⟨j - 12, by omega⟩
    have hl : l < 4 := by omega
    rw [(publicNat_field s hl).2.1, hnullifier₁]
    exact testBit_limb_value env _ (((getElem?_publics_field h hl).2.1).symm.trans ht) hrow
  by_cases h20 : j < 20
  · obtain ⟨l, rfl⟩ : ∃ l, j = 16 + l := ⟨j - 16, by omega⟩
    have hl : l < 4 := by omega
    rw [(publicNat_field s hl).2.2.1, hcommitment₀]
    exact testBit_limb_value env _ (((getElem?_publics_field h hl).2.2.1).symm.trans ht) hrow
  by_cases h24 : j < 24
  · obtain ⟨l, rfl⟩ : ∃ l, j = 20 + l := ⟨j - 20, by omega⟩
    have hl : l < 4 := by omega
    rw [(publicNat_field s hl).2.2.2, hcommitment₁]
    exact testBit_limb_value env _ (((getElem?_publics_field h hl).2.2.2).symm.trans ht) hrow
  by_cases h24' : j = 24
  · subst h24'
    obtain rfl : net.term = t := Option.some.inj ((getElem?_publics_net h).symm.trans ht)
    rw [publicNat_net, hnet, testBit_wordOf, Value.width_eq]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 25 + k := ⟨j - 25, by omega⟩
    have hk : k < 8 := by omega
    obtain rfl : (publicValue 32 (25 + k)).term = t :=
      Option.some.inj ((getElem?_publics_sigHash h hk).symm.trans ht)
    rw [publicNat_sigHash s hk, hsigHash, Blake3.keyWords_digest,
      show (wordsOf env sigHash)[k] = wordOf env (publicValue 32 (25 + k)) by
        simp [wordsOf, sigHash],
      testBit_wordOf, Value.width_eq]

/-! ## The public input -/

/-- The public values' widths, in a circuit that lowers. The program is arbitrary here, so
nothing evaluates it. -/
theorem publicWidths_of_lower {α : Type} (program : CircuitM α) (publics : α → List Term)
    {C : ChipSystem} (hC : (assemble program publics).lower = some C) :
    (assemble program publics).publicWidths =
      ((publics (program {}).1).map (·.width)).toArray := by
  show (assembled program publics).1.publicWidths = _
  exact assembled_publicWidths hC

/-- **A satisfiable public input is the encoding of the statement the program's values hold.**
For every chip system `C` the circuit lowers to and every public input `pub` on which some
witness satisfies `C`, a statement that the values hold, in the environment the witness gives,
encodes to `pub`. -/
theorem encodePublic_eq_of_holds (T : Tables) {C : ChipSystem}
    (hC : (circuit T).lower = some C) (pub : R1CS.PublicInput C.publicWords)
    (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies pub W)
    {s : _root_.RecoveryJoinSplit.Statement}
    (hanchor : s.anchor = Blake3.digest (wordsOf (assembledVal (program T) publics
      ⟨vectorBits (circuit T) C W, publicBits C pub⟩) anchor))
    (hnullifier₀ : (s.nullifier 0).val = (handles T).first.nullifier.value
      (assembledVal (program T) publics ⟨vectorBits (circuit T) C W, publicBits C pub⟩))
    (hnullifier₁ : (s.nullifier 1).val = (handles T).second.nullifier.value
      (assembledVal (program T) publics ⟨vectorBits (circuit T) C W, publicBits C pub⟩))
    (hcommitment₀ : (s.commitmentX 0).val = (handles T).first.commitmentX.value
      (assembledVal (program T) publics ⟨vectorBits (circuit T) C W, publicBits C pub⟩))
    (hcommitment₁ : (s.commitmentX 1).val = (handles T).second.commitmentX.value
      (assembledVal (program T) publics ⟨vectorBits (circuit T) C W, publicBits C pub⟩))
    (hnet : s.net = wordOf (assembledVal (program T) publics
      ⟨vectorBits (circuit T) C W, publicBits C pub⟩) net)
    (hsigHash : s.sigHash = Blake3.digest (wordsOf (assembledVal (program T) publics
      ⟨vectorBits (circuit T) C W, publicBits C pub⟩) sigHash)) :
    encodePublic C s = pub := by
  obtain ⟨-, hpubs⟩ := assemble_sound (program T) publics hC pub W hsat
  have hpw := publicWords_eq T hC
  rw [← handles_eq] at hpubs
  funext j
  have hj : j.val < 33 := hpw ▸ j.isLt
  have hlen : j.val < (publics (handles T)).length := by rw [length_publics]; exact hj
  have ht : (publics (handles T))[j.val]? = some (publics (handles T))[j.val] :=
    List.getElem?_eq_getElem hlen
  apply BitVec.eq_of_getLsbD_eq
  intro row hrow
  rw [encodePublic, BitVec.getLsbD_ofNat]
  simp only [hrow, decide_true, Bool.true_and]
  rw [testBit_publicNat hanchor hnullifier₀ hnullifier₁ hcommitment₀ hcommitment₁ hnet hsigHash
    ht hrow]
  by_cases hw : row < (publics (handles T))[j.val].width
  · -- Below the value's width the public word's bits are the value's.
    have := congrArg (·.getLsbD row) (hpubs j.val hlen)
    simp only [getLsbD_toWord, hw, decide_true, Bool.true_and] at this
    simp only [hw, decide_true, Bool.true_and]
    refine this.symm.trans ?_
    simp [publicBits, j.isLt]
  · -- Above it they are zero.
    simp only [hw, decide_false, Bool.false_and]
    refine (Circuit.publicInput_canonical (assemble (program T) publics) hC pub W hsat j row
      ?_).symm
    rw [publicWidths_of_lower (program T) publics hC, ← handles_eq,
      getElem!_pos _ _ (by simp [length_publics]; exact hj)]
    simp only [List.getElem_toArray, List.getElem_map]
    omega

end Circuits.RecoveryJoinSplit
