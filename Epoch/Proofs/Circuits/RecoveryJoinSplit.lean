import Epoch.Circuits.RecoveryJoinSplitCircuit
import Epoch.Proofs.Gadgets.ExpandSeed
import Epoch.Proofs.Arithmetization.Lowering
import Epoch.Proofs.Spec.Blake3

/-!
# The Recovery JoinSplit circuit's public values

Where the circuit's public values hold the public words of a statement `s`, a statement whose
fields are what the program's values hold is `s` (`statement_eq`): the anchor and the signature
hash are the bytes of their words, the net value is its word, and each nullifier and commitment's
`x` is the field element whose number has the public limbs. A chip system the circuit lowers to
has 33 public words (`publicWords_eq`).

Nothing here evaluates the program: every statement is about arbitrary handles.
-/

namespace Circuits.RecoveryJoinSplit

open R1CS (ChipSystem)
open Arithmetization Gadgets.FieldProduct Gadgets.JoinSplit

/-! ## The public values -/

theorem fieldTerms_eq (x : FieldValue) :
    fieldTerms x = [x.low[0].term, x.low[1].term, x.low[2].term, x.top[0].term] := by
  have hlow : x.low.toList = [x.low[0], x.low[1], x.low[2]] := by
    apply List.ext_getElem (by simp); intro i h₁ h₂
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at h₂; omega
    rcases this with rfl | rfl | rfl <;> simp
  rw [fieldTerms, hlow]; rfl

theorem length_fieldTerms (x : FieldValue) : (fieldTerms x).length = 4 := by
  rw [fieldTerms_eq]; rfl

theorem length_publics (h : Handles) : (publics h).length = 33 := by
  simp [publics, length_fieldTerms]

/-- Public values `first` to `first + 3`, for `first` 8, 12, 16 and 20, are the limbs of the
first and second nullifier and of the first and second commitment's `x`. -/
theorem getElem?_publics_field (h : Handles) {l : Nat} (hl : l < 4) :
    (publics h)[8 + l]? = (fieldTerms h.first.nullifier)[l]? ∧
    (publics h)[12 + l]? = (fieldTerms h.second.nullifier)[l]? ∧
    (publics h)[16 + l]? = (fieldTerms h.first.commitmentX)[l]? ∧
    (publics h)[20 + l]? = (fieldTerms h.second.commitmentX)[l]? := by
  have hanchor : (anchor.toList.map (·.term)).length = 8 := by simp
  have e : publics h = anchor.toList.map (·.term) ++ (fieldTerms h.first.nullifier ++
      (fieldTerms h.second.nullifier ++ (fieldTerms h.first.commitmentX ++
      (fieldTerms h.second.commitmentX ++ ([net.term] ++ sigHash.toList.map (·.term)))))) := by
    simp [publics]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), hanchor, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_fieldTerms]; exact hl)]
  · rw [List.getElem?_append_right (by omega), hanchor,
      List.getElem?_append_right (by rw [length_fieldTerms]; omega), length_fieldTerms,
      show 12 + l - 8 - 4 = l by omega,
      List.getElem?_append_left (by rw [length_fieldTerms]; exact hl)]
  · rw [List.getElem?_append_right (by omega), hanchor,
      List.getElem?_append_right (by rw [length_fieldTerms]; omega), length_fieldTerms,
      List.getElem?_append_right (by rw [length_fieldTerms]; omega), length_fieldTerms,
      show 16 + l - 8 - 4 - 4 = l by omega,
      List.getElem?_append_left (by rw [length_fieldTerms]; exact hl)]
  · rw [List.getElem?_append_right (by omega), hanchor,
      List.getElem?_append_right (by rw [length_fieldTerms]; omega), length_fieldTerms,
      List.getElem?_append_right (by rw [length_fieldTerms]; omega), length_fieldTerms,
      List.getElem?_append_right (by rw [length_fieldTerms]; omega), length_fieldTerms,
      show 20 + l - 8 - 4 - 4 - 4 = l by omega,
      List.getElem?_append_left (by rw [length_fieldTerms]; exact hl)]

/-- A chip system that the circuit of a program lowers to has one public word per public value.
The program is arbitrary here, so nothing evaluates it. -/
theorem publicWords_of_lower {α : Type} (program : CircuitM α) (publics : α → List Term)
    {C : ChipSystem} (hC : (assemble program publics).lower = some C) :
    C.publicWords = (publics (program {}).1).length :=
  (Circuit.lower_publicWords _ hC).trans (by
    show (assembled program publics).1.publicWidths.size = _
    simp [assembled_publicWidths hC])

theorem publicWords_eq (T : Tables) {C : ChipSystem} (hC : (circuit T).lower = some C) :
    C.publicWords = 33 :=
  (publicWords_of_lower (program T) publics hC).trans (length_publics (program T {}).1)

/-! ## A statement's public words -/

/-- The bits of a limb are the number's. -/
theorem testBit_limb (n l : Nat) {row : Nat} (hrow : row < 64) :
    (limb n l).testBit row = n.testBit (64 * l + row) := by
  rw [limb, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hrow, Nat.add_comm]

theorem publicNat_anchor (s : _root_.RecoveryJoinSplit.Statement) {k : Nat} (hk : k < 8) :
    publicNat s k = (Blake3.keyWords s.anchor)[k].toNat := by
  simp [publicNat, hk]

theorem publicNat_net (s : _root_.RecoveryJoinSplit.Statement) :
    publicNat s 24 = s.net.toNat := by simp [publicNat]

theorem publicNat_sigHash (s : _root_.RecoveryJoinSplit.Statement) {k : Nat} (hk : k < 8) :
    publicNat s (25 + k) = (Blake3.keyWords s.sigHash)[k].toNat := by
  simp only [publicNat, show ¬ 25 + k < 8 by omega, show ¬ 25 + k < 12 by omega,
    show ¬ 25 + k < 16 by omega, show ¬ 25 + k < 20 by omega, show ¬ 25 + k < 24 by omega,
    show ¬ 25 + k = 24 by omega, show 25 + k < 33 by omega, ↓reduceDIte, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- Public words `first` to `first + 3`, for `first` 8, 12, 16 and 20, are the limbs of the
first and second nullifier and of the first and second commitment's `x`. -/
theorem publicNat_field (s : _root_.RecoveryJoinSplit.Statement) {l : Nat} (hl : l < 4) :
    publicNat s (8 + l) = limb (s.nullifier 0).val l ∧
    publicNat s (12 + l) = limb (s.nullifier 1).val l ∧
    publicNat s (16 + l) = limb (s.commitmentX 0).val l ∧
    publicNat s (20 + l) = limb (s.commitmentX 1).val l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [publicNat, show ¬ 8 + l < 8 by omega, show 8 + l < 12 by omega, ↓reduceDIte,
      ↓reduceIte, Nat.add_sub_cancel_left]
  · simp only [publicNat, show ¬ 12 + l < 8 by omega, show ¬ 12 + l < 12 by omega,
      show 12 + l < 16 by omega, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
  · simp only [publicNat, show ¬ 16 + l < 8 by omega, show ¬ 16 + l < 12 by omega,
      show ¬ 16 + l < 16 by omega, show 16 + l < 20 by omega, ↓reduceDIte, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · simp only [publicNat, show ¬ 20 + l < 8 by omega, show ¬ 20 + l < 12 by omega,
      show ¬ 20 + l < 16 by omega, show ¬ 20 + l < 20 by omega, show 20 + l < 24 by omega,
      ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]

/-! ## What the public values hold -/

/-- The public inputs' bits are those of statement `s`'s numbers. -/
def PublicBits (env : Env) (s : _root_.RecoveryJoinSplit.Statement) : Prop :=
  ∀ j < 33, ∀ row < 64, env (.publicValue j) row = (publicNat s j).testBit row

/-- The public values' bits are those of statement `s`'s numbers. -/
def PublicsHold (env : Env) (h : Handles) (s : _root_.RecoveryJoinSplit.Statement) : Prop :=
  ∀ j t, (publics h)[j]? = some t → ∀ row < t.width, row < 64 →
    t.eval env row = (publicNat s j).testBit row

/-- A public input's word, from the statement's numbers. -/
theorem wordOf_publicValue {env : Env} {s : _root_.RecoveryJoinSplit.Statement}
    (hbits : PublicBits env s) (w j : Nat) (hj : j < 33) (hw : w ≤ 64) :
    wordOf env (publicValue w j) = BitVec.ofNat w (publicNat s j) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [wordOf, getLsbD_toWord, BitVec.getLsbD_ofNat, publicValue, Value.eval_whole _ _ _ hi,
    hbits j hj i (by omega)]

/-- **The anchor.** Its words hold the statement's anchor. -/
theorem digest_anchor {env : Env} {s : _root_.RecoveryJoinSplit.Statement}
    (hbits : PublicBits env s) : Blake3.digest (wordsOf env anchor) = s.anchor := by
  have hwords : wordsOf env anchor = Blake3.keyWords s.anchor := by
    apply Vector.ext; intro k hk
    rw [show (wordsOf env anchor)[k] = wordOf env (publicValue 32 k) by simp [wordsOf, anchor],
      wordOf_publicValue hbits 32 k (by omega) (by decide), publicNat_anchor s hk]
    simp
  rw [hwords, Blake3.digest_keyWords]

/-- **The signature hash.** Its words hold the statement's signature hash. -/
theorem digest_sigHash {env : Env} {s : _root_.RecoveryJoinSplit.Statement}
    (hbits : PublicBits env s) : Blake3.digest (wordsOf env sigHash) = s.sigHash := by
  have hwords : wordsOf env sigHash = Blake3.keyWords s.sigHash := by
    apply Vector.ext; intro k hk
    rw [show (wordsOf env sigHash)[k] = wordOf env (publicValue 32 (25 + k)) by
        simp [wordsOf, sigHash],
      wordOf_publicValue hbits 32 (25 + k) (by omega) (by decide), publicNat_sigHash s hk]
    simp
  rw [hwords, Blake3.digest_keyWords]

/-- **The net value.** Its word holds the statement's net value. -/
theorem wordOf_net {env : Env} {s : _root_.RecoveryJoinSplit.Statement}
    (hbits : PublicBits env s) : wordOf env net = s.net := by
  rw [net, wordOf_publicValue hbits 64 24 (by decide) (by decide), publicNat_net]
  simp

/-- A field value whose limbs' bits are those of the limbs of a number below `2^255` holds that
number. -/
theorem value_eq_of_limbs (env : Env) (x : FieldValue) {n : Nat} (hn : n < 2 ^ 255)
    (hterms : ∀ l t, (fieldTerms x)[l]? = some t → ∀ row < t.width, row < 64 →
      t.eval env row = (limb n l).testBit row) : x.value env = n := by
  have hlow : ∀ l (hl : l < 3) row, row < 64 →
      x.low[l].term.eval env row = n.testBit (64 * l + row) := by
    intro l hl row hrow
    rw [← testBit_limb n l hrow]
    refine hterms l _ ?_ row (by rw [Value.width_eq]; exact hrow) hrow
    rw [fieldTerms_eq]
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have htop : ∀ row, row < 63 → x.top[0].term.eval env row = n.testBit (192 + row) := by
    intro row hrow
    rw [← testBit_limb n 3 (show row < 64 by omega)]
    refine hterms 3 _ ?_ row (by rw [Value.width_eq]; exact hrow) (by omega)
    rw [fieldTerms_eq]; rfl
  apply Nat.eq_of_testBit_eq; intro k
  rw [Gadgets.ExpandSeed.testBit_value]
  by_cases h0 : k < 64
  · rw [ite_eq_left h0, hlow 0 (by decide) k h0, show 64 * 0 + k = k by omega]
  rw [ite_eq_right h0]
  by_cases h1 : k < 128
  · rw [ite_eq_left h1, hlow 1 (by decide) (k - 64) (by omega),
      show 64 * 1 + (k - 64) = k by omega]
  rw [ite_eq_right h1]
  by_cases h2 : k < 192
  · rw [ite_eq_left h2, hlow 2 (by decide) (k - 128) (by omega),
      show 64 * 2 + (k - 128) = k by omega]
  rw [ite_eq_right h2]
  by_cases h3 : k < 255
  · rw [ite_eq_left h3, htop (k - 192) (by omega), show 192 + (k - 192) = k by omega]
  rw [ite_eq_right h3]
  exact (Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- A field element's number is below `2^255`. -/
theorem val_lt (x : Pallas.Base) : x.val < 2 ^ 255 :=
  Nat.lt_trans x.isLt (by decide)

/-- **The statement the public values hold is the encoded one.** Where the public inputs' and
the public values' bits are those of statement `s`'s numbers, a statement whose anchor, net value
and signature hash are what the public inputs hold, and whose nullifiers and commitments' `x`
have the numbers the handles' field values hold, is `s`. -/
theorem statement_eq {env : Env} {h : Handles} {s s' : _root_.RecoveryJoinSplit.Statement}
    (hbits : PublicBits env s) (hpublics : PublicsHold env h s)
    (hanchor : s'.anchor = Blake3.digest (wordsOf env anchor))
    (hnullifier₀ : (s'.nullifier 0).val = h.first.nullifier.value env)
    (hnullifier₁ : (s'.nullifier 1).val = h.second.nullifier.value env)
    (hcommitment₀ : (s'.commitmentX 0).val = h.first.commitmentX.value env)
    (hcommitment₁ : (s'.commitmentX 1).val = h.second.commitmentX.value env)
    (hnet : s'.net = wordOf env net)
    (hsigHash : s'.sigHash = Blake3.digest (wordsOf env sigHash)) : s' = s := by
  -- A public field value holds the number whose limbs are its public words.
  have hvalue : ∀ (x : FieldValue) (a : Pallas.Base) (first : Nat),
      (∀ l < 4, (publics h)[first + l]? = (fieldTerms x)[l]?) →
      (∀ l < 4, publicNat s (first + l) = limb a.val l) → x.value env = a.val := by
    intro x a first hx hnat
    refine value_eq_of_limbs env x (val_lt a) fun l t ht row hw hrow => ?_
    have hl : l < 4 := by
      have := (List.getElem?_eq_some_iff.mp ht).1
      rwa [length_fieldTerms] at this
    rw [← hnat l hl]
    exact hpublics (first + l) t ((hx l hl).trans ht) row hw hrow
  have hn₀ := hnullifier₀.trans (hvalue h.first.nullifier (s.nullifier 0) 8
    (fun l hl => (getElem?_publics_field h hl).1) (fun l hl => (publicNat_field s hl).1))
  have hn₁ := hnullifier₁.trans (hvalue h.second.nullifier (s.nullifier 1) 12
    (fun l hl => (getElem?_publics_field h hl).2.1) (fun l hl => (publicNat_field s hl).2.1))
  have hc₀ := hcommitment₀.trans (hvalue h.first.commitmentX (s.commitmentX 0) 16
    (fun l hl => (getElem?_publics_field h hl).2.2.1) (fun l hl => (publicNat_field s hl).2.2.1))
  have hc₁ := hcommitment₁.trans (hvalue h.second.commitmentX (s.commitmentX 1) 20
    (fun l hl => (getElem?_publics_field h hl).2.2.2) (fun l hl => (publicNat_field s hl).2.2.2))
  obtain ⟨anchor', nullifier', commitmentX', net', sigHash'⟩ := s'
  obtain ⟨anchor₀, nullifier₀, commitmentX₀, net₀, sigHash₀⟩ := s
  simp only at hanchor hn₀ hn₁ hc₀ hc₁ hnet hsigHash
  have e₁ : anchor' = anchor₀ := hanchor.trans (digest_anchor hbits)
  have e₂ : nullifier' = nullifier₀ := by
    funext j
    match j with
    | ⟨0, _⟩ => exact Fin.ext hn₀
    | ⟨1, _⟩ => exact Fin.ext hn₁
  have e₃ : commitmentX' = commitmentX₀ := by
    funext j
    match j with
    | ⟨0, _⟩ => exact Fin.ext hc₀
    | ⟨1, _⟩ => exact Fin.ext hc₁
  have e₄ : net' = net₀ := hnet.trans (wordOf_net hbits)
  have e₅ : sigHash' = sigHash₀ := hsigHash.trans (digest_sigHash hbits)
  rw [e₁, e₂, e₃, e₄, e₅]

end Circuits.RecoveryJoinSplit
