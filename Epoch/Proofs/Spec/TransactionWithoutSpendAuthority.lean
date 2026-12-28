import Epoch.Proofs.Gadgets.Public
import Epoch.Proofs.R1CS
import Epoch.Proofs.Spec.Blake3
import Epoch.Spec.TransactionWithoutSpendAuthority

/-!
# How the transaction's public input and witness are written

The public words of a statement, field by field: each 32-byte value is four words
(`encodePublic_sighash` and those after it), and the value balance and the flags one each. So no
two statements have the same words (`encodePublic_distinct`), and words whose flags are zero
above the two are some statement's (`public_encodes`). No two witnesses are written as the same
bits (`witnessBits_distinct`).
-/

namespace TransactionWithoutSpendAuthority

open Blake3 Transaction Gadgets

/-! ## Bits of byte strings -/

theorem bitOf_append_left {l₁ l₂ : List Byte} {i : Nat} (h : i < 8 * l₁.length) :
    bitOf (l₁ ++ l₂) i = bitOf l₁ i := by
  simp only [bitOf, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

theorem bitOf_append_right {l₁ l₂ : List Byte} {i n : Nat} (h : n = 8 * l₁.length + i) :
    bitOf (l₁ ++ l₂) n = bitOf l₂ i := by
  subst h
  simp only [bitOf, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  have h₁ : (8 * l₁.length + i) / 8 - l₁.length = i / 8 := by omega
  have h₂ : (8 * l₁.length + i) % 8 = i % 8 := by omega
  rw [h₁, h₂]

/-- Byte strings of one length with the same bits are the same. -/
theorem eq_of_bitOf {l₁ l₂ : List Byte} (hl : l₁.length = l₂.length)
    (h : ∀ i < 8 * l₁.length, bitOf l₁ i = bitOf l₂ i) : l₁ = l₂ := by
  refine List.ext_getElem hl fun j h₁ h₂ => BitVec.eq_of_getLsbD_eq fun k hk => ?_
  have := h (8 * j + k) (by omega)
  simpa [bitOf, show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega, h₁, h₂]
    using this

/-- Bit `i` of string `a` of a run of strings of `length` bytes. -/
theorem bitOf_flatMap {α : Type} {length : Nat} (f : α → List Byte)
    (hf : ∀ x, (f x).length = length) :
    ∀ (xs : List α) (a : Nat) (h : a < xs.length) {i n : Nat}, i < 8 * length →
      n = 8 * (length * a) + i → bitOf (xs.flatMap f) n = bitOf (f xs[a]) i
  | x :: xs, 0, _, i, n, hi, hn => by
    rw [List.flatMap_cons, bitOf_append_left (by rw [hf]; omega), hn]
    simp
  | x :: xs, a + 1, h, i, n, hi, hn => by
    rw [List.flatMap_cons, bitOf_append_right (i := 8 * (length * a) + i)
      (by rw [hf, hn, Nat.mul_succ]; omega)]
    exact bitOf_flatMap f hf xs a (by simpa using h) hi rfl

theorem length_flatMap {α : Type} {length : Nat} (f : α → List Byte)
    (hf : ∀ x, (f x).length = length) (xs : List α) :
    (xs.flatMap f).length = length * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

@[simp] theorem length_littleEndian (b x : Nat) : (littleEndian b x).length = b := by
  simp [littleEndian]

/-- A bit of a number's little-endian bytes is the number's. -/
theorem bitOf_littleEndian (b x : Nat) {i : Nat} (h : i < 8 * b) :
    bitOf (littleEndian b x) i = x.testBit i := by
  have hj : i / 8 < b := by omega
  simp only [bitOf, littleEndian, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using hj), Option.getD_some, List.getElem_ofFn,
    BitVec.getLsbD_ofNat, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul,
    Nat.testBit_div_two_pow]
  simp [show i % 8 < 8 by omega, show i % 8 + 8 * (i / 8) = i by omega]

/-- A bit of 32 bytes is that of their words. -/
theorem bitOf_digest (d : Digest) {i : Nat} (h : i < 256) :
    bitOf d.toList i = (keyWords d)[i / 32].getLsbD (i % 32) := by
  have hd : d.toList = (keyWords d).toList.flatMap bytesOfWord := by
    rw [← toList_digest, digest_keyWords]
  have hj : i / 8 < ((keyWords d).toList.flatMap bytesOfWord).length := by
    rw [length_flatMap_bytesOfWord]; simp; omega
  rw [bitOf, hd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    getElem_flatMap_bytesOfWord]
  have h₁ : i / 8 / 4 = i / 32 := by omega
  have h₂ : 8 * (i / 8 % 4) + i % 8 = i % 32 := by omega
  simp [h₁, h₂, show i % 8 < 8 by omega]

/-! ## 32-byte values as public words -/

/-- Word `j` of the four 64-bit words of 32 bytes. -/
def digestWord (d : Digest) (j : Fin 4) : BitVec 64 :=
  joined (keyWords d)[2 * j.val] (keyWords d)[2 * j.val + 1]

/-- Bytes with the same four words are the same. -/
theorem digestWord_inj {d d' : Digest} (h : ∀ j, digestWord d j = digestWord d' j) : d = d' := by
  rw [← digest_keyWords d, ← digest_keyWords d']
  congr 1
  refine Vector.ext fun i hi => ?_
  have word := joined_inj (h ⟨i / 2, by omega⟩)
  rcases Nat.mod_two_eq_zero_or_one i with even | odd
  · simpa only [show 2 * (i / 2) = i by omega] using word.1
  · simpa only [show 2 * (i / 2) + 1 = i by omega] using word.2

/-- The 32 bytes of four words. -/
def digestOf (words : Fin 4 → BitVec 64) : Digest :=
  digest (Vector.ofFn fun k : Fin 8 =>
    (words ⟨k.val / 2, by omega⟩).extractLsb' (32 * (k.val % 2)) 32)

theorem digestWord_digestOf (words : Fin 4 → BitVec 64) (j : Fin 4) :
    digestWord (digestOf words) j = words j := by
  have h₀ : (⟨2 * j.val / 2, by omega⟩ : Fin 4) = j := Fin.ext (by simp)
  have h₁ : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin 4) = j := Fin.ext (by simp; omega)
  simp only [digestWord, digestOf, keyWords_digest, Vector.getElem_ofFn, h₀, h₁,
    show 2 * j.val % 2 = 0 by omega, show (2 * j.val + 1) % 2 = 1 by omega]
  exact joined_halves (words j)

/-- The bits of a word of 32 bytes are the bytes' bits. -/
theorem getLsbD_digestWord (d : Digest) (j : Fin 4) {k : Nat} (hk : k < 64) :
    (digestWord d j).getLsbD k = bitOf d.toList (64 * j.val + k) := by
  rw [bitOf_digest d (by omega), digestWord, getLsbD_joined]
  split
  · have h₁ : (64 * j.val + k) / 32 = 2 * j.val := by omega
    have h₂ : (64 * j.val + k) % 32 = k := by omega
    simp only [h₁, h₂]
  · have h₁ : (64 * j.val + k) / 32 = 2 * j.val + 1 := by omega
    have h₂ : (64 * j.val + k) % 32 = k - 32 := by omega
    simp only [h₁, h₂]

/-! ## The public words, field by field -/

variable {N : Nat}

theorem getLsbD_encodePublic (x : Statement N) (j : Fin (publicWordCount N)) {k : Nat}
    (hk : k < 64) : (encodePublic x j).getLsbD k = bitOf x.encode (64 * j.val + k) :=
  R1CS.getLsbD_pack64 (fun k => bitOf x.encode (64 * j.val + k.val)) ⟨k, hk⟩

/-- Words whose bits are those of the 32 bytes at word `first` of the string are the bytes'. -/
theorem encodePublic_digest (x : Statement N) (d : Digest) (first : Nat)
    (h : ∀ i < 256, bitOf x.encode (64 * first + i) = bitOf d.toList i) (j : Fin 4)
    (hj : first + j.val < publicWordCount N) :
    encodePublic x ⟨first + j.val, hj⟩ = digestWord d j :=
  BitVec.eq_of_getLsbD_eq fun k hk => by
    rw [getLsbD_encodePublic x _ hk, getLsbD_digestWord d j hk, ← h _ (by omega)]
    congr 1
    simp only
    omega

theorem encodePublic_sighash (x : Statement N) (j : Fin 4) :
    encodePublic x ⟨0 + j.val, by unfold publicWordCount; omega⟩ = digestWord x.sighash j :=
  encodePublic_digest x _ 0 (fun i hi => by
    simp only [Statement.encode, List.append_assoc]
    rw [bitOf_append_left (by simp; omega), Nat.mul_zero, Nat.zero_add]) j _

theorem encodePublic_anchor (x : Statement N) (j : Fin 4) :
    encodePublic x ⟨4 + j.val, by unfold publicWordCount; omega⟩ = digestWord x.anchor j :=
  encodePublic_digest x _ 4 (fun i hi => by
    simp only [Statement.encode, List.append_assoc]
    rw [bitOf_append_right (i := i) (by simp), bitOf_append_left (by simp; omega)]) j _

theorem encodePublic_balance (x : Statement N) :
    encodePublic x ⟨8, by unfold publicWordCount; omega⟩ = x.valueBalance :=
  BitVec.eq_of_getLsbD_eq fun k hk => by
    rw [getLsbD_encodePublic x _ hk]
    simp only [Statement.encode, List.append_assoc]
    rw [bitOf_append_right (i := 256 + k) (by simp; omega),
      bitOf_append_right (i := k) (by simp), bitOf_append_left (by simp; omega),
      bitOf_littleEndian _ _ (by omega), BitVec.testBit_toNat]

/-- The word of flags. -/
def flagsOf (spends outputs : Bool) : BitVec 64 :=
  BitVec.ofNat 64 (spends.toNat + 2 * outputs.toNat)

theorem encodePublic_flags (x : Statement N) :
    encodePublic x ⟨9, by unfold publicWordCount; omega⟩ =
      flagsOf x.enableSpends x.enableOutputs :=
  BitVec.eq_of_getLsbD_eq fun k hk => by
    rw [getLsbD_encodePublic x _ hk]
    simp only [Statement.encode, List.append_assoc]
    rw [bitOf_append_right (i := 320 + k) (by simp; omega),
      bitOf_append_right (i := 64 + k) (by simp; omega), bitOf_append_right (i := k) (by simp),
      bitOf_append_left (by simp; omega), bitOf_littleEndian _ _ (by omega), flagsOf,
      BitVec.getLsbD_ofNat]
    simp [hk]

/-- Bit `i` of Action `a`'s nullifier and new commitment, 64 bytes. -/
theorem bitOf_encode_action (x : Statement N) (a : Fin N) {i : Nat} (hi : i < 512) :
    bitOf x.encode (640 + 512 * a.val + i) =
      bitOf (x.nullifiers[a].toList ++ x.newCommitments[a].toList) i := by
  simp only [Statement.encode, List.append_assoc]
  rw [bitOf_append_right (i := 384 + 512 * a.val + i) (by simp; omega),
    bitOf_append_right (i := 128 + 512 * a.val + i) (by simp; omega),
    bitOf_append_right (i := 64 + 512 * a.val + i) (by simp; omega),
    bitOf_append_right (i := 512 * a.val + i) (by simp; omega),
    bitOf_flatMap (length := 64) _ (fun _ => by simp) (List.finRange N) a.val (by simp)
      (by omega) (i := i) (by omega)]
  simp

theorem encodePublic_nullifier (x : Statement N) (a : Fin N) (j : Fin 4) :
    encodePublic x ⟨10 + 8 * a.val + j.val, by unfold publicWordCount; omega⟩ =
      digestWord x.nullifiers[a] j :=
  encodePublic_digest x _ (10 + 8 * a.val) (fun i hi => by
    rw [show 64 * (10 + 8 * a.val) + i = 640 + 512 * a.val + i by omega,
      bitOf_encode_action x a (by omega), bitOf_append_left (by simp; omega)]) j _

theorem encodePublic_commitment (x : Statement N) (a : Fin N) (j : Fin 4) :
    encodePublic x ⟨14 + 8 * a.val + j.val, by unfold publicWordCount; omega⟩ =
      digestWord x.newCommitments[a] j :=
  encodePublic_digest x _ (14 + 8 * a.val) (fun i hi => by
    rw [show 64 * (14 + 8 * a.val) + i = 640 + 512 * a.val + (256 + i) by omega,
      bitOf_encode_action x a (by omega), bitOf_append_right (i := i) (by simp)]) j _

/-! ## No two statements have the same words, and which words are a statement's -/

theorem flagsOf_bits (spends outputs : Bool) :
    (flagsOf spends outputs).getLsbD 0 = spends ∧ (flagsOf spends outputs).getLsbD 1 = outputs ∧
      (flagsOf spends outputs).extractLsb' 2 62 = 0 := by
  cases spends <;> cases outputs <;> decide

/-- A word that is zero above its two flags is their word. -/
theorem flagsOf_eq (w : BitVec 64) (h : w.extractLsb' 2 62 = 0) :
    flagsOf (w.getLsbD 0) (w.getLsbD 1) = w := by
  obtain ⟨h₀, h₁, h₂⟩ := flagsOf_bits (w.getLsbD 0) (w.getLsbD 1)
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  match k with
  | 0 => exact h₀
  | 1 => exact h₁
  | k + 2 =>
    have e := congrArg (·.getLsbD k) (h₂.trans h.symm)
    simpa [show k < 62 by omega, Nat.add_comm] using e

/-- **No two statements have the same public words.** -/
theorem encodePublic_distinct (x y : Statement N) (h : encodePublic x = encodePublic y) :
    x = y := by
  have word := congrFun h
  have hs : x.sighash = y.sighash := digestWord_inj fun j => by
    rw [← encodePublic_sighash, ← encodePublic_sighash, word]
  have ha : x.anchor = y.anchor := digestWord_inj fun j => by
    rw [← encodePublic_anchor, ← encodePublic_anchor, word]
  have hb : x.valueBalance = y.valueBalance := by
    rw [← encodePublic_balance, ← encodePublic_balance, word]
  have hf : flagsOf x.enableSpends x.enableOutputs = flagsOf y.enableSpends y.enableOutputs := by
    rw [← encodePublic_flags, ← encodePublic_flags, word]
  have hx := flagsOf_bits x.enableSpends x.enableOutputs
  have hy := flagsOf_bits y.enableSpends y.enableOutputs
  rw [hf] at hx
  have hn : x.nullifiers = y.nullifiers := Vector.ext fun i hi => digestWord_inj fun j => by
    have := (encodePublic_nullifier x ⟨i, hi⟩ j).symm.trans
      ((word _).trans (encodePublic_nullifier y ⟨i, hi⟩ j))
    exact this
  have hc : x.newCommitments = y.newCommitments :=
    Vector.ext fun i hi => digestWord_inj fun j => by
      have := (encodePublic_commitment x ⟨i, hi⟩ j).symm.trans
        ((word _).trans (encodePublic_commitment y ⟨i, hi⟩ j))
      exact this
  cases x; cases y
  simp only [Statement.mk.injEq]
  exact ⟨hs, ha, hb, hx.1.symm.trans hy.1, hx.2.1.symm.trans hy.2.1, hn, hc⟩

/-- The 32 bytes at public word `first`. -/
def digestAt (pub : R1CS.PublicInput (publicWordCount N)) (first : Nat)
    (h : first + 4 ≤ publicWordCount N) : Digest :=
  digestOf fun j => pub ⟨first + j.val, by omega⟩

theorem digestWord_digestAt (pub : R1CS.PublicInput (publicWordCount N)) (first : Nat)
    (h : first + 4 ≤ publicWordCount N) (j : Fin 4) :
    digestWord (digestAt pub first h) j = pub ⟨first + j.val, by omega⟩ :=
  digestWord_digestOf _ j

/-- The statement whose public words are `pub`, if there is one. -/
def statementOf (pub : R1CS.PublicInput (publicWordCount N)) : Statement N where
  sighash := digestAt pub 0 (by unfold publicWordCount; omega)
  anchor := digestAt pub 4 (by unfold publicWordCount; omega)
  valueBalance := pub ⟨8, by unfold publicWordCount; omega⟩
  enableSpends := (pub ⟨9, by unfold publicWordCount; omega⟩).getLsbD 0
  enableOutputs := (pub ⟨9, by unfold publicWordCount; omega⟩).getLsbD 1
  nullifiers := Vector.ofFn fun a =>
    digestAt pub (10 + 8 * a.val) (by unfold publicWordCount; omega)
  newCommitments := Vector.ofFn fun a =>
    digestAt pub (14 + 8 * a.val) (by unfold publicWordCount; omega)

theorem nullifiers_statementOf (pub : R1CS.PublicInput (publicWordCount N)) (a : Fin N) :
    (statementOf pub).nullifiers[a] =
      digestAt pub (10 + 8 * a.val) (by unfold publicWordCount; omega) := by
  simp only [statementOf, Fin.getElem_fin, Vector.getElem_ofFn]

theorem newCommitments_statementOf (pub : R1CS.PublicInput (publicWordCount N)) (a : Fin N) :
    (statementOf pub).newCommitments[a] =
      digestAt pub (14 + 8 * a.val) (by unfold publicWordCount; omega) := by
  simp only [statementOf, Fin.getElem_fin, Vector.getElem_ofFn]

/-- Where each public word is: in the sighash, the anchor, the value balance, the flags, or an
Action's nullifier or new commitment. -/
theorem word_cases {j : Nat} (hj : j < publicWordCount N) :
    (∃ i : Fin 4, j = 0 + i.val) ∨ (∃ i : Fin 4, j = 4 + i.val) ∨ j = 8 ∨ j = 9 ∨
      (∃ (a : Fin N) (i : Fin 4), j = 10 + 8 * a.val + i.val) ∨
      ∃ (a : Fin N) (i : Fin 4), j = 14 + 8 * a.val + i.val := by
  unfold publicWordCount at hj
  by_cases h₀ : j < 4
  · exact .inl ⟨⟨j, h₀⟩, by simp only; omega⟩
  by_cases h₁ : j < 8
  · exact .inr (.inl ⟨⟨j - 4, by omega⟩, by simp only; omega⟩)
  by_cases h₂ : j = 8
  · exact .inr (.inr (.inl h₂))
  by_cases h₃ : j = 9
  · exact .inr (.inr (.inr (.inl h₃)))
  by_cases h₄ : (j - 10) % 8 < 4
  · exact .inr (.inr (.inr (.inr (.inl
      ⟨⟨(j - 10) / 8, by omega⟩, ⟨(j - 10) % 8, h₄⟩, by simp only; omega⟩))))
  · exact .inr (.inr (.inr (.inr (.inr
      ⟨⟨(j - 10) / 8, by omega⟩, ⟨(j - 10) % 8 - 4, by omega⟩, by simp only; omega⟩))))

/-- **Words whose flags are zero above the two are some statement's.** -/
theorem public_encodes (pub : R1CS.PublicInput (publicWordCount N))
    (h : (pub ⟨9, by unfold publicWordCount; omega⟩).extractLsb' 2 62 = 0) :
    ∃ x : Statement N, pub = encodePublic x := by
  refine ⟨statementOf pub, funext fun ⟨j, hj⟩ => ?_⟩
  rcases word_cases hj with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | ⟨a, i, rfl⟩ | ⟨a, i, rfl⟩
  · rw [encodePublic_sighash, statementOf, digestWord_digestAt]
  · rw [encodePublic_anchor, statementOf, digestWord_digestAt]
  · rw [encodePublic_balance, statementOf]
  · rw [encodePublic_flags, statementOf, flagsOf_eq _ h]
  · rw [encodePublic_nullifier, nullifiers_statementOf, digestWord_digestAt]
  · rw [encodePublic_commitment, newCommitments_statementOf, digestWord_digestAt]

/-! ## Witnesses -/

theorem length_encode_action (a : ActionWitness) : a.encode.length = 1183 := by
  simp only [ActionWitness.encode, List.length_append, Vector.length_toList, length_littleEndian,
    length_flatMap (length := 32) (fun d : Digest => d.toList) (fun d => by simp)]

theorem length_encode (w : Witness N) : w.encode.length = 64 + 1183 * N := by
  simp only [Witness.encode, List.length_append, Vector.length_toList,
    length_flatMap _ length_encode_action]

/-- Runs of strings of one length are the same only if their strings are. -/
theorem flatMap_inj {α : Type} {length : Nat} (f : α → List Byte)
    (hf : ∀ x, (f x).length = length) (inj : ∀ x y, f x = f y → x = y) :
    ∀ {xs ys : List α}, xs.length = ys.length → xs.flatMap f = ys.flatMap f → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [hf, hf])
    rw [inj x y h₁, flatMap_inj f hf inj (by simpa using hl) h₂]

theorem littleEndian_inj {b x y : Nat} (hx : x < 2 ^ (8 * b)) (hy : y < 2 ^ (8 * b))
    (h : littleEndian b x = littleEndian b y) : x = y :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 8 * b
    · rw [← bitOf_littleEndian b x hi, h, bitOf_littleEndian b y hi]
    · have hp : 2 ^ (8 * b) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hp)]

theorem word_inj {b : Nat} {x y : BitVec (8 * b)}
    (h : littleEndian b x.toNat = littleEndian b y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq (littleEndian_inj x.isLt y.isLt h)

theorem encode_action_inj (a b : ActionWitness) (h : a.encode = b.encode) : a = b := by
  have hsib : ∀ v : Vector Digest 32, (v.toList.flatMap (·.toList)).length = 32 * 32 := fun v => by
    rw [length_flatMap (length := 32) (fun d : Digest => d.toList) (fun d => by simp)]
    simp
  simp only [ActionWitness.encode] at h
  obtain ⟨h, h₉⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h₈⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h₇⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h₆⟩ := List.append_inj' h (by rw [hsib, hsib])
  obtain ⟨h, h₅⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h₄⟩ := List.append_inj' h (by simp)
  obtain ⟨h, h₃⟩ := List.append_inj' h (by simp)
  obtain ⟨h₁, h₂⟩ := List.append_inj' h (by simp)
  have h₆ := flatMap_inj (length := 32) (fun d : Digest => d.toList) (fun d => by simp)
    (fun x y h => Vector.toList_inj.mp h) (by simp) h₆
  cases a; cases b
  simp only [ActionWitness.mk.injEq]
  exact ⟨Vector.toList_inj.mp h₁, word_inj (b := 8) h₂, Vector.toList_inj.mp h₃,
    Vector.toList_inj.mp h₄, word_inj (b := 4) h₅, Vector.toList_inj.mp h₆,
    Vector.toList_inj.mp h₇, word_inj (b := 8) h₈, Vector.toList_inj.mp h₉⟩

/-- **No two witnesses are written as the same bits.** -/
theorem witnessBits_distinct (w w' : Witness N)
    (h : ∀ i < witnessBitCount N, witnessBits w i = witnessBits w' i) : w = w' := by
  have h := eq_of_bitOf ((length_encode w).trans (length_encode w').symm) fun i hi =>
    h i (by rw [length_encode] at hi; exact hi)
  simp only [Witness.encode] at h
  have hl : ∀ v : Vector ActionWitness N, (v.toList.flatMap (·.encode)).length = 1183 * N :=
    fun v => by rw [length_flatMap _ length_encode_action]; simp
  obtain ⟨h, h₃⟩ := List.append_inj' h (by rw [hl, hl])
  obtain ⟨h₁, h₂⟩ := List.append_inj' h (by simp)
  cases w; cases w'
  simp only [Witness.mk.injEq]
  exact ⟨Vector.toList_inj.mp h₁, Vector.toList_inj.mp h₂,
    Vector.toList_inj.mp (flatMap_inj _ length_encode_action encode_action_inj (by simp) h₃)⟩

end TransactionWithoutSpendAuthority
