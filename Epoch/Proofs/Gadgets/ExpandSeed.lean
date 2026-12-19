import Epoch.Gadgets.ExpandSeed
import Epoch.Proofs.Gadgets.Blake2b
import Epoch.Proofs.Gadgets.WideReduce
import Epoch.Proofs.Gadgets.ScalarSplit
import Epoch.Proofs.Gadgets.FieldValue

/-!
# `PRF^expand`, `ToScalar` and `ToBase` in circuits, proved

Where a program's constraints hold:

* `expandSeed seed tag data` outputs 8 words whose 512-bit number is the specification's
  `RecoveryJoinSplit.expandSeed` of the bytes the seed and the data hold (`expandSeed_spec`);
* `toScalar` and `toBase` return a field value that is the 512-bit number of their words
  modulo the order of the curve's group, or the base field's prime, and below it
  (`toScalar_spec`, `toBase_spec`);
* each derivation of the Recovery JoinSplit returns the value the specification derives, from
  what its inputs hold (`spendAuthorizingKey_spec` to `noteCommitmentRandomness_spec`).

A seed of 4 words holds their 32 little-endian bytes, `wordBytes`. A field value `x` holds the
32 bytes `littleEndian 32 (x.value env)` whatever its limbs are, since its number is below
`2^255`: no theorem here assumes that an input is below a modulus. A caller relates
`x.value env` to the specification's field element.
-/

namespace Gadgets.ExpandSeed

open Arithmetization Gadgets.Blake2b Gadgets.FieldProduct Gadgets.WideReduce

/-! ## Reducing a digest -/

/-- The 512-bit number of 8 words, least significant first. -/
def wideNumber (words : Vector (BitVec 64) 8) : Nat :=
  wide words[0].toNat words[1].toNat words[2].toNat words[3].toNat words[4].toNat
    words[5].toNat words[6].toNat words[7].toNat

/-- The number a call's input vector holds is the number of the word passed for it. -/
theorem number_of_input {env : Env} {k id : Nat} {x : Value 64}
    (h : ∀ i : Fin 1, ∀ row < 64, env (.call k #v[id][i]) row = #v[x][i].term.eval env row) :
    number (env (.call k id)) 64 = (wordOf env x).toNat := by
  rw [toNat_toWord]
  exact number_congr 64 fun row hrow => h 0 row hrow

/-- **A wide reduction, in a circuit program.** `reduceWide name m words` returns the 512-bit
number of `words` modulo `m`, below `m`. -/
theorem reduceWide_spec (name : String) (m : Nat) [Modulus m] (words : Vector (Value 64) 8) :
    Spec (reduceWide name m words) (fun r env =>
      r.value env < m ∧ r.value env = wideNumber (wordsOf env words) % m) := by
  unfold reduceWide
  refine Spec.seq (Spec.true _) fun q => ?_
  refine Spec.seq (Spec.true _) fun r => ?_
  refine Spec.seq (Spec.true _) fun residues => ?_
  refine Spec.seq (callTyped_spec (reduce name m) _) fun _ => Spec.pure
    fun env ⟨k, _, hholds, hinputs⟩ _ _ _ => ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -, -, hr, hrt, -⟩ := hinputs
  obtain ⟨hbelow, hvalue⟩ := reduce_sound m (fun id => env (.call k id)) hholds
  rw [chipValue_of_values r hr hrt] at hbelow hvalue
  rw [number_of_input h0, number_of_input h1, number_of_input h2, number_of_input h3,
    number_of_input h4, number_of_input h5, number_of_input h6, number_of_input h7] at hvalue
  refine ⟨hbelow, hvalue.trans ?_⟩
  simp only [wideNumber, wordsOf, Fin.getElem_fin, Vector.getElem_ofFn]

/-- **`ToScalar`, in a circuit program.** `toScalar words` returns the 512-bit number of
`words` as a scalar, below the order of the curve's group. -/
theorem toScalar_spec (words : Vector (Value 64) 8) :
    Spec (toScalar words) (fun r env => r.value env < Pallas.scalarModulus ∧
      r.value env = RecoveryJoinSplit.scalar (wideNumber (wordsOf env words))) :=
  reduceWide_spec _ Pallas.scalarModulus words

/-- **`ToBase`, in a circuit program.** `toBase words` returns the 512-bit number of `words` as
an element of the base field, below the prime. -/
theorem toBase_spec (words : Vector (Value 64) 8) :
    Spec (toBase words) (fun r env => r.value env < Pallas.baseModulus ∧
      r.value env = (Pallas.field (wideNumber (wordsOf env words))).val) :=
  reduceWide_spec _ prime words

/-! ## A digest's number -/

/-- A number's little-endian bytes hold its bits. -/
theorem littleEndian_eq_number (bytes : List Byte) :
    RecoveryJoinSplit.ofLittleEndian bytes = number (byteBits bytes) (8 * bytes.length) := by
  have hbits : ∀ k, (RecoveryJoinSplit.ofLittleEndian bytes).testBit k = byteBits bytes k :=
    testBit_littleEndian bytes
  have hlt : RecoveryJoinSplit.ofLittleEndian bytes < 2 ^ (8 * bytes.length) :=
    Nat.lt_pow_two_of_testBit _ fun k hk => by
      rw [hbits, byteBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  rw [← Nat.mod_eq_of_lt hlt, ← number_testBit]
  exact number_congr _ fun k _ => hbits k

/-- 512 bits as 8 words. -/
theorem number_words (f : Bits) :
    number f 512 = wide (number f 64) (number (fun i => f (i + 64)) 64)
      (number (fun i => f (i + 128)) 64) (number (fun i => f (i + 192)) 64)
      (number (fun i => f (i + 256)) 64) (number (fun i => f (i + 320)) 64)
      (number (fun i => f (i + 384)) 64) (number (fun i => f (i + 448)) 64) := by
  have e1 : number f 128 = _ := number_add f 64 64
  have e2 : number f 192 = _ := number_add f 128 64
  have e3 : number f 256 = _ := number_add f 192 64
  have e4 : number f 320 = _ := number_add f 256 64
  have e5 : number f 384 = _ := number_add f 320 64
  have e6 : number f 448 = _ := number_add f 384 64
  have e7 : number f 512 = _ := number_add f 448 64
  simp only [wide]
  omega

/-- A word's bits, among the bits of the little-endian bytes of 8 words. -/
theorem number_wordBits (words : Vector (BitVec 64) 8) (j : Nat) (hj : j < 8) :
    number (fun i => byteBits (wordBytes words).toList (i + 64 * j)) 64 = words[j].toNat := by
  rw [← Nat.mod_eq_of_lt words[j].isLt, ← number_testBit]
  refine number_congr 64 fun i hi => ?_
  rw [byteBits_wordBytes, show (i + 64 * j) / 64 = j by omega,
    show (i + 64 * j) % 64 = i by omega, Vector.getElem?_eq_getElem hj]
  rfl

/-- **A digest's number**: the number whose little-endian bytes are the digest of 8 words is
the words' 512-bit number. -/
theorem ofLittleEndian_digest (words : Vector (BitVec 64) 8) :
    RecoveryJoinSplit.ofLittleEndian (_root_.Blake2b.digest words).toList =
      wideNumber words := by
  have hdigest : _root_.Blake2b.digest words = wordBytes words := rfl
  rw [littleEndian_eq_number, Vector.length_toList, hdigest, number_words]
  have h0 := number_wordBits words 0 (by decide)
  rw [number_wordBits words 1 (by decide), number_wordBits words 2 (by decide),
    number_wordBits words 3 (by decide), number_wordBits words 4 (by decide),
    number_wordBits words 5 (by decide), number_wordBits words 6 (by decide),
    number_wordBits words 7 (by decide)]
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [h0]
  rfl

/-! ## `PRF^expand` -/

/-- **`PRF^expand`, in a circuit program.** The 512-bit number of the words `expandSeed`
outputs is the specification's `expandSeed` of the bytes its seed and its data hold. -/
theorem expandSeed_spec (seed : List Part) (tag : Nat) (data : List Part) :
    Spec (expandSeed seed tag data) (fun r env =>
      ∀ (seedBytes : Vector Byte 32) (dataBytes : List Byte),
        HoldsBytes env seed seedBytes.toList → HoldsBytes env data dataBytes →
        wideNumber (wordsOf env r) =
          RecoveryJoinSplit.expandSeed seedBytes (BitVec.ofNat 8 tag) dataBytes) := by
  unfold expandSeed
  refine (hash512_spec personal _).mono fun r env hr seedBytes dataBytes hseed hdata => ?_
  have hmessage := hseed.append ((holdsBytes_bytePart env tag).append hdata)
  rw [← ofLittleEndian_digest, hr _ hmessage]
  rfl

/-! ## What field values hold -/

/-- The bits of the bytes of a number. -/
theorem byteBits_littleEndian (b n k : Nat) :
    byteBits (RecoveryJoinSplit.littleEndian b n).toList k =
      (decide (k < 8 * b) && n.testBit k) := by
  simp only [byteBits, RecoveryJoinSplit.littleEndian, List.getD_eq_getElem?_getD,
    Vector.toList_ofFn, List.getElem?_ofFn]
  by_cases h : k / 8 < b
  · simp only [h, ↓reduceDIte, Option.getD_some, BitVec.getLsbD_ofNat, show k % 8 < 8 by omega,
      show k < 8 * b by omega, decide_true, Bool.true_and]
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_div_two_pow,
      Nat.add_comm, Nat.div_add_mod]
  · simp [h, show ¬ k < 8 * b by omega]

/-- A bit of the number bits hold, below their count. -/
theorem testBit_number_of_lt (f : Bits) {n k : Nat} (hk : k < n) :
    (number f n).testBit k = f k :=
  (number_eq_iff (fun i => (number f n).testBit i) f n).mp
    ((number_testBit _ n).trans (Nat.mod_eq_of_lt (number_lt f n))) k hk

/-- The bits of a field value's number are its limbs' bits. -/
theorem testBit_value (env : Env) (x : FieldValue) (k : Nat) :
    (x.value env).testBit k =
      if k < 64 then x.low[0].term.eval env k
      else if k < 128 then x.low[1].term.eval env (k - 64)
      else if k < 192 then x.low[2].term.eval env (k - 128)
      else if k < 255 then x.top[0].term.eval env (k - 192)
      else false := by
  unfold FieldValue.value FieldProduct.limbsValue
  by_cases hk : k < 255
  · rw [testBit_number_of_lt _ hk]
    have hcases : k / 64 = 0 ∨ k / 64 = 1 ∨ k / 64 = 2 ∨ k / 64 = 3 := by omega
    simp only [limbsBits, hk, decide_true, Bool.true_and]
    rcases hcases with hd | hd | hd | hd <;> rw [hd]
    · simp only [show k < 64 by omega, ↓reduceIte, show k % 64 = k by omega]
    · simp only [show ¬ k < 64 by omega, show k < 128 by omega, ↓reduceIte,
        show k % 64 = k - 64 by omega]
    · simp only [show ¬ k < 64 by omega, show ¬ k < 128 by omega, show k < 192 by omega,
        ↓reduceIte, show k % 64 = k - 128 by omega]
    · simp only [show ¬ k < 64 by omega, show ¬ k < 128 by omega, show ¬ k < 192 by omega,
        ↓reduceIte, show k % 64 = k - 192 by omega]
  · simp only [show ¬ k < 64 by omega, show ¬ k < 128 by omega, show ¬ k < 192 by omega, hk,
      ↓reduceIte]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (number_lt _ 255)
      (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **A field value holds the 32 little-endian bytes of its number.** -/
theorem holdsBytes_fieldParts (env : Env) (x : FieldValue) :
    HoldsBytes env (fieldParts x) (RecoveryJoinSplit.littleEndian 32 (x.value env)).toList := by
  refine ⟨by simp [fieldParts, messageWidth, Part.of], fun k => ?_⟩
  rw [byteBits_littleEndian, testBit_value]
  simp only [fieldParts, messageBits, Part.of, eval_constant, Nat.sub_sub, Nat.reduceAdd]
  by_cases h0 : k < 64
  · simp [h0, show k < 256 by omega]
  · by_cases h1 : k < 128
    · simp [h0, h1, show k - 64 < 64 by omega, show k < 256 by omega]
    · by_cases h2 : k < 192
      · simp [h0, h1, h2, show ¬ k - 64 < 64 by omega, show k - 128 < 64 by omega,
          show k < 256 by omega]
      · by_cases h3 : k < 255
        · simp [h0, h1, h2, h3, show ¬ k - 64 < 64 by omega, show ¬ k - 128 < 64 by omega,
            show k - 192 < 63 by omega, show k < 256 by omega]
        · simp [h0, h1, h2, h3, show ¬ k - 64 < 64 by omega, show ¬ k - 128 < 64 by omega,
            show ¬ k - 192 < 63 by omega]

/-! ## The derivations of the Recovery JoinSplit -/

/-- `PRF^expand` of a seed of 4 words, then `ToScalar`. -/
theorem seedScalar_spec (seed : Vector (Value 64) 4) (tag : Nat) :
    Spec (expandSeed (wordParts seed) tag >>= toScalar) (fun r env =>
      r.value env < Pallas.scalarModulus ∧ r.value env = RecoveryJoinSplit.scalar
        (RecoveryJoinSplit.expandSeed (wordBytes (wordsOf env seed)) (BitVec.ofNat 8 tag))) :=
  Spec.seq (expandSeed_spec _ tag []) fun digest =>
    (toScalar_spec digest).mono fun r env ⟨hbelow, hvalue⟩ hdigest =>
      ⟨hbelow, by rw [hvalue, hdigest _ [] (holdsBytes_wordParts env seed) (.nil env)]⟩

/-- **The spend authorizing key.** `spendAuthorizingKey sk` returns
`ToScalar(PRF^expand(sk, 0x06))`, the scalar of `ak` in the specification's `keys`, for the 32
bytes the words of `sk` hold. -/
theorem spendAuthorizingKey_spec (sk : Vector (Value 64) 4) :
    Spec (spendAuthorizingKey sk) (fun r env => r.value env < Pallas.scalarModulus ∧
      r.value env = RecoveryJoinSplit.scalar
        (RecoveryJoinSplit.expandSeed (wordBytes (wordsOf env sk)) 0x06)) :=
  seedScalar_spec sk 0x06

/-- **The nullifier key.** `nullifierKey sk` returns `ToBase(PRF^expand(sk, 0x07))`, the `nk`
of the specification's `keys`, for the 32 bytes the words of `sk` hold. -/
theorem nullifierKey_spec (sk : Vector (Value 64) 4) :
    Spec (nullifierKey sk) (fun r env => r.value env < Pallas.baseModulus ∧
      r.value env = (Pallas.field
        (RecoveryJoinSplit.expandSeed (wordBytes (wordsOf env sk)) 0x07)).val) :=
  Spec.seq (expandSeed_spec _ 0x07 []) fun digest =>
    (toBase_spec digest).mono fun r env ⟨hbelow, hvalue⟩ hdigest =>
      ⟨hbelow, by rw [hvalue, hdigest _ [] (holdsBytes_wordParts env sk) (.nil env)]; rfl⟩

/-- **The external `rivk`.** `externalRivk sk` returns `ToScalar(PRF^expand(sk, 0x08))`, the
`external` of the specification's `keys`, for the 32 bytes the words of `sk` hold. -/
theorem externalRivk_spec (sk : Vector (Value 64) 4) :
    Spec (externalRivk sk) (fun r env => r.value env < Pallas.scalarModulus ∧
      r.value env = RecoveryJoinSplit.scalar
        (RecoveryJoinSplit.expandSeed (wordBytes (wordsOf env sk)) 0x08)) :=
  seedScalar_spec sk 0x08

/-- **The internal `rivk`.** `internalRivk rivk ak nk` returns
`ToScalar(PRF^expand(le32 rivk, 0x83, le32 ak ‖ le32 nk))`, the `internal` of the
specification's `keys`, for the numbers its three field values hold. -/
theorem internalRivk_spec (rivk ak nk : FieldValue) :
    Spec (internalRivk rivk ak nk) (fun r env => r.value env < Pallas.scalarModulus ∧
      r.value env = RecoveryJoinSplit.scalar (RecoveryJoinSplit.expandSeed
        (RecoveryJoinSplit.littleEndian 32 (rivk.value env)) 0x83
        ((RecoveryJoinSplit.littleEndian 32 (ak.value env)).toList ++
          (RecoveryJoinSplit.littleEndian 32 (nk.value env)).toList))) :=
  Spec.seq (expandSeed_spec _ 0x83 _) fun digest =>
    (toScalar_spec digest).mono fun r env ⟨hbelow, hvalue⟩ hdigest =>
      ⟨hbelow, by
        rw [hvalue, hdigest _ _ (holdsBytes_fieldParts env rivk)
          ((holdsBytes_fieldParts env ak).append (holdsBytes_fieldParts env nk))]
        rfl⟩

/-- `notePsi`, for the bytes and the number its inputs hold. -/
theorem notePsi_value (seed : Vector (Value 64) 4) (rho : FieldValue) :
    Spec (notePsi seed rho) (fun r env => r.value env < Pallas.baseModulus ∧
      r.value env = (Pallas.field (RecoveryJoinSplit.expandSeed (wordBytes (wordsOf env seed))
        0x09 (RecoveryJoinSplit.littleEndian 32 (rho.value env)).toList)).val) :=
  Spec.seq (expandSeed_spec _ 0x09 _) fun digest =>
    (toBase_spec digest).mono fun r env ⟨hbelow, hvalue⟩ hdigest =>
      ⟨hbelow, by
        rw [hvalue, hdigest _ _ (holdsBytes_wordParts env seed) (holdsBytes_fieldParts env rho)]
        rfl⟩

/-- **A note's `psi`.** `notePsi seed rho` returns the specification's `notePsi` of a note
with the seed that `seed` holds and the `rho` that `rho` holds. -/
theorem notePsi_spec (seed : Vector (Value 64) 4) (rho : FieldValue) :
    Spec (notePsi seed rho) (fun r env =>
      ∀ (o : RecoveryJoinSplit.Opening) (noteRho : Pallas.Base),
        wordBytes (wordsOf env seed) = o.seed → rho.value env = noteRho.val →
        r.value env = (RecoveryJoinSplit.notePsi o noteRho).val) :=
  (notePsi_value seed rho).mono fun r env ⟨_, hvalue⟩ o noteRho hseed hrho => by
    rw [hvalue, hrho, RecoveryJoinSplit.notePsi, ← hseed]

/-- **A note's commitment randomness.** `noteCommitmentRandomness seed fields rho psi` returns
the `rcm` of the specification's `openNote`, for a note with the seed that `seed` holds, the
fields that `fields` holds, the `rho` that `rho` holds and its own `psi` in `psi`. -/
theorem noteCommitmentRandomness_spec (seed : Vector (Value 64) 4)
    (fields : Vector (Value 64) 9) (rho psi : FieldValue) :
    Spec (noteCommitmentRandomness seed fields rho psi) (fun r env =>
      ∀ (o : RecoveryJoinSplit.Opening) (pk : Pallas.Point) (noteRho : Pallas.Base),
        wordBytes (wordsOf env seed) = o.seed →
        (wordBytes (wordsOf env fields)).toList = RecoveryJoinSplit.noteFields o pk →
        rho.value env = noteRho.val →
        psi.value env = (RecoveryJoinSplit.notePsi o noteRho).val →
        r.value env < Pallas.scalarModulus ∧
        r.value env = RecoveryJoinSplit.scalar (RecoveryJoinSplit.expandSeed o.seed 0x0b
          (RecoveryJoinSplit.noteFields o pk ++
            (RecoveryJoinSplit.littleEndian 32 noteRho.val).toList ++
            (RecoveryJoinSplit.littleEndian 32
              (RecoveryJoinSplit.notePsi o noteRho).val).toList))) :=
  Spec.seq (expandSeed_spec _ 0x0b _) fun digest =>
    (toScalar_spec digest).mono
      fun r env ⟨hbelow, hvalue⟩ hdigest o pk noteRho hseed hfields hrho hpsi =>
        ⟨hbelow, by
          rw [hvalue, hdigest _ _ (holdsBytes_wordParts env seed)
            (((holdsBytes_wordParts env fields).append (holdsBytes_fieldParts env rho)).append
              (holdsBytes_fieldParts env psi)), hseed, hfields, hrho, hpsi]
          rfl⟩

end Gadgets.ExpandSeed
