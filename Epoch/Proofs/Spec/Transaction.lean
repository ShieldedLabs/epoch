import Epoch.Spec.Transaction.Statement
import Epoch.Proofs.Spec.Blake3

/-!
# The transaction statement's encodings as circuits compute them

A circuit holds a 64-bit value as one word, and a hash message holds it as `LE_8(v)`: the
little-endian bytes of its two 32-bit halves (`littleEndian_eight`).

A verifier is given the public input as the statement's byte string. `PublicInput.decode?` and
`PublicInput.encode` are inverse (`decode?_encode`, `encode_of_decode?`), so a verifier that
decodes the string and checks the circuit on the result checks exactly the statement the string
states. No verifier exists yet to do so (`Epoch/TRUST.md`, step 4).
-/

namespace Transaction

open Blake3

/-- Byte `i` of a 64-bit value, as `LE_8` gives it, is its bits from `8 i`. -/
theorem ofNat_div_pow (x : BitVec 64) (i : Nat) :
    BitVec.ofNat 8 (x.toNat / 256 ^ i) = x.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', show (256 : Nat) = 2 ^ 8 from rfl,
    ← Nat.pow_mul, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  simp [hk, Nat.add_comm]

/-- **`LE_8` of a 64-bit value** is the bytes of its low word, then of its high word. -/
theorem littleEndian_eight (x : BitVec 64) :
    littleEndian 8 x.toNat =
      bytesOfWord (x.extractLsb' 0 32) ++ bytesOfWord (x.extractLsb' 32 32) := by
  simp only [littleEndian, List.ofFn_succ, List.ofFn_zero, ofNat_div_pow, bytesOfWord,
    List.cons_append, List.nil_append]
  simp only [Fin.val_zero, Fin.val_succ, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;>
    simp [BitVec.getLsbD_extractLsb', hk] <;>
    first
      | omega
      | (intro _; omega)
      | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

/-! ## The public input's bytes -/

theorem littleEndian_succ (b n : Nat) :
    littleEndian (b + 1) n = BitVec.ofNat 8 n :: littleEndian b (n / 256) := by
  simp only [littleEndian, List.ofFn_succ, Fin.val_zero, Nat.pow_zero, Nat.div_one, Fin.val_succ,
    List.cons.injEq, true_and]
  congr 1; funext i; rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

theorem length_littleEndian (b n : Nat) : (littleEndian b n).length = b := by
  simp [littleEndian]

/-- Reading `LE_b(n)` gives `n`, for `n < 2 ^ (8 b)`. -/
theorem ofLittleEndian_littleEndian : ∀ (b n : Nat), n < 2 ^ (8 * b) →
    ofLittleEndian (littleEndian b n) = n
  | 0, n, h => by simp at h; subst h; rfl
  | b + 1, n, h => by
    rw [littleEndian_succ, ofLittleEndian, List.foldr_cons, ← ofLittleEndian,
      ofLittleEndian_littleEndian b (n / 256) (by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        have : 2 ^ (8 * (b + 1)) = 2 ^ (8 * b) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
        omega)]
    simp only [BitVec.toNat_ofNat]
    omega

theorem ofLittleEndian_lt : ∀ bytes : List Byte, ofLittleEndian bytes < 2 ^ (8 * bytes.length)
  | [] => by simp [ofLittleEndian]
  | x :: rest => by
    have := ofLittleEndian_lt rest
    have hx := x.isLt
    rw [ofLittleEndian, List.foldr_cons, ← ofLittleEndian, List.length_cons,
      show 8 * (rest.length + 1) = 8 * rest.length + 8 by omega, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    omega

/-- Writing the number bytes encode gives the bytes. -/
theorem littleEndian_ofLittleEndian :
    ∀ bytes : List Byte, littleEndian bytes.length (ofLittleEndian bytes) = bytes
  | [] => rfl
  | x :: rest => by
    have hx := x.isLt
    rw [List.length_cons, littleEndian_succ, ofLittleEndian, List.foldr_cons, ← ofLittleEndian]
    have e₁ : (x.toNat + 256 * ofLittleEndian rest) / 256 = ofLittleEndian rest := by omega
    rw [e₁, littleEndian_ofLittleEndian rest]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

/-- The 32 bytes from `offset`, as a list, are those of the string. -/
theorem toList_digestAt (bytes : List Byte) (offset : Nat) (h : offset + 32 ≤ bytes.length) :
    (digestAt bytes offset).toList = (bytes.drop offset).take 32 := by
  apply List.ext_getElem (by simp; omega); intro i h₁ h₂
  simp [digestAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show offset + i <
    bytes.length by simp at h₁; omega)]

/-- A string of `64 N` bytes is its `N` chunks of 64. -/
theorem eq_flatMap_chunks : ∀ (N : Nat) (bytes : List Byte), bytes.length = 64 * N →
    bytes = (List.finRange N).flatMap fun i => (bytes.drop (64 * i.val)).take 64
  | 0, bytes, h => by simp at h; simp [h]
  | N + 1, bytes, h => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine (List.take_append_drop 64 bytes).symm.trans ?_
    simp only [Fin.val_zero, Nat.mul_zero, List.drop_zero, Fin.val_succ]
    congr 1
    rw [eq_flatMap_chunks N (bytes.drop 64) (by simp; omega)]
    congr 1; funext i
    rw [List.drop_drop, Nat.mul_succ, Nat.add_comm]

/-- The chunk at `64 i` of `N` chunks of 64 bytes is chunk `i`. -/
theorem chunk_flatMap {N : Nat} (g : Fin N → List Byte) (hg : ∀ i, (g i).length = 64)
    (i : Fin N) : (((List.finRange N).flatMap g).drop (64 * i.val)).take 64 = g i := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.take_left' (hg 0)]
    · rw [Fin.val_succ, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
        List.drop_left' (hg 0)]
      exact ih (fun j => g j.succ) (fun j => hg j.succ) j

theorem length_encode {N : Nat} (x : PublicInput N) : x.encode.length = 76 + 64 * N := by
  have : ∀ l : List (Fin N), (l.flatMap fun i =>
      x.nullifiers[i].toList ++ x.newCommitments[i].toList).length = 64 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, Vector.length_toList, ih,
        List.length_cons]
      omega
  simp only [PublicInput.encode, List.length_append, Vector.length_toList, length_littleEndian,
    this, List.length_finRange]

/-- The fields of an encoding, where `decode?` reads them. -/
theorem encode_fields {N : Nat} (x : PublicInput N) :
    (x.encode.drop 0).take 32 = x.sighash.toList ∧
    (x.encode.drop 32).take 32 = x.anchor.toList ∧
    (x.encode.drop 64).take 8 = littleEndian 8 x.valueBalance.toNat ∧
    (x.encode.drop 72).take 4 = littleEndian 4 (x.enableSpends.toNat + 2 * x.enableOutputs.toNat) ∧
    x.encode.drop 76 = (List.finRange N).flatMap fun i =>
      x.nullifiers[i].toList ++ x.newCommitments[i].toList := by
  simp only [PublicInput.encode, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [List.drop_left' (by simp)]; simp
  · show (List.drop (32 + 32) _).take 8 = _
    rw [← List.drop_drop, List.drop_left' (by simp),
      List.drop_left' (by simp), List.take_left' (length_littleEndian 8 _)]
  · show (List.drop (32 + (32 + 8)) _).take 4 = _
    rw [← List.drop_drop, List.drop_left' (by simp),
      ← List.drop_drop, List.drop_left' (by simp), List.drop_left' (length_littleEndian 8 _),
      List.take_left' (length_littleEndian 4 _)]
  · show List.drop (32 + (32 + (8 + 4))) _ = _
    rw [← List.drop_drop, List.drop_left' (by simp),
      ← List.drop_drop, List.drop_left' (by simp), ← List.drop_drop,
      List.drop_left' (length_littleEndian 8 _), List.drop_left' (length_littleEndian 4 _)]

/-- The 64 bytes of Action `i` in a string: its nullifier's 32 and its new commitment's. -/
theorem nullifier_commitment_of_chunk (bytes : List Byte) (o : Nat) (h : o + 64 ≤ bytes.length) :
    (digestAt bytes o).toList ++ (digestAt bytes (o + 32)).toList = (bytes.drop o).take 64 := by
  rw [toList_digestAt _ _ (by omega), toList_digestAt _ _ (by omega), ← List.drop_drop]
  show _ = (bytes.drop o).take (32 + 32)
  rw [List.take_add]

theorem flags_testBit (f : Nat) (h : f < 4) :
    (f.testBit 0).toNat + 2 * (f.testBit 1).toNat = f := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem flags_lt (a b : Bool) : a.toNat + 2 * b.toNat < 4 := by
  cases a <;> cases b <;> decide

/-- **Decoding an encoding gives the public input.** -/
theorem decode?_encode {N : Nat} (x : PublicInput N) :
    PublicInput.decode? N x.encode = some x := by
  obtain ⟨h0, h32, h64, h72, h76⟩ := encode_fields x
  have hlen := length_encode x
  have hflags : ofLittleEndian ((x.encode.drop 72).take 4) =
      x.enableSpends.toNat + 2 * x.enableOutputs.toNat := by
    rw [h72, ofLittleEndian_littleEndian _ _ (Nat.lt_trans (flags_lt _ _) (by decide))]
  have hchunk : ∀ i : Fin N, (x.encode.drop (76 + 64 * i.val)).take 64 =
      x.nullifiers[i].toList ++ x.newCommitments[i].toList := by
    intro i
    rw [← List.drop_drop, h76]
    exact chunk_flatMap _ (fun i => by simp) i
  have hsighash : digestAt x.encode 0 = x.sighash :=
    Vector.toList_inj.mp (by rw [toList_digestAt _ _ (by omega)]; exact h0)
  have hanchor : digestAt x.encode 32 = x.anchor :=
    Vector.toList_inj.mp (by rw [toList_digestAt _ _ (by omega)]; exact h32)
  have hvbal : BitVec.ofNat 64 (ofLittleEndian ((x.encode.drop 64).take 8)) = x.valueBalance := by
    rw [h64, ofLittleEndian_littleEndian _ _ x.valueBalance.isLt]; simp
  have hnfs : (Vector.ofFn fun i : Fin N => digestAt x.encode (76 + 64 * i.val)) =
      x.nullifiers := by
    apply Vector.ext; intro i hi
    have := congrArg (List.take 32) (hchunk ⟨i, hi⟩)
    rw [List.take_take, show min 32 64 = 32 from rfl, List.take_left' (by simp)] at this
    simp only [Vector.getElem_ofFn]
    exact Vector.toList_inj.mp (by rw [toList_digestAt _ _ (by omega)]; exact this)
  have hcms : (Vector.ofFn fun i : Fin N => digestAt x.encode (108 + 64 * i.val)) =
      x.newCommitments := by
    apply Vector.ext; intro i hi
    have := congrArg (List.drop 32) (hchunk ⟨i, hi⟩)
    rw [List.drop_left' (by simp), List.drop_take, List.drop_drop] at this
    simp only [Vector.getElem_ofFn]
    refine Vector.toList_inj.mp ?_
    rw [toList_digestAt _ _ (by omega), show 108 + 64 * i = 76 + 64 * i + 32 by omega]
    simpa using this
  have hS : (x.enableSpends.toNat + 2 * x.enableOutputs.toNat).testBit 0 = x.enableSpends := by
    cases x.enableSpends <;> cases x.enableOutputs <;> rfl
  have hO : (x.enableSpends.toNat + 2 * x.enableOutputs.toNat).testBit 1 = x.enableOutputs := by
    cases x.enableSpends <;> cases x.enableOutputs <;> rfl
  unfold PublicInput.decode?
  simp only [hflags, hlen, flags_lt, and_self, ↓reduceIte, hsighash, hanchor, hvbal, hnfs, hcms,
    hS, hO]

/-- **A string that decodes is the encoding of what it decodes to.** So `decode?` and
`encode` are inverse: each public input has one byte string, and each accepted byte string one
public input. -/
theorem encode_of_decode? {N : Nat} {bytes : List Byte} {x : PublicInput N}
    (h : PublicInput.decode? N bytes = some x) : x.encode = bytes := by
  unfold PublicInput.decode? at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨hlen, hf⟩ := hc
    have hx := (Option.some.inj h).symm
    subst hx
    have hseg : ∀ (n m k : Nat) (l : List Byte), n + m = k →
        (l.drop n).take m ++ l.drop k = l.drop n := fun n m k l hk => by
      rw [← hk, ← List.drop_drop, List.take_append_drop]
    have hlength : ∀ n m, n + m ≤ bytes.length → ((bytes.drop n).take m).length = m :=
      fun n m hnm => by simp; omega
    have e0 : (digestAt bytes 0).toList = (bytes.drop 0).take 32 :=
      toList_digestAt _ _ (by omega)
    have e32 : (digestAt bytes 32).toList = (bytes.drop 32).take 32 :=
      toList_digestAt _ _ (by omega)
    have e64 : littleEndian 8 (BitVec.ofNat 64 (ofLittleEndian ((bytes.drop 64).take 8))).toNat =
        (bytes.drop 64).take 8 := by
      have hl := hlength 64 8 (by omega)
      have hlt := ofLittleEndian_lt ((bytes.drop 64).take 8)
      rw [hl] at hlt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have := littleEndian_ofLittleEndian ((bytes.drop 64).take 8)
      rwa [hl] at this
    have e72 : littleEndian 4
        (((ofLittleEndian ((bytes.drop 72).take 4)).testBit 0).toNat +
          2 * ((ofLittleEndian ((bytes.drop 72).take 4)).testBit 1).toNat) =
        (bytes.drop 72).take 4 := by
      rw [flags_testBit _ hf]
      have := littleEndian_ofLittleEndian ((bytes.drop 72).take 4)
      rwa [hlength 72 4 (by omega)] at this
    have e76 : ((List.finRange N).flatMap fun i =>
        (Vector.ofFn fun i : Fin N => digestAt bytes (76 + 64 * i.val))[i].toList ++
          (Vector.ofFn fun i : Fin N => digestAt bytes (108 + 64 * i.val))[i].toList) =
        bytes.drop 76 := by
      have hpt : ∀ i : Fin N,
          (Vector.ofFn fun i : Fin N => digestAt bytes (76 + 64 * i.val))[i].toList ++
            (Vector.ofFn fun i : Fin N => digestAt bytes (108 + 64 * i.val))[i].toList =
          ((bytes.drop 76).drop (64 * i.val)).take 64 := by
        intro i
        simp only [Fin.getElem_fin, Vector.getElem_ofFn]
        rw [List.drop_drop, show 108 + 64 * i.val = 76 + 64 * i.val + 32 by omega,
          nullifier_commitment_of_chunk _ _ (by omega)]
      rw [eq_flatMap_chunks N (bytes.drop 76) (by simp; omega)]
      simp only [hpt]
    simp only [PublicInput.encode, List.append_assoc]
    rw [e0, e32, e64, e72, e76]
    rw [hseg 72 4 76 bytes rfl, hseg 64 8 72 bytes rfl, hseg 32 32 64 bytes rfl]
    rw [List.drop_zero, List.take_append_drop]
  · cases h

end Transaction
