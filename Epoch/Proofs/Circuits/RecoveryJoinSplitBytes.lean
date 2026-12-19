import Epoch.Proofs.Circuits.RecoveryJoinSplitPublic
import Epoch.Proofs.Gadgets.ExpandSeed

/-!
# The Recovery JoinSplit's public input is its statement's 200 bytes

The public input the soundness theorem uses, `encodePublic C s`, is the statement's byte
encoding read as little-endian words: `encodePublic C s = publicOfBytes C s.encode`
(`encodePublic_eq_publicOfBytes`). And 200 bytes are determined by those words
(`publicOfBytes_injective`), so a verifier that reads a statement's bytes into words with
`publicOfBytes` checks that statement and no other.
-/

namespace Circuits.RecoveryJoinSplit

open R1CS (ChipSystem)
open Arithmetization Gadgets.Blake2b Gadgets.ExpandSeed
open _root_.RecoveryJoinSplit (Statement littleEndian ofLittleEndian)

/-! ## Bits of slices of bytes -/

/-- The bits of the first `count` bytes. -/
theorem byteBits_take (bytes : List (BitVec 8)) (count k : Nat) :
    byteBits (bytes.take count) k = (decide (k < 8 * count) && byteBits bytes k) := by
  simp only [byteBits, List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases h : k / 8 < count
  · simp [h, show k < 8 * count by omega]
  · simp [h, show ¬ k < 8 * count by omega]

/-- The bits of the little-endian number of `count` bytes from byte `start`. -/
theorem testBit_slice (bytes : List (BitVec 8)) (start count k : Nat) :
    (ofLittleEndian ((bytes.drop start).take count)).testBit k =
      (decide (k < 8 * count) && byteBits bytes (8 * start + k)) := by
  rw [show ofLittleEndian ((bytes.drop start).take count) =
      ((bytes.drop start).take count).foldr
        (fun (byte : BitVec 8) rest => byte.toNat + 256 * rest) 0
    from rfl, testBit_littleEndian, byteBits_take, byteBits_drop]

/-- Bytes with the same bits, and as many, are the same. -/
theorem eq_of_byteBits {a b : List (BitVec 8)} (hlen : a.length = b.length)
    (h : ∀ k < 8 * a.length, byteBits a k = byteBits b k) : a = b := by
  apply List.ext_getElem hlen
  intro n h₁ h₂
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  have := h (8 * n + r) (by omega)
  simpa [byteBits, List.getD_eq_getElem?_getD, show (8 * n + r) / 8 = n by omega,
    show (8 * n + r) % 8 = r by omega, h₁, h₂] using this

/-! ## The bits of a statement's bytes -/

theorem length_encode (s : Statement) : s.encode.length = 200 := by
  simp [Statement.encode]

/-- The bits of a 32-byte value are its words'. -/
theorem byteBits_keyWords (key : Vector (BitVec 8) 32) {j k : Nat} (hj : j < 8) (hk : k < 32) :
    byteBits key.toList (32 * j + k) = (Blake3.keyWords key)[j].getLsbD k := by
  have hd : ∀ d : Vector Blake3.Word 8,
      byteBits (Blake3.digest d).toList (32 * j + k) = d[j].getLsbD k := by
    intro d
    have hi : (32 * j + k) / 8 < 32 := by omega
    simp only [byteBits, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hi, Option.getD_some, Blake3.digest, Vector.getElem_ofFn,
      show (32 * j + k) / 8 / 4 = j by omega, show (32 * j + k) % 8 = k % 8 by omega,
      show (32 * j + k) / 8 % 4 = k / 8 by omega]
    have : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 := by omega
    rcases this with h | h | h | h <;>
      simp [h, show k % 8 < 8 by omega] <;>
      congr 1 <;> omega
  rw [← hd (Blake3.keyWords key), Blake3.digest_keyWords]

/-- The statement's bytes: the anchor, the four field elements' 32 bytes each, the net value's
8 bytes and the signature hash, with the bits of each. -/
theorem byteBits_encode (s : Statement) (i : Nat) :
    byteBits s.encode i =
      if i < 256 then byteBits s.anchor.toList i
      else if i < 512 then (s.nullifier 0).val.testBit (i - 256)
      else if i < 768 then (s.nullifier 1).val.testBit (i - 512)
      else if i < 1024 then (s.commitmentX 0).val.testBit (i - 768)
      else if i < 1280 then (s.commitmentX 1).val.testBit (i - 1024)
      else if i < 1344 then s.net.toNat.testBit (i - 1280)
      else byteBits s.sigHash.toList (i - 1344) := by
  simp only [Statement.encode, byteBits_append, List.length_append, Vector.length_toList,
    byteBits_littleEndian]
  by_cases h1 : i < 256
  · simp [h1, show i < 512 by omega, show i < 768 by omega, show i < 1024 by omega,
      show i < 1280 by omega, show i < 1344 by omega]
  by_cases h2 : i < 512
  · simp [h1, h2, show i < 768 by omega, show i < 1024 by omega, show i < 1280 by omega,
      show i < 1344 by omega, show i - 256 < 256 by omega]
  by_cases h3 : i < 768
  · simp [h1, h2, h3, show i < 1024 by omega, show i < 1280 by omega, show i < 1344 by omega,
      show i - 512 < 256 by omega]
  by_cases h4 : i < 1024
  · simp [h1, h2, h3, h4, show i < 1280 by omega, show i < 1344 by omega,
      show i - 768 < 256 by omega]
  by_cases h5 : i < 1280
  · simp [h1, h2, h3, h4, h5, show i < 1344 by omega, show i - 1024 < 256 by omega]
  by_cases h6 : i < 1344
  · simp [h1, h2, h3, h4, h5, h6, show i - 1280 < 64 by omega]
  · simp [h1, h2, h3, h4, h5, h6]

/-! ## The public words are the bytes' -/

theorem byteBits_encode_anchor (s : Statement) {i : Nat} (h : i < 256) :
    byteBits s.encode i = byteBits s.anchor.toList i := by
  rw [byteBits_encode, ite_eq_left h]

theorem byteBits_encode_field (s : Statement) {i : Nat} (h : i < 256) :
    byteBits s.encode (256 + i) = (s.nullifier 0).val.testBit i ∧
    byteBits s.encode (512 + i) = (s.nullifier 1).val.testBit i ∧
    byteBits s.encode (768 + i) = (s.commitmentX 0).val.testBit i ∧
    byteBits s.encode (1024 + i) = (s.commitmentX 1).val.testBit i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [byteBits_encode]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem byteBits_encode_net (s : Statement) {i : Nat} (h : i < 64) :
    byteBits s.encode (1280 + i) = s.net.toNat.testBit i := by
  rw [byteBits_encode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem byteBits_encode_sigHash (s : Statement) (i : Nat) :
    byteBits s.encode (1344 + i) = byteBits s.sigHash.toList i := by
  rw [byteBits_encode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

/-! ### Where each public word lies -/

theorem publicBytes_anchor {j : Nat} (h : j < 8) : publicBytes j = (4 * j, 4) := by
  simp [publicBytes, h]

theorem publicBytes_field {l : Nat} (first : Nat) (hfirst : 8 ≤ first) (h : first + l < 24) :
    publicBytes (first + l) = (32 + 8 * (first + l - 8), 8) := by
  simp [publicBytes, h, show ¬ first + l < 8 by omega]

theorem publicBytes_net : publicBytes 24 = (160, 8) := by simp [publicBytes]

theorem publicBytes_sigHash (m : Nat) : publicBytes (25 + m) = (168 + 4 * m, 4) := by
  simp [publicBytes, show ¬ 25 + m < 8 by omega, show ¬ 25 + m < 24 by omega,
    show ¬ 25 + m = 24 by omega]

theorem publicBytes_snd_le (j : Nat) : (publicBytes j).2 ≤ 8 := by
  unfold publicBytes
  by_cases a : j < 8
  · simp [a]
  by_cases b : j < 24
  · simp [a, b]
  by_cases c : j = 24
  · simp [c]
  · simp [a, b, c]

/-- The bits of public word `j` of some bytes. -/
theorem testBit_publicNatOfBytes (bytes : List (BitVec 8)) (j k : Nat) :
    (publicNatOfBytes bytes j).testBit k =
      (decide (k < 8 * (publicBytes j).2) && byteBits bytes (8 * (publicBytes j).1 + k)) :=
  testBit_slice bytes _ _ k

/-- A bit of a number below `2 ^ w` at or above `w` is zero. -/
theorem testBit_of_lt {n w k : Nat} (hn : n < 2 ^ w) (hk : w ≤ k) : n.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hk))

/-- A limb's bits, at every position. -/
theorem testBit_limb' (n l k : Nat) :
    (limb n l).testBit k = (decide (k < 64) && n.testBit (64 * l + k)) := by
  by_cases hk : k < 64
  · simp [testBit_limb n l hk, hk]
  · simp only [hk, decide_false, Bool.false_and]
    exact testBit_of_lt (Nat.mod_lt _ (by decide)) (by omega)

/-- A word of a 32-byte value, as bits of the value's bytes. -/
theorem testBit_keyWords (key : Vector (BitVec 8) 32) {j : Nat} (hj : j < 8) (k : Nat) :
    (Blake3.keyWords key)[j].toNat.testBit k =
      (decide (k < 32) && byteBits key.toList (32 * j + k)) := by
  by_cases hk : k < 32
  · simp only [hk, decide_true, Bool.true_and]
    rw [byteBits_keyWords key hj hk, BitVec.testBit_toNat]
  · simp only [hk, decide_false, Bool.false_and]
    exact testBit_of_lt (Blake3.keyWords key)[j].isLt (by omega)

/-- **A statement's public numbers are its bytes'.** -/
theorem publicNat_eq_ofBytes (s : Statement) {j : Nat} (hj : j < 33) :
    publicNat s j = publicNatOfBytes s.encode j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_publicNatOfBytes]
  -- Limb `l` of a field element whose bits are the bytes' from bit `base`.
  have hfield : ∀ (first base l : Nat) (v : Nat), 8 ≤ first → l < 4 → first + 4 ≤ 24 →
      base + 256 = 64 * first →
      (∀ i < 256, byteBits s.encode (base + i) = v.testBit i) →
      (limb v l).testBit k = (decide (k < 8 * (publicBytes (first + l)).2) &&
        byteBits s.encode (8 * (publicBytes (first + l)).1 + k)) := by
    intro first base l v hfirst hl hlast hbase hbits
    rw [publicBytes_field first hfirst (by omega), testBit_limb']
    by_cases hk : k < 64
    · simp only [hk, decide_true, Bool.true_and]
      rw [show 8 * (32 + 8 * (first + l - 8)) + k = base + (64 * l + k) by omega,
        hbits _ (by omega)]
    · simp [hk]
  by_cases h8 : j < 8
  · rw [publicNat_anchor s h8, testBit_keyWords s.anchor h8, publicBytes_anchor h8]
    by_cases hk : k < 32
    · simp only [hk, decide_true, Bool.true_and]
      rw [show 8 * (4 * j) + k = 32 * j + k by omega, byteBits_encode_anchor s (by omega)]
    · simp [hk]
  by_cases h12 : j < 12
  · obtain ⟨l, rfl⟩ : ∃ l, j = 8 + l := ⟨j - 8, by omega⟩
    rw [(publicNat_field s (show l < 4 by omega)).1]
    exact hfield 8 256 l _ (by omega) (by omega) (by omega) (by omega)
      fun i hi => (byteBits_encode_field s hi).1
  by_cases h16 : j < 16
  · obtain ⟨l, rfl⟩ : ∃ l, j = 12 + l := ⟨j - 12, by omega⟩
    rw [(publicNat_field s (show l < 4 by omega)).2.1]
    exact hfield 12 512 l _ (by omega) (by omega) (by omega) (by omega)
      fun i hi => (byteBits_encode_field s hi).2.1
  by_cases h20 : j < 20
  · obtain ⟨l, rfl⟩ : ∃ l, j = 16 + l := ⟨j - 16, by omega⟩
    rw [(publicNat_field s (show l < 4 by omega)).2.2.1]
    exact hfield 16 768 l _ (by omega) (by omega) (by omega) (by omega)
      fun i hi => (byteBits_encode_field s hi).2.2.1
  by_cases h24 : j < 24
  · obtain ⟨l, rfl⟩ : ∃ l, j = 20 + l := ⟨j - 20, by omega⟩
    rw [(publicNat_field s (show l < 4 by omega)).2.2.2]
    exact hfield 20 1024 l _ (by omega) (by omega) (by omega) (by omega)
      fun i hi => (byteBits_encode_field s hi).2.2.2
  by_cases h24' : j = 24
  · subst h24'
    rw [publicNat_net, publicBytes_net]
    by_cases hk : k < 64
    · simp only [hk, decide_true, Bool.true_and]
      rw [show 8 * 160 + k = 1280 + k by omega, byteBits_encode_net s hk]
    · simp only [show ¬ k < 8 * 8 by omega, decide_false, Bool.false_and]
      exact testBit_of_lt s.net.isLt (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, j = 25 + m := ⟨j - 25, by omega⟩
    have hm : m < 8 := by omega
    rw [publicNat_sigHash s hm, testBit_keyWords s.sigHash hm, publicBytes_sigHash]
    by_cases hk : k < 32
    · simp only [hk, decide_true, Bool.true_and]
      rw [show 8 * (168 + 4 * m) + k = 1344 + (32 * m + k) by omega, byteBits_encode_sigHash]
    · simp [hk]

/-- **The public input of a statement is that of its bytes.** For a chip system with the
circuit's 33 public words. -/
theorem encodePublic_eq_publicOfBytes {C : ChipSystem} (hpw : C.publicWords = 33)
    (s : Statement) : encodePublic C s = publicOfBytes C s.encode := by
  funext j
  rw [encodePublic, publicOfBytes, publicNat_eq_ofBytes s (hpw ▸ j.isLt)]

/-! ## The bytes are determined by the public words -/

/-- **200 bytes with the same public words are the same.** -/
theorem publicOfBytes_injective {C : ChipSystem} (hpw : C.publicWords = 33)
    {a b : List (BitVec 8)} (ha : a.length = 200) (hb : b.length = 200)
    (h : publicOfBytes C a = publicOfBytes C b) : a = b := by
  -- Bit `8 * start + k` of the bytes is the same in both, for `k` inside word `j`.
  have hbit : ∀ j < 33, ∀ k < 8 * (publicBytes j).2,
      byteBits a (8 * (publicBytes j).1 + k) = byteBits b (8 * (publicBytes j).1 + k) := by
    intro j hj k hk
    have hk64 : k < 64 := by have := publicBytes_snd_le j; omega
    have hword := congrArg (·.getLsbD k) (congrFun h ⟨j, hpw ▸ hj⟩)
    simp only [publicOfBytes, BitVec.getLsbD_ofNat, hk64, decide_true, Bool.true_and,
      testBit_publicNatOfBytes, hk] at hword
    exact hword
  apply eq_of_byteBits (ha.trans hb.symm)
  intro i hi
  rw [ha] at hi
  by_cases h1 : i < 256
  · have := hbit (i / 32) (by omega) (i % 32)
      (by rw [publicBytes_anchor (by omega)]; omega)
    rw [publicBytes_anchor (by omega)] at this
    rwa [show 8 * (4 * (i / 32)) + i % 32 = i by omega] at this
  by_cases h2 : i < 1280
  · have hf := publicBytes_field (l := (i - 256) / 64) 8 (by omega) (by omega)
    have := hbit (8 + (i - 256) / 64) (by omega) ((i - 256) % 64) (by rw [hf]; omega)
    rw [hf] at this
    rwa [show 8 * (32 + 8 * (8 + (i - 256) / 64 - 8)) + (i - 256) % 64 = i by omega] at this
  by_cases h3 : i < 1344
  · have := hbit 24 (by decide) (i - 1280) (by rw [publicBytes_net]; omega)
    rw [publicBytes_net] at this
    rwa [show 8 * 160 + (i - 1280) = i by omega] at this
  · have := hbit (25 + (i - 1344) / 32) (by omega) ((i - 1344) % 32)
      (by rw [publicBytes_sigHash]; omega)
    rw [publicBytes_sigHash] at this
    rwa [show 8 * (168 + 4 * ((i - 1344) / 32)) + (i - 1344) % 32 = i by omega] at this

end Circuits.RecoveryJoinSplit
