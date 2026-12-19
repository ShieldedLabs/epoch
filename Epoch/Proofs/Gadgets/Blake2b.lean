import Epoch.Gadgets.Blake2b
import Epoch.Proofs.Gadgets.Blake2bCompression
import Epoch.Proofs.Arithmetization.Log
import Epoch.Proofs.Arithmetization.ChipTemplate

/-!
# BLAKE2b in circuits, proved

Where the constraints of `hash512 personal message` hold, its 8 words are the digest that the
specification's `Blake2b.hash512` gives for the bytes the message holds (`hash512_spec`).

What a message holds is read bit by bit: `messageBits` is the parts' bits in order, `byteBits`
the bits of a list of bytes, and `HoldsBytes` says that the two agree and that the message has
no bits beyond the bytes. It is shown part by part (`HoldsBytes.append`). A block's words are
the specification's (`wordsOf_blockWords`), since a window of the message holds the message's
bits (`eval_messageWord`); the hash then follows the specification's `absorb` block by block,
each block by the compression chip's soundness (`compress_spec`).
-/

namespace Arithmetization

/-- A window holds its value's bits from `down`, at the rows from `up`. -/
theorem eval_window (env : Env) {w : Nat} (v : Value w) (down up row : Nat) :
    (v.window down up).term.eval env row =
      (decide (up ≤ row ∧ row - up < min (w - down) (64 - up)) &&
        v.term.eval env (down + (row - up))) := by
  simp only [Linear.eval, Value.window, Relocation.termsAt_moved, termsAt_slice,
    Nat.testBit_mul_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm (row - up) down]
  by_cases h₁ : up ≤ row <;> by_cases h₂ : row - up < min (w - down) (64 - up) <;>
    simp [h₁, h₂]

end Arithmetization

namespace Gadgets.Blake2b

open Arithmetization

abbrev Byte := _root_.Blake2b.Byte

/-! ## What a message holds -/

/-- The bits of a message: its parts' bits, in order, and zero after them. -/
def messageBits (env : Env) : List Part → Bits
  | [], _ => false
  | part :: rest, k =>
    if k < part.width then part.value.term.eval env k else messageBits env rest (k - part.width)

/-- The bits of bytes, each byte's least significant first, and zero after them. -/
def byteBits (bytes : List Byte) : Bits := fun k => (bytes.getD (k / 8) 0).getLsbD (k % 8)

/-- `message` holds `bytes` in `env`: it is as wide as they are, and its bits are theirs. -/
def HoldsBytes (env : Env) (message : List Part) (bytes : List Byte) : Prop :=
  messageWidth message = 8 * bytes.length ∧ ∀ k, messageBits env message k = byteBits bytes k

/-- The little-endian bytes of 64-bit words. -/
def wordBytes {n : Nat} (words : Vector (BitVec 64) n) : Vector Byte (8 * n) :=
  Vector.ofFn fun i : Fin (8 * n) => (words[i.val / 8]'(by omega)).extractLsb' (8 * (i.val % 8)) 8

theorem messageWidth_append : ∀ first second : List Part,
    messageWidth (first ++ second) = messageWidth first + messageWidth second
  | [], _ => by simp [messageWidth]
  | part :: rest, second => by
    simp only [List.cons_append, messageWidth, messageWidth_append rest second, Nat.add_assoc]

theorem messageBits_append (env : Env) : ∀ (first second : List Part) (k : Nat),
    messageBits env (first ++ second) k =
      if k < messageWidth first then messageBits env first k
      else messageBits env second (k - messageWidth first)
  | [], _, _ => by simp [messageWidth]
  | part :: rest, second, k => by
    simp only [List.cons_append, messageBits, messageWidth, messageBits_append env rest second]
    by_cases h : k < part.width
    · simp [h, show k < part.width + messageWidth rest by omega]
    · by_cases h' : k - part.width < messageWidth rest
      · simp [h, h', show k < part.width + messageWidth rest by omega]
      · simp only [h, h', show ¬ k < part.width + messageWidth rest by omega, ↓reduceIte]
        rw [show k - part.width - messageWidth rest = k - (part.width + messageWidth rest) by
          omega]

theorem byteBits_append (first second : List Byte) (k : Nat) :
    byteBits (first ++ second) k =
      if k < 8 * first.length then byteBits first k
      else byteBits second (k - 8 * first.length) := by
  simp only [byteBits, List.getD_eq_getElem?_getD]
  by_cases h : k < 8 * first.length
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_right (by omega),
      show (k - 8 * first.length) / 8 = k / 8 - first.length by omega,
      show (k - 8 * first.length) % 8 = k % 8 by omega]

/-- The empty message holds no bytes. -/
theorem HoldsBytes.nil (env : Env) : HoldsBytes env [] [] :=
  ⟨rfl, fun k => by simp [messageBits, byteBits]⟩

/-- **Messages join as their bytes do.** -/
theorem HoldsBytes.append {env : Env} {first second : List Part} {bytes bytes' : List Byte}
    (h : HoldsBytes env first bytes) (h' : HoldsBytes env second bytes') :
    HoldsBytes env (first ++ second) (bytes ++ bytes') := by
  refine ⟨by rw [messageWidth_append, h.1, h'.1, List.length_append]; omega, fun k => ?_⟩
  rw [messageBits_append, byteBits_append, h.1, h.2, h'.2]

/-- A constant byte holds itself. -/
theorem holdsBytes_bytePart (env : Env) (byte : Nat) :
    HoldsBytes env [bytePart byte] [BitVec.ofNat 8 byte] := by
  refine ⟨rfl, fun k => ?_⟩
  simp only [messageBits, bytePart, byteBits, eval_constant, List.getD_eq_getElem?_getD]
  by_cases h : k < 8
  · simp only [h, ↓reduceIte, decide_true, Bool.true_and, show k / 8 = 0 by omega,
      show k % 8 = k by omega, List.getElem?_cons_zero, Option.getD_some, BitVec.getLsbD_ofNat]
  · have hd : k / 8 = (k / 8 - 1) + 1 := by omega
    rw [hd]
    simp [h]

/-- The bits of a message of 64-bit values. -/
theorem messageBits_words (env : Env) : ∀ (words : List (Value 64)) (k : Nat),
    messageBits env (words.map Part.of) k =
      ((words[k / 64]?).map fun word => word.term.eval env (k % 64)).getD false
  | [], _ => by simp [messageBits]
  | word :: rest, k => by
    simp only [List.map_cons, messageBits, Part.of, messageBits_words env rest]
    by_cases h : k < 64
    · simp [h, show k / 64 = 0 by omega, show k % 64 = k by omega]
    · have hd : k / 64 = (k - 64) / 64 + 1 := by omega
      simp only [h, ↓reduceIte]
      rw [hd, List.getElem?_cons_succ, show (k - 64) % 64 = k % 64 by omega]

theorem messageWidth_words : ∀ words : List (Value 64),
    messageWidth (words.map Part.of) = 64 * words.length
  | [] => rfl
  | word :: rest => by
    simp only [List.map_cons, messageWidth, messageWidth_words rest, Part.of, List.length_cons]
    omega

/-- The bits of the little-endian bytes of 64-bit words are the words' bits. -/
theorem byteBits_wordBytes {n : Nat} (words : Vector (BitVec 64) n) (k : Nat) :
    byteBits (wordBytes words).toList k = (words[k / 64]?.getD 0).getLsbD (k % 64) := by
  simp only [byteBits, wordBytes, List.getD_eq_getElem?_getD, Vector.toList_ofFn,
    List.getElem?_ofFn]
  by_cases h : k / 8 < 8 * n
  · have hn : k / 64 < n := by omega
    simp only [h, ↓reduceDIte, Option.getD_some, BitVec.getLsbD_extractLsb',
      Vector.getElem?_eq_getElem hn, show k % 8 < 8 by omega, decide_true, Bool.true_and]
    congr 2 <;> omega
  · have hn : ¬ k / 64 < n := by omega
    simp only [h, ↓reduceDIte]
    rw [Vector.getElem?_eq_none (by omega)]
    simp

/-- **64-bit words hold their little-endian bytes.** -/
theorem holdsBytes_wordParts (env : Env) {n : Nat} (words : Vector (Value 64) n) :
    HoldsBytes env (wordParts words) (wordBytes (wordsOf env words)).toList := by
  refine ⟨by simp only [wordParts, messageWidth_words, Vector.length_toList]; omega,
    fun k => ?_⟩
  rw [byteBits_wordBytes]
  unfold wordParts
  rw [messageBits_words, Vector.getElem?_toList]
  by_cases h : k / 64 < n
  · rw [Vector.getElem?_eq_getElem h, Vector.getElem?_eq_getElem h]
    simp [wordsOf, wordOf, show k % 64 < 64 by omega]
  · rw [Vector.getElem?_eq_none (by omega), Vector.getElem?_eq_none (by omega)]
    simp

/-! ## A block's words -/

/-- A message's word holds the message's 64 bits from `start`. -/
theorem eval_messageWord (env : Env) : ∀ (message : List Part) (position start row : Nat),
    (messageWord message position start).term.eval env row =
      (decide (row < 64 ∧ position ≤ start + row) &&
        messageBits env message (start + row - position))
  | [], _, _, _ => by simp [messageWord, eval_constant, messageBits]
  | part :: rest, position, start, row => by
    rw [messageWord, eval_xor, eval_window, eval_messageWord env rest, messageBits]
    by_cases h : row < 64 ∧ position ≤ start + row
    · by_cases hk : start + row - position < part.width
      · have h₁ : position - start ≤ row ∧ row - (position - start) <
            min (part.width - (start - position)) (64 - (position - start)) := by omega
        have h₂ : ¬ (row < 64 ∧ position + part.width ≤ start + row) := by omega
        rw [decide_eq_true h, decide_eq_true h₁, decide_eq_false h₂,
          show start - position + (row - (position - start)) = start + row - position by omega]
        simp only [hk, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.xor_false]
      · have h₁ : ¬ (position - start ≤ row ∧ row - (position - start) <
            min (part.width - (start - position)) (64 - (position - start))) := by omega
        have h₂ : row < 64 ∧ position + part.width ≤ start + row := by omega
        rw [decide_eq_true h, decide_eq_false h₁, decide_eq_true h₂,
          show start + row - (position + part.width) = start + row - position - part.width by
            omega]
        simp only [hk, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_xor]
    · have h₁ : ¬ (position - start ≤ row ∧ row - (position - start) <
          min (part.width - (start - position)) (64 - (position - start))) := by omega
      have h₂ : ¬ (row < 64 ∧ position + part.width ≤ start + row) := by omega
      rw [decide_eq_false h, decide_eq_false h₁, decide_eq_false h₂]
      rfl

/-- The bits of a number are the bits of its little-endian bytes. -/
theorem testBit_littleEndian : ∀ (bytes : List Byte) (k : Nat),
    (bytes.foldr (fun (byte : Byte) rest => byte.toNat + 256 * rest) 0).testBit k =
      byteBits bytes k
  | [], k => by simp [byteBits]
  | byte :: rest, k => by
    rw [List.foldr_cons, Nat.add_comm,
      Nat.testBit_two_pow_mul_add (i := 8) _ byte.isLt, testBit_littleEndian rest]
    simp only [byteBits, List.getD_eq_getElem?_getD]
    by_cases h : k < 8
    · simp [h, show k / 8 = 0 by omega, show k % 8 = k by omega, BitVec.getLsbD]
    · have hd : k / 8 = (k - 8) / 8 + 1 := by omega
      simp only [h, ↓reduceIte]
      rw [hd, List.getElem?_cons_succ, show (k - 8) % 8 = k % 8 by omega]

/-- The bits of bytes from byte `n`. -/
theorem byteBits_drop (bytes : List Byte) (n k : Nat) :
    byteBits (bytes.drop n) k = byteBits bytes (8 * n + k) := by
  simp only [byteBits, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show (8 * n + k) / 8 = n + k / 8 by omega, show (8 * n + k) % 8 = k % 8 by omega]

/-- A word of the specification's block holds the first 64 bits of its bytes. -/
theorem getLsbD_wordOfBytes (bytes : List Byte) (k : Nat) :
    (_root_.Blake2b.wordOfBytes bytes).getLsbD k = (decide (k < 64) && byteBits bytes k) := by
  rw [_root_.Blake2b.wordOfBytes, BitVec.getLsbD_ofNat, testBit_littleEndian]
  by_cases h : k < 64
  · simp only [h, decide_true, Bool.true_and, byteBits, List.getD_eq_getElem?_getD,
      List.getElem?_take, show k / 8 < 8 by omega, ↓reduceIte]
  · simp [h]

/-- **A block of a message holds the specification's block of its bytes.** -/
theorem wordsOf_blockWords {env : Env} {message : List Part} {bytes : List Byte}
    (h : HoldsBytes env message bytes) (done : Nat) :
    wordsOf env (blockWords message done) = _root_.Blake2b.block (bytes.drop done) := by
  apply Vector.ext; intro j hj
  have hl : (wordsOf env (blockWords message done))[j] =
      toWord 64 ((messageWord message 0 (8 * done + 64 * j)).term.eval env) := by
    simp only [wordsOf, Fin.getElem_fin, Vector.getElem_ofFn]
    simp only [blockWords, Vector.getElem_ofFn]
  have hr : (_root_.Blake2b.block (bytes.drop done))[j] =
      _root_.Blake2b.wordOfBytes ((bytes.drop done).drop (8 * j)) := by
    simp only [_root_.Blake2b.block, Vector.getElem_ofFn]
  rw [hl, hr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_toWord, eval_messageWord, getLsbD_wordOfBytes, byteBits_drop, byteBits_drop, h.2]
  simp only [hi, decide_true, Bool.true_and, Nat.zero_le, and_self, Nat.sub_zero]
  rw [show 8 * done + 64 * j + i = 8 * done + (8 * (8 * j) + i) by omega]

/-! ## The hash -/

/-- **One compression, in a circuit.** It outputs BLAKE2b's compression function of the words
passed. -/
theorem compress_spec (cv : Vector (Value 64) 8) (block : Vector (Value 64) 16)
    (counter final : Value 64) :
    Spec (compress cv block counter final) (fun r env => wordsOf env r =
      _root_.Blake2b.compress (wordsOf env cv) (wordsOf env block) (wordOf env counter)
        (wordOf env final)) := by
  unfold compress
  refine Spec.seq (callTyped_spec compressionTyped _) fun outs => Spec.pure
    fun env ⟨k, houts, hholds, hcv, hblock, hcounter, hfinal, _⟩ => ?_
  rw [houts]
  dsimp only [compressionTyped, compressionInterface, Values.of]
  rw [wordsOf_outputs, wordsOf_of_inputs hcv, wordsOf_of_inputs hblock,
    wordOf_of_input hcounter, wordOf_of_input hfinal]
  exact compression_sound (fun id => env (.call k id)) hholds

/-- A message's length is its bytes'. -/
theorem HoldsBytes.length {env : Env} {message : List Part} {bytes : List Byte}
    (h : HoldsBytes env message bytes) : messageLength message = bytes.length := by
  unfold messageLength
  rw [h.1]
  omega

/-- **Absorbing a message's blocks, in a circuit**: the specification's `absorb` of the bytes
the message holds, from byte `done`. -/
theorem absorb_spec : ∀ (fuel : Nat) (cv : Vector (Value 64) 8) (message : List Part)
    (done : Nat), Spec (absorb fuel cv message done) fun r env =>
      ∀ bytes, HoldsBytes env message bytes → done ≤ bytes.length →
        wordsOf env r = _root_.Blake2b.absorb fuel (wordsOf env cv) (bytes.drop done) done
  | 0, cv, _, _ => by
    show Spec (pure cv) _
    exact Spec.pure fun _ _ _ _ => rfl
  | fuel + 1, cv, message, done => by
    rw [absorb]
    split
    · next hlast =>
      refine (compress_spec cv _ _ _).mono fun r env hr bytes hbytes hdone => ?_
      rw [hbytes.length] at hlast
      rw [hr, wordsOf_blockWords hbytes, wordOf_constant, wordOf_constant, hbytes.length,
        _root_.Blake2b.absorb, List.length_drop]
      simp only [hlast, ↓reduceIte, show done + (bytes.length - done) = bytes.length by omega]
      rfl
    · next hmore =>
      refine Spec.seq (compress_spec cv _ _ _) fun next =>
        (absorb_spec fuel next message (done + 128)).mono
          fun r env hr hnext bytes hbytes hdone => ?_
      rw [hbytes.length] at hmore
      rw [hr bytes hbytes (by omega), hnext, wordsOf_blockWords hbytes, wordOf_constant,
        wordOf_constant, _root_.Blake2b.absorb, List.length_drop]
      simp only [hmore, ↓reduceIte, List.drop_drop]
      rfl

/-- The constants a personalized hash starts from hold the specification's chaining value. -/
theorem wordsOf_personalizedValues (env : Env) (personal : Vector Byte 16) :
    wordsOf env (personalizedValues personal) = _root_.Blake2b.personalized personal := by
  apply Vector.ext; intro i hi
  simp only [wordsOf, personalizedValues, Fin.getElem_fin, Vector.getElem_ofFn,
    Vector.getElem_map, wordOf_constant, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **BLAKE2b-512, in a circuit.** The 8 words `hash512 personal message` outputs are the
digest of the bytes the message holds: their little-endian bytes are the specification's
`Blake2b.hash512`. -/
theorem hash512_spec (personal : Vector Byte 16) (message : List Part) :
    Spec (hash512 personal message) fun r env => ∀ bytes, HoldsBytes env message bytes →
      _root_.Blake2b.digest (wordsOf env r) = _root_.Blake2b.hash512 personal bytes := by
  unfold hash512
  refine (absorb_spec _ _ message 0).mono fun r env hr bytes hbytes => ?_
  rw [hr bytes hbytes (Nat.zero_le _), wordsOf_personalizedValues, hbytes.length]
  rfl

end Gadgets.Blake2b
