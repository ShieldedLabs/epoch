import Epoch.Gadgets.Sinsemilla
import Epoch.Proofs.Gadgets.FixedBase

/-!
# The Sinsemilla hash's message, proved

`messageDigits_value`: the digits a hash's tables see are the specification's digits
(`RecoveryJoinSplit.digits`) of the bits the message's values hold (`messageBits`).
`messageBits_ofField` and `messageBits_bytes` say what those bits are for a field value and for
bytes. That the hash's result is the specification's point, and that the hash is defined, are
facts about the curve, proved with the curve's.
-/

namespace Gadgets.Sinsemilla

open Arithmetization Gadgets.FieldProduct Gadgets.TableAddition RecoveryJoinSplit

/-- The bits a message holds in `env`. -/
def messageBits (env : Env) : Message → List Bool
  | [] => []
  | part :: rest => (List.range part.width).map (part.value.term.eval env) ++ messageBits env rest

theorem messageBits_append (env : Env) : ∀ a b : Message,
    messageBits env (a ++ b) = messageBits env a ++ messageBits env b
  | [], _ => rfl
  | part :: rest, b => by
    show _ ++ messageBits env (rest ++ b) = (_ ++ messageBits env rest) ++ _
    rw [messageBits_append env rest b, List.append_assoc]

theorem length_messageBits (env : Env) : ∀ message : Message,
    (messageBits env message).length = messageSize message
  | [] => rfl
  | part :: rest => by
    show (_ ++ messageBits env rest).length = part.width + messageSize rest
    rw [List.length_append, List.length_map, List.length_range, length_messageBits env rest]

/-- Bit `i` of a list of bits, and zero past its end. -/
abbrev bitAt (bits : List Bool) (i : Nat) : Bool := bits[i]?.getD false

theorem bitAt_append_left {a b : List Bool} {i : Nat} (h : i < a.length) :
    bitAt (a ++ b) i = bitAt a i := by
  unfold bitAt; rw [List.getElem?_append_left h]

theorem bitAt_append_right {a b : List Bool} {i : Nat} (h : a.length ≤ i) :
    bitAt (a ++ b) i = bitAt b (i - a.length) := by
  unfold bitAt; rw [List.getElem?_append_right h]

theorem bitAt_map_range (f : Nat → Bool) {w i : Nat} (h : i < w) :
    bitAt ((List.range w).map f) i = f i := by
  simp [bitAt, h]

/-! ## A digit's bits -/

/-- A part of a digit holds its value's bits from `low`, at the rows from `row`. -/
theorem eval_digitPart (env : Env) {n : Nat} (value : Value n) (low width row r : Nat) :
    (digitPart value low width row).term.eval env r =
      (decide (row ≤ r ∧ r < row + width) && value.term.eval env (low + (r - row))) := by
  have hterms : ∀ terms : List (Placement Var),
      termsAt env (terms.map fun p => { p with destinationLow := p.destinationLow + row }) r =
        (decide (row ≤ r) && termsAt env terms (r - row)) := by
    intro terms
    induction terms with
    | nil => simp [termsAt]
    | cons p ps ih =>
      rw [List.map_cons, termsAt_cons, termsAt_cons, ih]
      simp only [Placement.bitAt]
      by_cases h : row ≤ r
      · have hiff : (p.destinationLow + row ≤ r ∧ r < p.destinationLow + row + p.length) ↔
            (p.destinationLow ≤ r - row ∧ r - row < p.destinationLow + p.length) := by omega
        simp only [h, hiff, decide_true, Bool.true_and,
          show r - (p.destinationLow + row) = r - row - p.destinationLow by omega]
      · have hnot : ¬ (p.destinationLow + row ≤ r ∧ r < p.destinationLow + row + p.length) := by
          omega
        simp [h, hnot]
  have hslice := eval_slice env value low width (r - row)
  simp only [Linear.eval] at hslice
  show (termsAt env ((value.slice low width).term.terms.map _) r ^^
    ((value.slice low width).term.constant * 2 ^ row).testBit r) = _
  rw [hterms, Nat.testBit_mul_two_pow]
  have hiff : (row ≤ r ∧ r < row + width) ↔ (row ≤ r ∧ r - row < width) := by omega
  rw [← Bool.and_xor_distrib_left, hslice, decide_eq_decide.mpr hiff, Bool.decide_and,
    Bool.and_assoc]
  rfl

/-- **A digit's bits** are the message's from `skip`, at the rows from `row`. -/
theorem eval_digitBits (env : Env) : ∀ (message : Message) (skip row r : Nat),
    (digitBits message skip row).term.eval env r =
      (decide (row ≤ r ∧ r < 10) && bitAt (messageBits env message) (skip + (r - row)))
  | [], skip, row, r => by
    show (Value.constant 10 0).term.eval env r = _
    rw [eval_constant]
    simp [bitAt, messageBits]
  | part :: rest, skip, row, r => by
    have hlength : ((List.range part.width).map (part.value.term.eval env)).length = part.width :=
      by rw [List.length_map, List.length_range]
    unfold digitBits
    show _ = (_ && bitAt (_ ++ messageBits env rest) _)
    split
    · next hskip =>
      rw [eval_digitBits env rest, bitAt_append_right (by omega), hlength,
        show skip + (r - row) - part.width = skip - part.width + (r - row) by omega]
    · next hskip =>
      split
      · next hrow =>
        rw [eval_constant, decide_eq_false (by omega : ¬ (row ≤ r ∧ r < 10))]
        simp
      · next hrow =>
        rw [eval_xor, eval_digitPart, eval_digitBits env rest]
        by_cases hr : row ≤ r ∧ r < 10
        · by_cases hin : skip + (r - row) < part.width
          · rw [bitAt_append_left (by omega), bitAt_map_range _ hin, decide_eq_true hr,
              decide_eq_true (by omega :
                row ≤ r ∧ r < row + min (part.width - skip) (10 - row)),
              decide_eq_false (by omega : ¬ (row + (part.width - skip) ≤ r ∧ r < 10))]
            simp
          · rw [bitAt_append_right (by omega), hlength, decide_eq_true hr,
              decide_eq_false (by omega :
                ¬ (row ≤ r ∧ r < row + min (part.width - skip) (10 - row))),
              decide_eq_true (by omega : row + (part.width - skip) ≤ r ∧ r < 10),
              show skip + (r - row) - part.width = 0 + (r - (row + (part.width - skip))) by
                omega]
            simp
        · rw [decide_eq_false hr, decide_eq_false (by omega :
              ¬ (row ≤ r ∧ r < row + min (part.width - skip) (10 - row))),
            decide_eq_false (by omega : ¬ (row + (part.width - skip) ≤ r ∧ r < 10))]
          simp

/-! ## The digits -/

/-- The number's low bit, and the rest above it. -/
theorem number_succ' (f : Bits) (n : Nat) :
    number f (n + 1) = (f 0).toNat + 2 * number (fun i => f (i + 1)) n := by
  rw [Nat.add_comm n 1, number_add f 1 n, number_one, Nat.pow_one]

/-- The specification's digit of a chunk of bits is the number of its bits. -/
theorem digit_eq_number : ∀ (chunk : List Bool) (n : Nat), chunk.length ≤ n →
    digit chunk = number (fun i => bitAt chunk i) n
  | [], n, _ => by
    rw [number_zero n fun i _ => by simp [bitAt]]
    rfl
  | b :: chunk, 0, h => absurd h (by simp)
  | b :: chunk, n + 1, h => by
    rw [number_succ']
    show b.toNat + 2 * digit chunk = _
    rw [digit_eq_number chunk n (by simpa using h)]
    simp [bitAt]

/-- **A message's digit** is the specification's digit of its ten bits from `10 i`. -/
theorem messageDigit_value (env : Env) (message : Message) (i : Nat) :
    digitIn env (messageDigit message i) =
      digit (((messageBits env message).drop (10 * i)).take 10) := by
  rw [digit_eq_number _ 10 (List.length_take_le _ _)]
  refine number_congr 10 fun r hr => ?_
  unfold messageDigit
  rw [eval_digitBits]
  simp [bitAt, hr, List.getElem?_drop]

/-- **The digits a hash's tables see** are the specification's digits of the bits the message
holds. -/
theorem messageDigits_value (env : Env) (message : Message) (hsize : 0 < messageSize message) :
    (messageDigit message 0 ::
        (List.range' 1 (digitCount (messageSize message) - 1)).map (messageDigit message)).map
      (digitIn env) = digits (messageBits env message) := by
  have hcount : 0 < digitCount (messageSize message) := by unfold digitCount; omega
  unfold digits
  rw [length_messageBits]
  show _ = (List.range (digitCount (messageSize message))).map _
  rw [show digitCount (messageSize message) = digitCount (messageSize message) - 1 + 1 by omega,
    List.range_eq_range', List.range'_succ, List.map_cons, List.map_cons, List.map_map,
    messageDigit_value]
  congr 1
  exact List.map_congr_left fun i _ => messageDigit_value env message i

/-- Every digit of the specification's is below `2^10`. -/
theorem digits_lt (message : List Bool) : ∀ d ∈ digits message, d < 1024 := by
  intro d hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
  rw [digit_eq_number _ 10 (List.length_take_le _ _)]
  exact number_lt _ 10

/-! ## What a message's values hold -/

/-- A function over the first `a` of `a + b` numbers, and over the rest. -/
theorem map_range_add {α : Type} (f : Nat → α) (a b : Nat) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map fun i => f (a + i) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- A field value's message is its four limbs. -/
theorem ofField_eq (x : FieldValue) : Message.ofField x =
    [⟨64, x.low[0]⟩, ⟨64, x.low[1]⟩, ⟨64, x.low[2]⟩, ⟨63, x.top[0]⟩] := by
  obtain ⟨⟨⟨low⟩, hlow⟩, ⟨⟨top⟩, htop⟩⟩ := x
  match low, hlow, top, htop with
  | [_, _, _], _, [_], _ => rfl

theorem messageSize_ofField (x : FieldValue) : messageSize (Message.ofField x) = 255 := by
  rw [ofField_eq]; rfl

theorem messageSize_append : ∀ a b : Message,
    messageSize (a ++ b) = messageSize a + messageSize b
  | [], _ => (Nat.zero_add _).symm
  | part :: rest, b => by
    show part.width + messageSize (rest ++ b) = part.width + messageSize rest + messageSize b
    rw [messageSize_append rest b, Nat.add_assoc]

/-- A field value's message holds the 255 bits of its number. -/
theorem messageBits_ofField (env : Env) (x : FieldValue) :
    messageBits env (Message.ofField x) = bits (x.value env) 255 := by
  have h₀ : (List.range 64).map (x.low[0].term.eval env) =
      (List.range 64).map fun i => (x.value env).testBit i :=
    List.map_congr_left fun i hi => by
      rw [List.mem_range] at hi
      rw [FixedBase.FieldValue.testBit_value env x (by omega), show i / 64 = 0 by omega,
        show i % 64 = i by omega]
      rfl
  have h₁ : (List.range 64).map (x.low[1].term.eval env) =
      (List.range 64).map fun i => (x.value env).testBit (64 + i) :=
    List.map_congr_left fun i hi => by
      rw [List.mem_range] at hi
      rw [FixedBase.FieldValue.testBit_value env x (by omega), show (64 + i) / 64 = 1 by omega,
        show (64 + i) % 64 = i by omega]
      rfl
  have h₂ : (List.range 64).map (x.low[2].term.eval env) =
      (List.range 64).map fun i => (x.value env).testBit (64 + (64 + i)) :=
    List.map_congr_left fun i hi => by
      rw [List.mem_range] at hi
      rw [FixedBase.FieldValue.testBit_value env x (by omega),
        show (64 + (64 + i)) / 64 = 2 by omega, show (64 + (64 + i)) % 64 = i by omega]
      rfl
  have h₃ : (List.range 63).map (x.top[0].term.eval env) =
      (List.range 63).map fun i => (x.value env).testBit (64 + (64 + (64 + i))) :=
    List.map_congr_left fun i hi => by
      rw [List.mem_range] at hi
      rw [FixedBase.FieldValue.testBit_value env x (by omega),
        show (64 + (64 + (64 + i))) / 64 = 3 by omega,
        show (64 + (64 + (64 + i))) % 64 = i by omega]
      rfl
  rw [ofField_eq]
  unfold bits
  rw [show 255 = 64 + (64 + (64 + 63)) from rfl, map_range_add, map_range_add, map_range_add]
  show _ ++ (_ ++ (_ ++ (_ ++ []))) = _
  rw [List.append_nil, h₀, h₁, h₂, h₃]

/-- The bits of a byte and of the bytes above it. -/
theorem bits_byte (byte : Byte) (rest m : Nat) :
    bits (byte.toNat + 256 * rest) (8 + m) = bits byte.toNat 8 ++ bits rest m := by
  have hlt : byte.toNat < 2 ^ 8 := byte.isLt
  unfold bits
  rw [map_range_add]
  congr 1 <;> refine List.map_congr_left fun i hi => ?_
  · rw [List.mem_range] at hi
    rw [Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ hlt, ite_eq_left hi]
  · rw [Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ hlt,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A message of bytes holds the bits of the number whose little-endian bytes they hold. -/
theorem messageBits_bytes (env : Env) : ∀ bytes : List (Value 8),
    messageBits env (bytes.map fun value => ⟨8, value⟩) =
      bits (ofLittleEndian (bytes.map (wordOf env))) (8 * bytes.length)
  | [] => rfl
  | byte :: bytes => by
    show (List.range 8).map (byte.term.eval env) ++ messageBits env (bytes.map _) =
      bits ((wordOf env byte).toNat + 256 * ofLittleEndian (bytes.map (wordOf env)))
        (8 * (bytes.length + 1))
    rw [messageBits_bytes env bytes, Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * bytes.length) 8,
      bits_byte]
    congr 1
    unfold bits
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [BitVec.testBit_toNat, wordOf, getLsbD_toWord]
    simp [hi]

/-! ## The tables made by doubling -/

/-- **The position tables made by doubling are the generators'.** -/
theorem positionTablesOf_positionTables (S : Nat → Pallas.Point) (n : Nat) :
    PositionTablesOf (positionTables S) S n := fun _ _ _ _ => rfl

/-- **The start table made by doubling is the hash's.** -/
theorem startTableOf_startTable (name : String) (S : Nat → Pallas.Point) (Q : Pallas.Point)
    (n : Nat) : StartTableOf (startTable name S Q n) S Q n := fun _ _ => rfl

end Gadgets.Sinsemilla
