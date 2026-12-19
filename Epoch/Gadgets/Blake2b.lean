import Epoch.Gadgets.Blake2bCompression
import Epoch.Arithmetization.Log

/-!
# BLAKE2b in circuits

The unkeyed, personalized BLAKE2b-512 hash as a circuit program: one call of the compression
chip (`Epoch/Gadgets/Blake2bCompression.lean`) per block of 128 bytes.

A message is a list of parts, each a value of some width, least significant bit first: its bits
are the parts' bits in order, and byte `i` of the message is bits `8 i` to `8 i + 7`. So a
64-bit value is 8 bytes, little-endian, and a byte that is a constant is a constant of 8 bits.
A block's words are windows of 64 bits of the message. A window is linear wiring: slices of the
parts it covers, moved to their rows, and the constants between them. Nothing is committed for
it, whatever the parts' widths and wherever they start.
-/

namespace Arithmetization

/-- A window of `v` in a 64-bit value: the bits of `v` from row `down`, at rows from `up`, as
many as `v` has left and the 64 rows hold. -/
def Value.window {w : Nat} (v : Value w) (down up : Nat) : Value 64 :=
  let count := min (w - down) (64 - up)
  ⟨⟨64, (v.term.terms.filterMap (·.slice down count)).map fun p =>
      { p with destinationLow := p.destinationLow + up },
    (v.term.constant / 2 ^ down) % 2 ^ count * 2 ^ up⟩, rfl⟩

end Arithmetization

namespace Gadgets.Blake2b

open Arithmetization

/-! ## Messages -/

/-- A part of a message: a value of `width` bits. -/
structure Part where
  width : Nat
  value : Value width

/-- A value as a part of a message. -/
def Part.of {w : Nat} (value : Value w) : Part := ⟨w, value⟩

/-- 64-bit words as parts of a message: 8 bytes each, little-endian. -/
def wordParts {n : Nat} (words : Vector (Value 64) n) : List Part := words.toList.map Part.of

/-- The byte `byte` as a part of a message. -/
def bytePart (byte : Nat) : Part := ⟨8, Value.constant 8 byte⟩

/-- The width of a message in bits. -/
def messageWidth : List Part → Nat
  | [] => 0
  | part :: rest => part.width + messageWidth rest

/-- The length of a message in bytes. -/
def messageLength (message : List Part) : Nat := messageWidth message / 8

/-- The 64 bits from bit `start` of a message whose first bit is bit `position`: zero outside
the message. -/
def messageWord : List Part → (position start : Nat) → Value 64
  | [], _, _ => Value.constant 64 0
  | part :: rest, position, start =>
    (part.value.window (start - position) (position - start)).xor
      (messageWord rest (position + part.width) start)

/-- The 16 words of the block of `message` that starts at byte `done`, zero-padded. -/
def blockWords (message : List Part) (done : Nat) : Vector (Value 64) 16 :=
  Vector.ofFn fun j : Fin 16 => messageWord message 0 (8 * done + 64 * j.val)

/-! ## The hash -/

/-- One compression: the next chaining value from `cv` and `block`, with the byte counter and
the final block's mask. -/
def compress (cv : Vector (Value 64) 8) (block : Vector (Value 64) 16)
    (counter final : Value 64) : CircuitM (Vector (Value 64) 8) := do
  let outputs ← callTyped compressionTyped (cv, block, #v[counter], #v[final], ())
  return outputs.1

/-- The chaining value after the blocks of `message` from byte `done`, from `cv`: one
compression per block, the last, which may be short or empty, with the final mask. `fuel`
bounds the blocks, as in the specification's `Blake2b.absorb`. -/
def absorb : Nat → Vector (Value 64) 8 → List Part → Nat → CircuitM (Vector (Value 64) 8)
  | 0, cv, _, _ => pure cv
  | fuel + 1, cv, message, done =>
    if messageLength message - done ≤ 128 then
      compress cv (blockWords message done) (Value.constant 64 (messageLength message))
        (Value.constant 64 (2 ^ 64 - 1))
    else do
      let next ← compress cv (blockWords message done) (Value.constant 64 (done + 128))
        (Value.constant 64 0)
      absorb fuel next message (done + 128)

/-- The chaining value a hash personalized `personal` starts from, as constants. -/
def personalizedValues (personal : Vector _root_.Blake2b.Byte 16) : Vector (Value 64) 8 :=
  (_root_.Blake2b.personalized personal).map fun word => Value.constant 64 word.toNat

/-- Unkeyed BLAKE2b-512 of `message` with personalization `personal`: the 8 words of the
digest, which are its 64 bytes, little-endian. One call of the compression chip per 128 bytes,
and one for the empty message. -/
def hash512 (personal : Vector _root_.Blake2b.Byte 16) (message : List Part) :
    CircuitM (Vector (Value 64) 8) :=
  absorb (messageLength message / 128 + 1) (personalizedValues personal) message 0

end Gadgets.Blake2b
