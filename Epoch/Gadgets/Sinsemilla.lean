import Epoch.Gadgets.TableAddition
import Epoch.Spec.RecoveryJoinSplit

/-!
# The Sinsemilla hash

A Sinsemilla hash of a message of bits, from a point `Q` over the generators `S`, by tables.
The message is cut into digits of ten bits, least significant first, the last one zero-extended.
The protocol's sequence takes the point `a` and the digit `d` to `(a + S d) + a`, which is twice
`a` plus `S d`; so over `n` digits it reaches `Q` doubled `n` times plus each digit's generator
doubled as many times as there are digits after it. The table of position `j` holds the
generators doubled `j` times (`positionEntry`), and the start table holds, for each first digit,
`Q` doubled `n` times plus that digit's generator doubled `n - 1` times (`startEntry`). The hash
is one entry of the start table, then for each other digit two entries, a table's and its
double's, and one table step (`hashDigits`).

The digits are wiring: each is ten of the bits the caller's values hold (`messageDigit`), and
nothing is committed for them.

The table step rejects the cases in which the protocol's own additions are not defined,
so a hash the circuit accepts is a defined one (`hashMessage_sound`, with the curve's facts).

The design is ShieldedLabs/epoch-joinsplit's `sequentialHash`.
-/

namespace Gadgets.Sinsemilla

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.TableAddition

/-! ## The message -/

/-- A part of a message: all `width` bits of a value, least significant first. -/
structure MessagePart where
  width : Nat
  value : Value width

/-- A message's bits as a circuit program holds them: the bits of its parts, in order. -/
abbrev Message := List MessagePart

/-- The message of the bits of `values`, in order. -/
def Message.ofValues {w n : Nat} (values : Vector (Value w) n) : Message :=
  values.toList.map fun value => ⟨w, value⟩

/-- The message of a field value's 255 bits. -/
def Message.ofField (x : FieldValue) : Message := Message.ofValues x.low ++ Message.ofValues x.top

/-- The number of bits of a message. -/
def messageSize : Message → Nat
  | [] => 0
  | part :: rest => part.width + messageSize rest

/-- Bits `low` to `low + width - 1` of `value`, at rows `row` onward of a ten-bit digit. -/
def digitPart {n : Nat} (value : Value n) (low width row : Nat) : Value 10 :=
  ⟨⟨10, (value.slice low width).term.terms.map fun p =>
      { p with destinationLow := p.destinationLow + row },
    (value.slice low width).term.constant * 2 ^ row⟩, rfl⟩

/-- The message's bits from `skip`, at rows `row` onward of a ten-bit digit, and zero past the
message's end: the XOR of the parts that reach the digit, each at its rows. -/
def digitBits : Message → Nat → Nat → Value 10
  | [], _, _ => Value.constant 10 0
  | part :: rest, skip, row =>
    if part.width ≤ skip then digitBits rest (skip - part.width) row
    else if 10 ≤ row then Value.constant 10 0
    else (digitPart part.value skip (min (part.width - skip) (10 - row)) row).xor
      (digitBits rest 0 (row + (part.width - skip)))

/-- Digit `i` of a message: its bits `10 i` to `10 i + 9`, zero past its end. -/
def messageDigit (message : Message) (i : Nat) : Value 10 := digitBits message (10 * i) 0

/-- The number of digits of a message of `size` bits. -/
def digitCount (size : Nat) : Nat := (size + 9) / 10

/-! ## The tables -/

/-- The entry at `m` of the table of position `j` over the generators `S`: `S m` doubled `j`
times. -/
def positionEntry (S : Nat → Pallas.Point) (j m : Nat) : Nat := pointEntry (positionPoint S j m)

/-- The entry at `m` of the start table of a hash of `n` digits from `Q` over the generators
`S`: `Q` doubled `n` times, plus `S m` doubled `n - 1` times. -/
def startEntry (S : Nat → Pallas.Point) (Q : Pallas.Point) (n m : Nat) : Nat :=
  pointEntry ((positionPoint (fun _ => Q) n 0).add (positionPoint S (n - 1) m))

/-- The tables of positions below `n` are those of the generators `S`. -/
def PositionTablesOf (tables : Nat → String × (Nat → Nat)) (S : Nat → Pallas.Point) (n : Nat) :
    Prop :=
  ∀ j < n, ∀ m < 1024, (tables j).2 m = positionEntry S j m

/-- The start table is that of a hash of `n` digits from `Q` over the generators `S`. -/
def StartTableOf (start : String × (Nat → Nat)) (S : Nat → Pallas.Point) (Q : Pallas.Point)
    (n : Nat) : Prop :=
  ∀ m < 1024, start.2 m = startEntry S Q n m

/-- The position tables made by doubling the generators `S`, each with its name. -/
def positionTables (S : Nat → Pallas.Point) (j : Nat) : String × (Nat → Nat) :=
  (s!"sinsemilla position {j}", positionEntry S j)

/-- The start table of a hash of `n` digits from `Q`, made by doubling, with its name. -/
def startTable (name : String) (S : Nat → Pallas.Point) (Q : Pallas.Point) (n : Nat) :
    String × (Nat → Nat) :=
  (name, startEntry S Q n)

/-! ## The hash -/

/-- The Sinsemilla hash of a message of at least one bit, with `start` the start table of a hash
of the message's number of digits and `tables j` the table of position `j`: one table chip for
the first digit, and two table chips and a table step for each other digit. -/
def hashMessage (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (message : Message) : CircuitM PointValue :=
  composite "sinsemilla hash" do
    hashDigits start tables (messageDigit message 0)
      ((List.range' 1 (digitCount (messageSize message) - 1)).map (messageDigit message))

/-- The hash of the incoming viewing key: of the 255 bits of the `x` of the spend authorization
point `ak`, then the 255 bits of the nullifier key `nk`. 51 digits. -/
def incomingViewingKeyHash (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (ak nk : FieldValue) : CircuitM PointValue :=
  hashMessage start tables (Message.ofField ak ++ Message.ofField nk)

/-- The hash of a note commitment: of the 576 bits of the note's fields, then the 255 bits of
`rho` and the 255 bits of `psi`. 109 digits, the last of six bits. -/
def noteCommitmentHash (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (fields : Message) (rho psi : FieldValue) : CircuitM PointValue :=
  hashMessage start tables (fields ++ (Message.ofField rho ++ Message.ofField psi))

end Gadgets.Sinsemilla
