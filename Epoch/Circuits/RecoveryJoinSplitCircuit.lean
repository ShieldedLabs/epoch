import Epoch.Circuits.RecoveryJoinSplit
import Epoch.Arithmetization.Lowering

/-!
# The Recovery JoinSplit circuit and its public input

The circuit the Recovery JoinSplit program (`Epoch/Circuits/RecoveryJoinSplit.lean`) assembles
to, and the encoding of the specification's statement as the public input of a chip system the
circuit lowers to.

The public input has one word per public value, in the program's order: the anchor as its 8
little-endian words of 32 bits, each nullifier and each commitment's `x` as the four limbs of its
number (bits 0 to 63, 64 to 127, 128 to 191 and 192 to 254), the net value as one word of 64
bits, and the signature hash as its 8 words. These are the 200 bytes of `Statement.encode` as
little-endian words (`publicOfBytes`), which `Epoch/Proofs/Circuits/RecoveryJoinSplitBytes.lean`
proves.
-/

namespace Circuits.RecoveryJoinSplit

open R1CS (ChipSystem)
open Arithmetization Gadgets.JoinSplit

/-- The program's handles. It is irreducible, so that no proof evaluates the program;
`handles_eq` unfolds it. -/
@[irreducible] def handles (T : Tables) : Handles := (program T {}).1

theorem handles_eq (T : Tables) : handles T = (program T {}).1 := by unfold handles; rfl

/-- The circuit, with tables `T`. -/
def circuit (T : Tables) : Circuit := assemble (program T) publics

/-- Limb `l` of the number `n`: its bits `64 l` to `64 l + 63`. -/
def limb (n l : Nat) : Nat := n / 2 ^ (64 * l) % 2 ^ 64

/-- Public word `j` of statement `s`, as a number: the anchor in words 0 to 7, the limbs of the
two nullifiers in words 8 to 15 and of the two commitments' `x` in words 16 to 23, the net value
in word 24, and the signature hash in words 25 to 32. -/
def publicNat (s : _root_.RecoveryJoinSplit.Statement) (j : Nat) : Nat :=
  if h : j < 8 then (Blake3.keyWords s.anchor)[j].toNat
  else if j < 12 then limb (s.nullifier 0).val (j - 8)
  else if j < 16 then limb (s.nullifier 1).val (j - 12)
  else if j < 20 then limb (s.commitmentX 0).val (j - 16)
  else if j < 24 then limb (s.commitmentX 1).val (j - 20)
  else if j = 24 then s.net.toNat
  else if h : j < 33 then (Blake3.keyWords s.sigHash)[j - 25].toNat
  else 0

/-- The public input of statement `s` to system `C`: its public values, one per word,
zero-extended. -/
def encodePublic (C : ChipSystem) (s : _root_.RecoveryJoinSplit.Statement) :
    R1CS.PublicInput C.publicWords :=
  fun j => BitVec.ofNat 64 (publicNat s j.val)

/-- Where public word `j` lies in a statement's 200 bytes: its first byte, and how many bytes
it is. The anchor's and the signature hash's words are 4 bytes each, and the others 8. -/
def publicBytes (j : Nat) : Nat × Nat :=
  if j < 8 then (4 * j, 4)
  else if j < 24 then (32 + 8 * (j - 8), 8)
  else if j = 24 then (160, 8)
  else (168 + 4 * (j - 25), 4)

/-- Public word `j` of a statement's bytes, as a number: its bytes' little-endian number. -/
def publicNatOfBytes (bytes : List _root_.RecoveryJoinSplit.Byte) (j : Nat) : Nat :=
  _root_.RecoveryJoinSplit.ofLittleEndian
    ((bytes.drop (publicBytes j).1).take (publicBytes j).2)

/-- The public input of a statement's 200 bytes to system `C`: each public word is the
little-endian number of its bytes. -/
def publicOfBytes (C : ChipSystem) (bytes : List _root_.RecoveryJoinSplit.Byte) :
    R1CS.PublicInput C.publicWords :=
  fun j => BitVec.ofNat 64 (publicNatOfBytes bytes j.val)

end Circuits.RecoveryJoinSplit
