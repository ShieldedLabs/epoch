import Epoch.Gadgets.JoinSplit

/-!
# The Recovery JoinSplit as a circuit program

The Recovery JoinSplit statement (`Epoch/Spec/RecoveryJoinSplit.lean`) as a circuit program:
the keys of the spending key; for each of the two pairs of notes, the spent note with its
nullifier and its place in the tree, and the new note, whose `rho` is that nullifier; and the
value balance.

The public values are the statement's, in the order of its encoding: the anchor as 8 words of 32
bits, the two nullifiers and the two commitments' `x`, each in limbs of 64, 64, 64 and 63 bits,
the net value as one of 64 bits, and the signature hash as 8 words of 32 bits. The anchor, the
net value and the signature hash are public inputs, which the program reads as public values
and the circuit makes public as themselves; nothing reads the signature hash.
-/

namespace Circuits.RecoveryJoinSplit

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.JoinSplit
  Gadgets.Balance

/-- The anchor: public values 0 to 7. -/
def anchor : Vector (Value 32) 8 := Vector.ofFn fun k => publicValue 32 k

/-- The net value: public value 24. -/
def net : Value 64 := publicValue 64 24

/-- The signature hash: public values 25 to 32. -/
def sigHash : Vector (Value 32) 8 := Vector.ofFn fun k => publicValue 32 (25 + k)

/-- A point that is a private input. -/
def privatePoint : CircuitM PointValue := do
  return ⟨← privateFieldValue, ← privateFieldValue⟩

/-- A spent note's private inputs, in order. -/
def spentNoteInputs : CircuitM SpentNote := do
  let gd ← privatePoint
  let seed ← privateInputs 4 64
  let value ← privateInput 64
  let internal ← privateInput 1
  let rho ← privateFieldValue
  let position ← privateInputs 32 1
  let siblings ← Vector.ofFnM fun _ : Fin 32 => privateInputs 8 32
  return { gd, seed, value, internal, rho, position, siblings }

/-- A new note's private inputs, in order. -/
def madeNoteInputs : CircuitM MadeNote := do
  let gd ← privatePoint
  let pk ← privatePoint
  let seed ← privateInputs 4 64
  let value ← privateInput 64
  return { gd, pk, seed, value }

/-- What a pair of notes holds: the spent note and the new one, with the nullifier and the
commitment's `x`, which the circuit makes public. -/
structure PairHandles where
  spent       : SpentNote
  made        : MadeNote
  nullifier   : FieldValue
  commitmentX : FieldValue

/-- One pair of notes: a spent note, and a new note whose `rho` is its nullifier. -/
def pair (T : Tables) (k : KeyValues) : CircuitM PairHandles := do
  let spent ← spentNoteInputs
  let nullifier ← spend T k spent anchor
  let made ← madeNoteInputs
  let commitmentX ← output T made nullifier
  return ⟨spent, made, nullifier, commitmentX⟩

/-- What the program returns: the spending key and the two pairs of notes. -/
structure Handles where
  spendingKey : Vector (Value 64) 4
  first       : PairHandles
  second      : PairHandles

/-- The circuit program. -/
def program (T : Tables) : CircuitM Handles := do
  let spendingKey ← privateInputs 4 64
  let k ← keys T spendingKey
  let first ← pair T k
  let second ← pair T k
  assertBalance first.spent.value second.spent.value first.made.value second.made.value net
  return ⟨spendingKey, first, second⟩

/-- A field value's terms, in the order of its limbs. -/
def fieldTerms (x : FieldValue) : List Term := (x.low.toList.map (·.term)) ++ [x.top[0].term]

/-- The circuit's public values: the anchor, the two nullifiers, the two commitments' `x`, the
net value and the signature hash. -/
def publics (h : Handles) : List Term :=
  anchor.toList.map (·.term) ++ fieldTerms h.first.nullifier ++ fieldTerms h.second.nullifier ++
    fieldTerms h.first.commitmentX ++ fieldTerms h.second.commitmentX ++ [net.term] ++
    sigHash.toList.map (·.term)

end Circuits.RecoveryJoinSplit
