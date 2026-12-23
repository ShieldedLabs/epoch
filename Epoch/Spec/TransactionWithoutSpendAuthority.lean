import Epoch.Spec.R1CS
import Epoch.Spec.Transaction.Hashes

/-!
# The transaction statement, WITHOUT SPEND AUTHORITY

**The relation here does not check that anyone authorized the spends.** It leaves out the
specification's section on spend authority: the signature by `ak` on the sighash. So the witness
has no signature, `sighash` is a public input that nothing constrains, and whoever knows the
viewing key `(ak, nk)` and the notes can meet the relation. It must not be used to authorize a
spend, alone or beside a signature checked separately: `ak` is private, so nothing links that
signature's key to the `ak` here.

It is the rest of the statement of `specs/statements/transaction`, on bytes, for `N` Actions: its
public input, its private witness, how each is written, and the relations of every other section.
Those are incoming viewing key integrity, and for each Action diversified address integrity, the
old and new note commitments, Merkle path validity, nullifier integrity and the enable flags, and
the value balance across all Actions.

The specification allows 2, 4, 8 or 16 Actions. The definitions here are for any number.
-/

namespace TransactionWithoutSpendAuthority

open Blake3 Transaction

/-! ## Values -/

/-- The public input of a statement with `N` Actions. -/
structure Statement (N : Nat) where
  /-- The transaction's digest. Nothing here constrains it: a signature on it would. -/
  sighash        : Digest
  /-- A root of the note commitment tree. -/
  anchor         : Digest
  /-- `valueBalance`, as its 64-bit two's complement: the integer is `valueBalance.toInt`. -/
  valueBalance   : BitVec 64
  /-- Whether spends of non-zero value are allowed. -/
  enableSpends   : Bool
  /-- Whether outputs of non-zero value are allowed. -/
  enableOutputs  : Bool
  /-- `nf_i`, the nullifier of each Action's spent note. -/
  nullifiers     : Vector Digest N
  /-- `cm^new_i`, the commitment of each Action's new note. -/
  newCommitments : Vector Digest N
  deriving DecidableEq

/-- The private inputs of one Action. -/
structure ActionWitness where
  /-- `d`, the diversifier of the spent note's address. -/
  diversifier : Vector Byte 11
  /-- `v^old`, the spent note's value. -/
  valueOld    : BitVec 64
  /-- `ρ^old`, the nullifier published by the Action that made the spent note. -/
  rhoOld      : Digest
  /-- `rcm^old`, the spent note's commitment trapdoor. -/
  rcmOld      : Digest
  /-- `pos`, the spent note's position in the tree. -/
  position    : BitVec 32
  /-- `sib_0` to `sib_31`, the spent note's Merkle path from the leaf up. -/
  siblings    : Vector Digest 32
  /-- `apk^new`, the new note's paying key. -/
  apkNew      : Digest
  /-- `v^new`, the new note's value. -/
  valueNew    : BitVec 64
  /-- `rcm^new`, the new note's commitment trapdoor. -/
  rcmNew      : Digest

/-- The private witness of a statement with `N` Actions. The specification's has a signature by
`ak` as well, which is left out here. -/
structure Witness (N : Nat) where
  /-- `ak`, the spend validating key, which owns every spent note. -/
  ak      : Digest
  /-- `nk`, the nullifier deriving key of every spent note. -/
  nk      : Digest
  /-- Each Action's private inputs. -/
  actions : Vector ActionWitness N

/-! ## The relation -/

/-- The relations of Action `i`, with incoming viewing key `ivk`: Merkle path validity of its
spent note, whose paying key and commitment are derived, nullifier integrity, the new note's
commitment, and the two enable flags. -/
def ActionHolds {N : Nat} (x : Statement N) (ivk nk : Digest) (i : Fin N)
    (a : ActionWitness) : Prop :=
  let commitmentOld := noteCommitment (payingKey ivk a.diversifier) a.valueOld a.rhoOld a.rcmOld
  (a.valueOld = 0 ∨
    merkleRoot commitmentOld a.position.toNat a.siblings.toList = x.anchor) ∧
  nullifier nk commitmentOld = x.nullifiers[i] ∧
  noteCommitment a.apkNew a.valueNew x.nullifiers[i] a.rcmNew = x.newCommitments[i] ∧
  (a.valueOld = 0 ∨ x.enableSpends = true) ∧
  (a.valueNew = 0 ∨ x.enableOutputs = true)

/-- The value balance: over the integers, the spent notes' values less the new notes' values are
`valueBalance`. -/
def ValueBalanceHolds {N : Nat} (x : Statement N) (w : Witness N) : Prop :=
  ((w.actions.toList.map (·.valueOld.toNat)).sum : Int) -
    ((w.actions.toList.map (·.valueNew.toNat)).sum : Int) = x.valueBalance.toInt

/-- **The relation of the statement with `N` Actions, WITHOUT SPEND AUTHORITY**: every Action's
relations hold, with `ivk` derived from `ak` and `nk`, and the values balance. It holds of any
`sighash`: that `ak` signed it is not checked. -/
def Relation (N : Nat) (x : Statement N) (w : Witness N) : Prop :=
  (∀ i : Fin N, ActionHolds x (incomingViewingKey w.ak w.nk) w.nk i w.actions[i]) ∧
    ValueBalanceHolds x w

instance {N : Nat} (x : Statement N) (ivk nk : Digest) (i : Fin N)
    (a : ActionWitness) : Decidable (ActionHolds x ivk nk i a) := by
  unfold ActionHolds; infer_instance

instance {N : Nat} (x : Statement N) (w : Witness N) : Decidable (ValueBalanceHolds x w) := by
  unfold ValueBalanceHolds; infer_instance

instance (N : Nat) (x : Statement N) (w : Witness N) :
    Decidable (Relation N x w) := by
  unfold Relation; infer_instance

/-! ## How the public input is written -/

/-- The specification's public input string, of `80 + 64 N` bytes: `sighash`, `anchor`,
`LE_8(valueBalance mod 2^64)`, `LE_8(enableSpends + 2 enableOutputs)`, then `nf_i` and `cm^new_i`
for each Action. -/
def Statement.encode {N : Nat} (x : Statement N) : List Byte :=
  x.sighash.toList ++ x.anchor.toList ++ littleEndian 8 x.valueBalance.toNat ++
    littleEndian 8 (x.enableSpends.toNat + 2 * x.enableOutputs.toNat) ++
    (List.finRange N).flatMap fun i => x.nullifiers[i].toList ++ x.newCommitments[i].toList

/-- Bit `i` of a byte string, as the specification numbers them: bit `i % 8`, least significant
first, of byte `i / 8`. -/
def bitOf (bytes : List Byte) (i : Nat) : Bool := (bytes.getD (i / 8) 0).getLsbD (i % 8)

/-- The number of 64-bit words of the public input string. -/
abbrev publicWordCount (N : Nat) : Nat := 10 + 8 * N

/-- The public words of a statement: the public input string, 64 bits to a word, in order. -/
def encodePublic {N : Nat} (x : Statement N) : R1CS.PublicInput (publicWordCount N) :=
  fun j => R1CS.pack64 fun k => bitOf x.encode (64 * j.val + k.val)

/-! ## How a witness is written -/

/-- The 1,183 bytes of an Action's private inputs: its fields in order, integers little-endian. -/
def ActionWitness.encode (a : ActionWitness) : List Byte :=
  a.diversifier.toList ++ littleEndian 8 a.valueOld.toNat ++ a.rhoOld.toList ++ a.rcmOld.toList ++
    littleEndian 4 a.position.toNat ++ a.siblings.toList.flatMap (·.toList) ++
    a.apkNew.toList ++ littleEndian 8 a.valueNew.toNat ++ a.rcmNew.toList

/-- The bytes of a witness: `ak`, `nk`, then each Action's private inputs. -/
def Witness.encode {N : Nat} (w : Witness N) : List Byte :=
  w.ak.toList ++ w.nk.toList ++ w.actions.toList.flatMap (·.encode)

/-- The number of bits a witness is written as. -/
def witnessBitCount (N : Nat) : Nat := 8 * (64 + 1183 * N)

/-- A witness, as bits: those of its bytes. -/
def witnessBits {N : Nat} (w : Witness N) (i : Nat) : Bool := bitOf w.encode i

end TransactionWithoutSpendAuthority
