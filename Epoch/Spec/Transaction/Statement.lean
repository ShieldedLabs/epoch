import Epoch.Spec.Transaction.Tree

/-!
# The transaction statement

The transaction statement of `specs/statements/transaction`, on bytes, as it gives them: its
public input and the encoding of it as one byte string, its private witness, and its relation,
for a statement of `N` Actions.

The relation here leaves out spend authority, the signature by `ak` on the sighash (the
specification's section on spend authority). It holds the relations of every other section:
incoming viewing key integrity, and for each Action diversified address integrity, the old and
new note commitments, Merkle path validity, nullifier integrity and the enable flags, and the
value balance across all Actions. So the witness has no signature, and the sighash is a public
input that nothing here constrains.
-/

namespace Transaction

open Blake3

/-- `H_D(m)`: BLAKE3 `keyed_hash` of `m` under the key of domain `name`. -/
def domainHash (name : String) (message : List Byte) : Digest :=
  keyedHash (domainKey name) message

/-- `LE_b(x)`: the `b` little-endian bytes of `x`, for `x < 2 ^ (8 * b)`. -/
def littleEndian (b x : Nat) : List Byte :=
  List.ofFn fun i : Fin b => BitVec.ofNat 8 (x / 256 ^ i.val)

/-- The integer whose little-endian bytes are `bytes`. -/
def ofLittleEndian (bytes : List Byte) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

/-! ## Values -/

/-- The public input of a statement with `N` Actions. -/
structure PublicInput (N : Nat) where
  /-- `sighash`, the transaction digest, which spend authority signs. -/
  sighash        : Digest
  /-- `anchor`, a root of the note commitment tree. -/
  anchor         : Digest
  /-- `vbal`, as its 64-bit two's complement: the integer is `valueBalance.toInt`. -/
  valueBalance   : BitVec 64
  /-- `enS`: spends of non-zero value are enabled. -/
  enableSpends   : Bool
  /-- `enO`: outputs of non-zero value are enabled. -/
  enableOutputs  : Bool
  /-- `nf_i`, for each Action. -/
  nullifiers     : Vector Digest N
  /-- `cm^new_i`, for each Action. -/
  newCommitments : Vector Digest N
  deriving DecidableEq

/-- The private inputs of one Action. -/
structure ActionWitness where
  /-- `d`, the diversifier of the spent note's address. -/
  diversifier : Vector Byte 11
  /-- `v^old`, the spent note's value. -/
  valueOld    : BitVec 64
  /-- `ρ^old`, the spent note's `ρ`: the nullifier of the Action that created it. -/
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

/-- The private witness of a statement with `N` Actions, without the signature. -/
structure Witness (N : Nat) where
  /-- `ak`, the key that owns every spent note. -/
  ak      : Digest
  /-- `nk`, the nullifier deriving key of every spent note. -/
  nk      : Digest
  /-- The private inputs of each Action. -/
  actions : Vector ActionWitness N

/-! ## Public input encoding -/

/-- The 32 bytes of `bytes` from `offset`. -/
def digestAt (bytes : List Byte) (offset : Nat) : Digest :=
  Vector.ofFn fun i => bytes.getD (offset + i.val) 0

/-- The public input a byte string encodes, for a statement with `N` Actions: `sighash`,
`anchor`, `LE_8(vbal mod 2^64)`, `LE_4(enS + 2 enO)`, then `nf_i` and `cm^new_i` for each Action.
None if the string is not `76 + 64 N` bytes, or if a bit of the flags field above `enS` and `enO`
is set: bits 578 to 607 of the string must be zero. -/
def PublicInput.decode? (N : Nat) (bytes : List Byte) : Option (PublicInput N) :=
  let flags := ofLittleEndian ((bytes.drop 72).take 4)
  if bytes.length = 76 + 64 * N ∧ flags < 4 then
    some {
      sighash := digestAt bytes 0
      anchor := digestAt bytes 32
      valueBalance := BitVec.ofNat 64 (ofLittleEndian ((bytes.drop 64).take 8))
      enableSpends := flags.testBit 0
      enableOutputs := flags.testBit 1
      nullifiers := Vector.ofFn fun i => digestAt bytes (76 + 64 * i.val)
      newCommitments := Vector.ofFn fun i => digestAt bytes (108 + 64 * i.val) }
  else none

/-- The byte string encoding public input `x`: `sighash`, `anchor`, `LE_8(vbal mod 2^64)`,
`LE_4(enS + 2 enO)`, then `nf_i` and `cm^new_i` for each Action. -/
def PublicInput.encode {N : Nat} (x : PublicInput N) : List Byte :=
  x.sighash.toList ++ x.anchor.toList ++ littleEndian 8 x.valueBalance.toNat ++
    littleEndian 4 (x.enableSpends.toNat + 2 * x.enableOutputs.toNat) ++
    (List.finRange N).flatMap fun i => x.nullifiers[i].toList ++ x.newCommitments[i].toList

/-! ## Derived values -/

/-- `ivk = H_ivk(ak ‖ nk)`. -/
def incomingViewingKey (ak nk : Digest) : Digest :=
  domainHash "ivk" (ak.toList ++ nk.toList)

/-- `apk = H_apk(ivk ‖ d)`. -/
def payingKey (ivk : Digest) (diversifier : Vector Byte 11) : Digest :=
  domainHash "apk" (ivk.toList ++ diversifier.toList)

/-- `cm = H_cm(apk ‖ LE_8(v) ‖ ρ ‖ rcm)`. -/
def noteCommitment (apk : Digest) (value : BitVec 64) (rho rcm : Digest) : Digest :=
  domainHash "cm" (apk.toList ++ littleEndian 8 value.toNat ++ rho.toList ++ rcm.toList)

/-- `nf = BLAKE3-keyed(nk, cm)`: the commitment hashed with `nk` as the BLAKE3 key. -/
def nullifier (nk commitment : Digest) : Digest :=
  keyedHash nk commitment.toList

/-! ## The relation -/

/-- The relations of Action `i`, with incoming viewing key `ivk`: its spent note's paying key
and commitment, Merkle path validity, nullifier integrity, the new note's commitment, and the
enable flags. -/
def ActionHolds {N : Nat} (x : PublicInput N) (ivk nk : Digest) (i : Fin N)
    (a : ActionWitness) : Prop :=
  let commitmentOld := noteCommitment (payingKey ivk a.diversifier) a.valueOld a.rhoOld a.rcmOld
  (a.valueOld = 0 ∨
    merkleRoot commitmentOld a.position.toNat a.siblings.toList = x.anchor) ∧
  nullifier nk commitmentOld = x.nullifiers[i] ∧
  noteCommitment a.apkNew a.valueNew x.nullifiers[i] a.rcmNew = x.newCommitments[i] ∧
  (a.valueOld = 0 ∨ x.enableSpends = true) ∧
  (a.valueNew = 0 ∨ x.enableOutputs = true)

instance {N : Nat} (x : PublicInput N) (ivk nk : Digest) (i : Fin N)
    (a : ActionWitness) : Decidable (ActionHolds x ivk nk i a) := by
  unfold ActionHolds; infer_instance

/-- The value balance: over the integers, the spent notes' values less the new notes' values are
`vbal`. -/
def ValueBalanceHolds {N : Nat} (x : PublicInput N) (w : Witness N) : Prop :=
  ((w.actions.toList.map (·.valueOld.toNat)).sum : Int) -
    ((w.actions.toList.map (·.valueNew.toNat)).sum : Int) = x.valueBalance.toInt

instance {N : Nat} (x : PublicInput N) (w : Witness N) : Decidable (ValueBalanceHolds x w) := by
  unfold ValueBalanceHolds; infer_instance

/-- The relation of the statement with `N` Actions, without spend authority: every Action's
relations hold, with `ivk` derived from `ak` and `nk`, and the values balance. -/
def RelationWithoutSpendAuthority (N : Nat) (x : PublicInput N) (w : Witness N) : Prop :=
  (∀ i : Fin N, ActionHolds x (incomingViewingKey w.ak w.nk) w.nk i w.actions[i]) ∧
    ValueBalanceHolds x w

instance (N : Nat) (x : PublicInput N) (w : Witness N) :
    Decidable (RelationWithoutSpendAuthority N x w) := by
  unfold RelationWithoutSpendAuthority; infer_instance

end Transaction
