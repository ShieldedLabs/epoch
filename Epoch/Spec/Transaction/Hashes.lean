import Epoch.Spec.Transaction.Tree

/-!
# The transaction statement's hashes

The keys and note fields the statement of `specs/statements/transaction` derives, on bytes: the
incoming viewing key, a paying key, a note commitment and a nullifier. Each is a BLAKE3
`keyed_hash`, the first three under a domain's key and the nullifier under `nk`.
-/

namespace Transaction

open Blake3

/-- `H_D(m)`: BLAKE3 `keyed_hash` of `m` under the key of domain `name`. -/
def domainHash (name : String) (message : List Byte) : Digest :=
  keyedHash (domainKey name) message

/-- `LE_b(x)`: the `b` little-endian bytes of `x`, for `x < 2 ^ (8 * b)`. -/
def littleEndian (b x : Nat) : List Byte :=
  List.ofFn fun i : Fin b => BitVec.ofNat 8 (x / 256 ^ i.val)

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

end Transaction
