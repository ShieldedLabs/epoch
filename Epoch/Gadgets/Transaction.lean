import Epoch.Gadgets.Blake3
import Epoch.Spec.Transaction.Statement

/-!
# The transaction statement's hashes in circuits

The derived values of the transaction statement (`Epoch/Spec/Transaction/Statement.lean`), each a
domain-separated hash by the BLAKE3 keyed hash gadget. A 32-byte value is held as its 8
little-endian 32-bit words, and the 11-byte diversifier as 3 words, the last holding 3 bytes.
-/

namespace Gadgets.Transaction

open Arithmetization Gadgets.Blake3

/-- The key of domain `name`, as constant words. -/
def domainKeyValues (name : String) : Vector (Value 32) 8 :=
  (_root_.Blake3.keyWords (_root_.Transaction.domainKey name)).map fun word =>
    Value.constant 32 word.toNat

/-- `ivk = H_ivk(ak ‖ nk)`. -/
def incomingViewingKey (ak nk : Vector (Value 32) 8) :
    CircuitM (Vector (Value 32) 8) :=
  keyedHash (domainKeyValues "ivk") (ak.toList ++ nk.toList) 64

/-- `apk = H_apk(ivk ‖ d)`. -/
def payingKey (ivk : Vector (Value 32) 8) (diversifier : Vector (Value 32) 3) :
    CircuitM (Vector (Value 32) 8) :=
  keyedHash (domainKeyValues "apk") (ivk.toList ++ diversifier.toList) 43

/-- `cm = H_cm(apk ‖ LE_8(v) ‖ ρ ‖ rcm)`: the value's 8 bytes are its two 32-bit halves. -/
def noteCommitment (apk : Vector (Value 32) 8) (value : Value 64)
    (rho rcm : Vector (Value 32) 8) : CircuitM (Vector (Value 32) 8) :=
  keyedHash (domainKeyValues "cm")
    (apk.toList ++ [value.slice 0 32, value.slice 32 32] ++ rho.toList ++ rcm.toList) 104

/-- `nf = BLAKE3-keyed(nk, cm)`: the commitment hashed with `nk` as the key. -/
def nullifier (nk commitment : Vector (Value 32) 8) :
    CircuitM (Vector (Value 32) 8) :=
  keyedHash nk commitment.toList 32

/-- The keys of the tree's heights `0` to `n - 1`, as constants. -/
def nodeKeys (n : Nat) : Vector (Vector (Value 32) 8) n :=
  Vector.ofFn fun l => domainKeyValues (_root_.Transaction.nodeDomain l)

end Gadgets.Transaction
