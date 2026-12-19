import Epoch.Gadgets.ExpandSeed
import Epoch.Spec.RecoveryJoinSplit
import Epoch.Gadgets.PointEncoding
import Epoch.Gadgets.FixedBase
import Epoch.Gadgets.FieldChecks
import Epoch.Gadgets.Balance
import Epoch.Gadgets.Membership
import Epoch.Gadgets.Poseidon
import Epoch.Gadgets.ScalarMultiplication
import Epoch.Gadgets.CurvePoint
import Epoch.Gadgets.Sinsemilla

/-!
# The Recovery JoinSplit's parts

The circuit programs of the Recovery JoinSplit's relations, each over the chips of its
primitives: the keys of a spending key, a note's commitment, a spent note with its nullifier and
its place in the tree, and a new note.

What depends on the protocol's parameters is in `Tables`: the window tables of the four fixed
points, and the two Sinsemilla hashes as programs.
-/

namespace Gadgets.JoinSplit

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Blake2b
  Gadgets.ExpandSeed Gadgets.PointEncoding Gadgets.FixedBase Gadgets.FieldChecks
  Gadgets.CompleteAddition Gadgets.Membership Gadgets.ScalarMultiplication

/-- What the circuit has of the protocol's parameters: the window tables of the spend
authorization generator, the nullifier generator and the two blinding generators, the hash of
the incoming viewing key, of `ak`'s `x` and `nk`, and the hash of a note's commitment, of its
fields, `rho` and `psi`. -/
structure Tables where
  spend       : Nat → String × (Nat → Nat)
  nullifier   : Nat → String × (Nat → Nat)
  ivkBlinder  : Nat → String × (Nat → Nat)
  noteBlinder : Nat → String × (Nat → Nat)
  ivkHash     : FieldValue → FieldValue → CircuitM PointValue
  noteHash    : List Part → FieldValue → FieldValue → CircuitM PointValue

/-- The window tables of the point `G`, named `name` and the window's number. -/
def windowTables (name : String) (G : Pallas.Point) : Nat → String × (Nat → Nat) :=
  fun w => (name ++ " window " ++ toString w, windowEntry G w)

/-- The circuit's tables for parameters `p`, with the two Sinsemilla hashes given as programs:
the window tables of its four fixed points, made by doubling. -/
def Tables.of (p : RecoveryJoinSplit.Parameters)
    (ivkHash : FieldValue → FieldValue → CircuitM PointValue)
    (noteHash : List Part → FieldValue → FieldValue → CircuitM PointValue) : Tables where
  spend := windowTables "spend authorization" p.spendGenerator
  nullifier := windowTables "nullifier" p.nullifierGenerator
  ivkBlinder := windowTables "incoming viewing key blinder" p.ivkBlinder
  noteBlinder := windowTables "note commitment blinder" p.noteBlinder
  ivkHash := ivkHash
  noteHash := noteHash

/-- The keys of a spending key, as a program holds them. -/
structure KeyValues where
  ak          : PointValue
  nk          : FieldValue
  externalIvk : FieldValue
  internalIvk : FieldValue

/-- The keys of spending key `sk`: `ak`, which is not the point at infinity, `nk`, and the two
incoming viewing keys, neither zero. -/
def keys (T : Tables) (sk : Vector (Value 64) 4) : CircuitM KeyValues :=
  composite "joinsplit keys" do
    let ask ← spendAuthorizingKey sk
    let ak ← fixedMultiply T.spend ask
    assertNonzero ak.y
    let nk ← nullifierKey sk
    let external ← externalRivk sk
    let internal ← internalRivk external ak.x nk
    let hash ← T.ivkHash ak.x nk
    let externalPoint ← completeAdd hash (← fixedMultiply T.ivkBlinder external)
    let internalPoint ← completeAdd hash (← fixedMultiply T.ivkBlinder internal)
    assertNonzero externalPoint.x
    assertNonzero internalPoint.x
    return ⟨ak, nk, externalPoint.x, internalPoint.x⟩

/-- The 72 bytes of a note's address and value, as parts of a message. -/
def noteFields (gd pk : PointValue) (value : Value 64) : List Part :=
  pointParts gd ++ pointParts pk ++ wordParts #v[value]

/-- A note's commitment randomness `rcm`, from its seed, its fields' bytes, `rho` and `psi`:
`ToScalar(PRF^expand(seed, 0x0b, fields ‖ le32 rho ‖ le32 psi))`. -/
def noteRandomness (seed : Vector (Value 64) 4) (fields : List Part) (rho psi : FieldValue) :
    CircuitM FieldValue :=
  expandSeed (wordParts seed) 0x0b (fields ++ fieldParts rho ++ fieldParts psi) >>= toScalar

/-- A note's commitment and its `psi`: the hash of its fields, `rho` and `psi`, blinded by the
randomness derived from its seed. -/
def noteCommitment (T : Tables) (gd pk : PointValue) (value : Value 64)
    (seed : Vector (Value 64) 4) (rho : FieldValue) : CircuitM (PointValue × FieldValue) := do
  let fields := noteFields gd pk value
  let psi ← notePsi seed rho
  let randomness ← noteRandomness seed fields rho psi
  let hash ← T.noteHash fields rho psi
  let commitment ← completeAdd hash (← fixedMultiply T.noteBlinder randomness)
  return (commitment, psi)

/-- A spent note, as a program holds it. -/
structure SpentNote where
  gd       : PointValue
  seed     : Vector (Value 64) 4
  value    : Value 64
  internal : Value 1
  rho      : FieldValue
  position : Vector (Value 1) 32
  siblings : Vector (Vector (Value 32) 8) 32

/-- A spent note's nullifier: its transmission key is `[ivk] gd` for the viewing key of its
kind, its commitment is under the anchor unless its value is zero, and the nullifier is the `x`
of the commitment plus `[Poseidon(nk, rho) + psi]` times the nullifier generator. -/
def spend (T : Tables) (k : KeyValues) (note : SpentNote) (anchor : Vector (Value 32) 8) :
    CircuitM FieldValue :=
  composite "joinsplit input" do
    assertCanonical note.rho
    let ivk ← selectField note.internal k.internalIvk k.externalIvk
    let pk ← scalarMultiply note.gd ivk
    let opened ← noteCommitment T note.gd pk note.value note.seed note.rho
    let scalar ← addFields (← Poseidon.hash k.nk note.rho) opened.2
    let nullifierPoint ← completeAdd opened.1 (← fixedMultiply T.nullifier scalar)
    membership opened.1.x note.rho note.value note.position note.siblings anchor
    return nullifierPoint.x

/-- A new note, as a program holds it. -/
structure MadeNote where
  gd    : PointValue
  pk    : PointValue
  seed  : Vector (Value 64) 4
  value : Value 64

/-- A new note's commitment `x`, with `rho` the nullifier of the note spent beside it: `gd` is
a point of the curve and not the point at infinity, and `pk` a point of the curve or the point
at infinity. -/
def output (T : Tables) (note : MadeNote) (rho : FieldValue) : CircuitM FieldValue :=
  composite "joinsplit output" do
    let _ ← CurvePoint.checkPoint note.gd
    checkPointOrInfinity note.pk
    let opened ← noteCommitment T note.gd note.pk note.value note.seed rho
    return opened.1.x

/-! ## The tables of a parameter set -/

/-- A hash's message parts, as a Sinsemilla message. -/
def partsMessage (parts : List Part) : Sinsemilla.Message :=
  parts.map fun part => ⟨part.width, part.value⟩

/-- The circuit's tables and hashes for parameters `p`: the window tables of its four fixed
points and, for the two Sinsemilla hashes, the position tables of its generators and the start
tables of the two hashes, of 51 and of 109 digits, all made by doubling. -/
def Tables.ofParameters (p : RecoveryJoinSplit.Parameters) : Tables :=
  Tables.of p
    (Sinsemilla.incomingViewingKeyHash
      (Sinsemilla.startTable "sinsemilla incoming viewing key start" p.sinsemilla p.qIvk 51)
      (Sinsemilla.positionTables p.sinsemilla))
    (fun fields rho psi => Sinsemilla.noteCommitmentHash
      (Sinsemilla.startTable "sinsemilla note commitment start" p.sinsemilla p.qNote 109)
      (Sinsemilla.positionTables p.sinsemilla) (partsMessage fields) rho psi)

end Gadgets.JoinSplit
