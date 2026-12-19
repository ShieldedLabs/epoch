import Epoch.Gadgets.Blake2b
import Epoch.Gadgets.WideReduce
import Epoch.Gadgets.FieldValue
import Epoch.Spec.RecoveryJoinSplit

/-!
# `PRF^expand`, `ToScalar` and `ToBase` in circuits

The Recovery JoinSplit derives its keys and each note's `psi` and commitment randomness as
`ToScalar` or `ToBase` of `PRF^expand`: BLAKE2b-512, personalized `Zcash_ExpandSeed`, of a
32-byte seed, a tag byte and data, with the 512-bit digest reduced modulo the order of the
curve's group or the base field's prime. Here are those as circuit programs: the hash is one
call of the compression chip per block, the reduction one call of the wide reduction chip, and
each derivation of the JoinSplit is a program of its own.

Bytes are held as the hash holds them (`Epoch/Gadgets/Blake2b.lean`): a 32-byte seed is 4 words
of 64 bits, little-endian; the 32 little-endian bytes of a field value are its limbs, with a
zero bit above the 63 of the last. So every message here is linear wiring of its inputs.
-/

namespace Gadgets.ExpandSeed

open Arithmetization Gadgets.Blake2b Gadgets.FieldProduct Gadgets.WideReduce

/-! ## Reducing a digest -/

/-- The 512-bit number of `words`, least significant first, reduced modulo `m`: one call of the
wide reduction chip for `m`, named `name`, with the remainder, the quotient and every residue a
private input that a hint computes. The quotient and the remainder are of the chip's equation:
of `low + c₁ middle + c₂ high`, the number's parts of 192 bits with `c₁` and `c₂` the powers
`2^192` and `2^384` modulo `m`. Returns the remainder. -/
def reduceWide (name : String) (m : Nat) (words : Vector (Value 64) 8) : CircuitM FieldValue := do
  let low := [words[0].term, words[1].term, words[2].term]
  let middle := [words[3].term, words[4].term, words[5].term]
  let high := [words[6].term, words[7].term]
  let products := [low, (FieldValue.constant 1).hintArgument,
    middle, (FieldValue.constant (2 ^ 192 % m)).hintArgument,
    high, (FieldValue.constant (2 ^ 384 % m)).hintArgument]
  let q ← hintedLimbs (.sumProductsQuotient m) products
  let r ← hintedLimbs (.sumProductsRemainder m) products
  let residues ← hintedValues (((WideReduce.inputSegments m).drop 8).drop 4)
    (residueSources [low, middle, high, q.hintArgument, r.hintArgument])
  let inputs : Arithmetization.Values (WideReduce.inputSegments m) :=
    (#v[words[0]], #v[words[1]], #v[words[2]], #v[words[3]], #v[words[4]], #v[words[5]],
      #v[words[6]], #v[words[7]], q.low, q.top, r.low, r.top, residues)
  let _ ← callTyped (reduce name m) inputs
  return r

/-- `ToScalar`: the 512-bit number of `words` modulo the order of the curve's group. -/
def toScalar (words : Vector (Value 64) 8) : CircuitM FieldValue :=
  reduceWide "wide reduction to scalar" Pallas.scalarModulus words

/-- `ToBase`: the 512-bit number of `words` modulo the base field's prime. -/
def toBase (words : Vector (Value 64) 8) : CircuitM FieldValue :=
  reduceWide "wide reduction to base" prime words

/-! ## `PRF^expand` -/

/-- The personalization of `PRF^expand`. -/
def personal : Vector _root_.Blake2b.Byte 16 :=
  ⟨(RecoveryJoinSplit.utf8 "Zcash_ExpandSeed").toArray, by decide⟩

/-- `PRF^expand` of `seed`, which is 32 bytes, the byte `tag` and `data`: the 8 words of the
digest. One compression if `data` is at most 95 bytes, and two if it is at most 223. -/
def expandSeed (seed : List Part) (tag : Nat) (data : List Part := []) :
    CircuitM (Vector (Value 64) 8) :=
  hash512 personal (seed ++ bytePart tag :: data)

/-- The 32 little-endian bytes of a field value, as parts of a message: its limbs, and a zero
bit above them. -/
def fieldParts (x : FieldValue) : List Part :=
  [Part.of x.low[0], Part.of x.low[1], Part.of x.low[2], Part.of x.top[0],
    Part.of (Value.constant 1 0)]

/-! ## The derivations of the Recovery JoinSplit -/

/-- The spend authorizing key `ask` of spending key `sk`: `ToScalar(PRF^expand(sk, 0x06))`. -/
def spendAuthorizingKey (sk : Vector (Value 64) 4) : CircuitM FieldValue :=
  expandSeed (wordParts sk) 0x06 >>= toScalar

/-- The nullifier key `nk` of spending key `sk`: `ToBase(PRF^expand(sk, 0x07))`. -/
def nullifierKey (sk : Vector (Value 64) 4) : CircuitM FieldValue :=
  expandSeed (wordParts sk) 0x07 >>= toBase

/-- The external `rivk` of spending key `sk`: `ToScalar(PRF^expand(sk, 0x08))`. -/
def externalRivk (sk : Vector (Value 64) 4) : CircuitM FieldValue :=
  expandSeed (wordParts sk) 0x08 >>= toScalar

/-- The internal `rivk`, from the external one, the `x` of `ak` and `nk`:
`ToScalar(PRF^expand(le32 rivk, 0x83, le32 ak ‖ le32 nk))`. -/
def internalRivk (rivk ak nk : FieldValue) : CircuitM FieldValue :=
  expandSeed (fieldParts rivk) 0x83 (fieldParts ak ++ fieldParts nk) >>= toScalar

/-- A note's `psi`, from its seed and `rho`: `ToBase(PRF^expand(seed, 0x09, le32 rho))`. -/
def notePsi (seed : Vector (Value 64) 4) (rho : FieldValue) : CircuitM FieldValue :=
  expandSeed (wordParts seed) 0x09 (fieldParts rho) >>= toBase

/-- A note's commitment randomness `rcm`, from its seed, the 72 bytes of its fields, `rho` and
`psi`: `ToScalar(PRF^expand(seed, 0x0b, fields ‖ le32 rho ‖ le32 psi))`. The message is 169
bytes: two compressions. -/
def noteCommitmentRandomness (seed : Vector (Value 64) 4) (fields : Vector (Value 64) 9)
    (rho psi : FieldValue) : CircuitM FieldValue :=
  expandSeed (wordParts seed) 0x0b (wordParts fields ++ fieldParts rho ++ fieldParts psi) >>=
    toScalar

end Gadgets.ExpandSeed
