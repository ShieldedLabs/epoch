import Epoch.Spec.Pallas
import Epoch.Spec.Poseidon
import Epoch.Spec.Blake2b
import Epoch.Spec.Blake3

/-!
# The Recovery JoinSplit statement

What a Recovery JoinSplit proves, for the spending-key branch: two notes are spent and two are
made. The statement is public and the transfer is private; `opens` is the relation between
them. It says that the keys come from the spending key, that each spent note's address and
commitment come from those keys, that its nullifier is the public one, that a note of non-zero
value is in the tree under the public anchor, that each new note's commitment is the public
one, with the spent note's nullifier as its `rho`, and that the values balance.

Points are affine with complete addition, hashes are on bytes and bits as the protocol gives
them, and nothing here is circuit code: no hints, tables or arithmetic schedules. The only
parameters are the protocol's public points (`Parameters`).

The signature hash is part of the public encoding and nothing here constrains it: the proof's
transcript binds it. Consensus rules, such as that a nullifier is new, are separate.
-/

namespace RecoveryJoinSplit

open Pallas

abbrev Byte := BitVec 8

/-- A 32-byte value: a hash output, or a node of the tree. -/
abbrev Digest := Vector Byte 32

/-! ## Encodings -/

/-- The `b` little-endian bytes of `x`. -/
def littleEndian (b x : Nat) : Vector Byte b := Vector.ofFn fun i => BitVec.ofNat 8 (x / 256 ^ i.val)

/-- The integer whose little-endian bytes are `bytes`. -/
def ofLittleEndian (bytes : List Byte) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

/-- The UTF-8 bytes of `s`. -/
def utf8 (s : String) : List Byte :=
  s.toList.flatMap fun c => (String.utf8EncodeChar c).map UInt8.toBitVec

/-- The `width` bits of `n`, least significant first. -/
def bits (n width : Nat) : List Bool := (List.range width).map n.testBit

/-- A scalar: a number modulo the order of the curve's group. -/
def scalar (n : Nat) : Nat := n % scalarModulus

/-- A point's `x`, and zero for the point at infinity. -/
def extract : Point → Base
  | .identity => field 0
  | .affine x _ => x

/-- A point's 32 bytes: its `x`, with the parity of its `y` as bit 255; zero for the point at
infinity. -/
def encode : Point → Vector Byte 32
  | .identity => littleEndian 32 0
  | .affine x y => littleEndian 32 (x.val + 2 ^ 255 * (y.val % 2))

/-! ## Hashes -/

/-- The protocol's public points: the generators of the spend authorization key and of the
nullifier, the blinding generators of the incoming viewing key and of the note commitment, the
points the two Sinsemilla hashes start from, and Sinsemilla's generators. -/
structure Parameters where
  spendGenerator     : Point
  nullifierGenerator : Point
  ivkBlinder         : Point
  noteBlinder        : Point
  qIvk               : Point
  qNote              : Point
  sinsemilla         : Nat → Point

/-- The digit of up to 10 bits, least significant first. -/
def digit (chunk : List Bool) : Nat := chunk.foldr (fun b n => b.toNat + 2 * n) 0

/-- A message's 10-bit digits, in order; a short last digit is zero-extended. -/
def digits (message : List Bool) : List Nat :=
  (List.range ((message.length + 9) / 10)).map fun i => digit ((message.drop (10 * i)).take 10)

/-- The point a Sinsemilla hash of `message` reaches from `initial`, with complete addition. -/
def sinsemillaHash (p : Parameters) (initial : Point) (message : List Bool) : Point :=
  sinsemillaPoint p.sinsemilla initial (digits message)

/-- `PRF^expand`: the 512-bit number that BLAKE2b-512, personalized `Zcash_ExpandSeed`, gives
for `seed`, a tag byte and `data`. -/
def expandSeed (seed : Vector Byte 32) (tag : Byte) (data : List Byte := []) : Nat :=
  ofLittleEndian (Blake2b.hash512 ⟨(utf8 "Zcash_ExpandSeed").toArray, by decide⟩
    (seed.toList ++ tag :: data)).toList

/-- A leaf of the tree: the hash of a note's commitment `x` and its `rho`. -/
def leafHash (cmx rho : Base) : Digest :=
  Blake3.deriveKey (utf8 "Zcash Ironwood recovery leaf v1")
    ((littleEndian 32 cmx.val).toList ++ (littleEndian 32 rho.val).toList)

/-- A node of the tree at `level` above its two children. -/
def parentHash (level : Nat) (left right : Digest) : Digest :=
  Blake3.deriveKey (utf8 ("Zcash Ironwood recovery interior node v1, level " ++ toString level))
    (left.toList ++ right.toList)

/-- The root above the leaf of `cmx` and `rho` at position `position`, with the 32 siblings on
the way up: at each level the node is the right child where the position's bit is 1. -/
def membershipRoot (cmx rho : Base) (position : BitVec 32) (siblings : Fin 32 → Digest) :
    Digest :=
  (List.finRange 32).foldl (fun node i =>
    if position.getLsbD i.val then parentHash i.val (siblings i) node
    else parentHash i.val node (siblings i)) (leafHash cmx rho)

/-! ## Keys -/

/-- The keys of a spending key. -/
structure Keys where
  authorizationPoint : Point
  nk                 : Base
  externalIvk        : Base
  internalIvk        : Base

/-- The keys of spending key `sk`: the spend authorization point `ak`, the nullifier key `nk`,
and the external and internal incoming viewing keys. -/
def keys (p : Parameters) (sk : Vector Byte 32) : Keys :=
  let ak := p.spendGenerator.multiple (scalar (expandSeed sk 0x06))
  let nk := field (expandSeed sk 0x07)
  let external := scalar (expandSeed sk 0x08)
  let internal := scalar (expandSeed (littleEndian 32 external) 0x83
    ((littleEndian 32 (extract ak).val).toList ++ (littleEndian 32 nk.val).toList))
  let h := sinsemillaHash p p.qIvk (bits (extract ak).val 255 ++ bits nk.val 255)
  let ivk := fun r => extract (h.add (p.ivkBlinder.multiple r))
  ⟨ak, nk, ivk external, ivk internal⟩

/-- The keys are usable: `ak` is not the point at infinity and neither viewing key is zero. -/
def Keys.valid (k : Keys) : Prop :=
  k.authorizationPoint ≠ .identity ∧ k.externalIvk.val ≠ 0 ∧ k.internalIvk.val ≠ 0

/-! ## Notes -/

/-- What opens a note: its address's diversified base `gd`, its seed and its value. -/
structure Opening where
  gd    : Point
  seed  : Vector Byte 32
  value : BitVec 64

/-- A spent note: its opening, whether its address is internal, and its `rho`. -/
structure InputNote extends Opening where
  internal : Bool
  rho      : Base

/-- A spent note with its place in the tree. -/
structure Input extends InputNote where
  position : BitVec 32
  siblings : Fin 32 → Digest

/-- A new note: its opening and its address's transmission key `pk`. -/
structure Output extends Opening where
  pk : Point

/-- The private transfer. -/
structure Transfer where
  spendingKey : Vector Byte 32
  inputs      : Fin 2 → Input
  outputs     : Fin 2 → Output

/-- The public statement. -/
structure Statement where
  anchor      : Digest
  nullifier   : Fin 2 → Base
  commitmentX : Fin 2 → Base
  /-- The net value leaving the notes, as its 64-bit two's complement. -/
  net         : BitVec 64
  sigHash     : Digest

/-- The statement's 200 bytes. -/
def Statement.encode (s : Statement) : List Byte :=
  s.anchor.toList ++ (littleEndian 32 (s.nullifier 0).val).toList ++
    (littleEndian 32 (s.nullifier 1).val).toList ++
    (littleEndian 32 (s.commitmentX 0).val).toList ++
    (littleEndian 32 (s.commitmentX 1).val).toList ++ (littleEndian 8 s.net.toNat).toList ++
    s.sigHash.toList

/-- The bytes of a note's address and value: `gd`, `pk` and the value. -/
def noteFields (o : Opening) (pk : Point) : List Byte :=
  (encode o.gd).toList ++ (encode pk).toList ++ (littleEndian 8 o.value.toNat).toList

/-- A note's `psi`, from its seed and `rho`. -/
def notePsi (o : Opening) (rho : Base) : Base :=
  field (expandSeed o.seed 0x09 (littleEndian 32 rho.val).toList)

/-- The bits a note's commitment hashes: its fields, `rho` and `psi`. -/
def noteBits (o : Opening) (pk : Point) (rho : Base) : List Bool :=
  bits (ofLittleEndian (noteFields o pk)) 576 ++ bits rho.val 255 ++
    bits (notePsi o rho).val 255

/-- A note's commitment and its `psi`: the Sinsemilla hash of its bits, blinded by a randomness
derived from its seed, its fields, `rho` and `psi`. -/
def openNote (p : Parameters) (o : Opening) (pk : Point) (rho : Base) : Point × Base :=
  let psi := notePsi o rho
  let rcm := scalar (expandSeed o.seed 0x0b
    (noteFields o pk ++ (littleEndian 32 rho.val).toList ++ (littleEndian 32 psi.val).toList))
  ((sinsemillaHash p p.qNote (noteBits o pk rho)).add (p.noteBlinder.multiple rcm), psi)

/-- A spent note's commitment `x` and nullifier. -/
structure OpenedInput where
  cmx : Base
  nf  : Base

/-- The viewing key a spent note's address is under. -/
def Keys.ivk (k : Keys) (i : InputNote) : Base :=
  if i.internal then k.internalIvk else k.externalIvk

/-- A spent note, opened under keys `k`: its transmission key is `[ivk] gd`, and its nullifier
is the `x` of its commitment plus `[Poseidon(nk, rho) + psi]` times the nullifier generator. -/
def openInput (p : Parameters) (k : Keys) (i : InputNote) : OpenedInput :=
  let opened := openNote p i.toOpening (i.gd.multiple (scalar (k.ivk i).val)) i.rho
  let t := Poseidon.hash k.nk i.rho + opened.2
  ⟨extract opened.1, extract (opened.1.add (p.nullifierGenerator.multiple (scalar t.val)))⟩

/-- A new note's commitment `x`. -/
def outputCommitment (p : Parameters) (o : Output) (rho : Base) : Base :=
  extract (openNote p o.toOpening o.pk rho).1

/-- An opening's `gd` is a point of the curve, not the point at infinity. -/
def Opening.valid (o : Opening) : Prop := o.gd.onCurve ∧ o.gd ≠ .identity

/-- The values balance: what is spent is what is made plus the net value. -/
def Transfer.balanced (t : Transfer) (net : BitVec 64) : Prop :=
  ((t.inputs 0).value.toNat : Int) + (t.inputs 1).value.toNat =
    ((t.outputs 0).value.toNat : Int) + (t.outputs 1).value.toNat + net.toInt

/-- The rules of a transfer. A note of zero value need not be in the tree; each new note's
`rho` is the nullifier of the spent note beside it. -/
def transferRules (p : Parameters) (s : Statement) (t : Transfer) : Prop :=
  let k := keys p t.spendingKey
  k.valid ∧ t.balanced s.net ∧ ∀ j : Fin 2,
    let input := t.inputs j
    let output := t.outputs j
    let opened := openInput p k input.toInputNote
    input.toOpening.valid ∧ output.toOpening.valid ∧ output.pk.onCurve ∧
    s.nullifier j = opened.nf ∧
    (input.value = 0 ∨
      membershipRoot opened.cmx input.rho input.position input.siblings = s.anchor) ∧
    s.commitmentX j = outputCommitment p output opened.nf

/-! ## Sinsemilla, step by step

The formulas above give each hash's value with complete addition. The protocol evaluates a
Sinsemilla hash by incomplete additions, and a hash is defined only where each of them is: the
two points added have different `x`, and neither is the point at infinity.
-/

namespace Sequential

/-- Two points have different `x`, and neither is the point at infinity. -/
def distinctX : Point → Point → Bool
  | .affine x _, .affine y _ => x != y
  | _, _ => false

/-- The point reached from `a` over digits, if both additions of every digit are defined. -/
def chain (p : Parameters) (a : Point) : List Nat → Option Point
  | [] => some a
  | d :: ds =>
    let b := p.sinsemilla d
    let u := a.add b
    if distinctX a b && distinctX u a then chain p (u.add a) ds else none

/-- The Sinsemilla hash of `message` from `a`, if it is defined. -/
def hash (p : Parameters) (a : Point) (message : List Bool) : Option Point :=
  chain p a (digits message)

/-- Every Sinsemilla hash of the transfer is defined: the viewing key's, and each note's. -/
def defined (p : Parameters) (s : Statement) (t : Transfer) : Prop :=
  let k := keys p t.spendingKey
  (hash p p.qIvk (bits (extract k.authorizationPoint).val 255 ++ bits k.nk.val 255)).isSome ∧
  ∀ j : Fin 2,
    let i := t.inputs j
    let o := t.outputs j
    (hash p p.qNote (noteBits i.toOpening (i.gd.multiple (scalar (k.ivk i.toInputNote).val))
      i.rho)).isSome ∧
    (hash p p.qNote (noteBits o.toOpening o.pk (s.nullifier j))).isSome

end Sequential

/-- **The Recovery JoinSplit relation**: the transfer follows the rules, and every Sinsemilla
hash in it is defined. -/
def opens (p : Parameters) (s : Statement) (t : Transfer) : Prop :=
  transferRules p s t ∧ Sequential.defined p s t

/-- The public statement admits a private transfer. -/
def valid (p : Parameters) (s : Statement) : Prop := ∃ t, opens p s t

end RecoveryJoinSplit
