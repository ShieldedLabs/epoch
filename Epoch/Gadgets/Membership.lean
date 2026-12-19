import Epoch.Gadgets.Blake3
import Epoch.Gadgets.FieldValue
import Epoch.Gadgets.MembershipKeys
import Epoch.Gadgets.ValueChecks

/-!
# Membership in the recovery tree

A spent note of non-zero value is in the tree under the anchor: the root above its leaf, with
the 32 siblings on the way up, is the anchor (`membership`). The leaf is the hash of the note
commitment's `x` and the note's `rho`, and each node the hash of its two children, all BLAKE3
`derive_key` of one 64-byte block, so each hash is one call of the compression chip, from the
constant key of its context (`Epoch/Gadgets/MembershipKeys.lean`).

A 32-byte value is 8 words of 32 bits, each the little-endian word of 4 bytes, in order: the
words `Blake3.digest` reads, and the compression chip's own.

The anchor check is a chip of its own, with one call: the root may differ from the anchor only
where the value is zero.
-/

namespace Gadgets.Membership

open Arithmetization Arithmetization.Builder Gadgets.Blake3 Gadgets.FieldProduct

/-! ## The anchor check

The inputs are `value` (64 bits) and `root_xor_anchor` (8 words: the root XOR the anchor). With
`nz(v)` the OR of the bits of `v`, the chip asserts `nz(value) · root_xor_anchor = 0`. -/

/-- The anchor check chip's builder program. -/
def anchorCheckProgram : BuilderM Unit := do
  let value ← input "value" 64
  let rootXorAnchor ← inputs "root_xor_anchor" 8 32
  let nonZero ← ValueChecks.isNonZero 6 value
  let mask ← broadcast nonZero 32
  let _ ← Vector.ofFnM fun k : Fin 8 => assertAndZero mask rootXorAnchor[k]
  return ()

/-- The anchor check chip. It is irreducible, so that elaboration never evaluates it;
`anchorCheckChip_eq` unfolds it. -/
@[irreducible] def anchorCheckChip : Chip := build anchorCheckProgram

theorem anchorCheckChip_eq : anchorCheckChip = build anchorCheckProgram := by
  unfold anchorCheckChip; rfl

/-- The value. -/
def valueId : Nat := anchorCheckChip.input "value"
/-- Word `k` of the root XOR the anchor. -/
def rootXorAnchorId (k : Fin 8) : Nat :=
  anchorCheckChip.input ("root_xor_anchor" ++ "_" ++ toString k.val)

/-- The chip's interface: the value and the root XOR the anchor, and no output. -/
def anchorCheckInterface : Interface where
  inputs := [⟨64, 1, #v[valueId]⟩, ⟨32, 8, Vector.ofFn rootXorAnchorId⟩]
  outputs := []

/-- Every check of the anchor check chip: one kernel check, which builds the chip once. -/
theorem anchorCheckChecks : ChipChecks anchorCheckInterface anchorCheckChip := by decide +kernel

/-- The anchor check chip, with its interface. -/
def anchorCheck : TypedChip where
  name := "anchor check"
  chip := anchorCheckChip
  interface := anchorCheckInterface
  sound := anchorCheckChecks.sound

/-- Asserts that `root` is `anchor` unless `value` is zero: one call of the anchor check
chip. -/
def assertAnchor (value : Value 64) (root anchor : Vector (Value 32) 8) : CircuitM Unit := do
  let _ ← callTyped anchorCheck
    (#v[value], Vector.ofFn fun k : Fin 8 => root[k].xor anchor[k], ())
  return ()

/-! ## The tree's hashes -/

/-- The flags of a tree hash's one block: key material, the chunk's first and last block, and
the root output. -/
def materialFlags : _root_.Blake3.Word :=
  _root_.Blake3.DERIVE_KEY_MATERIAL ||| _root_.Blake3.CHUNK_START ||| _root_.Blake3.CHUNK_END |||
    _root_.Blake3.ROOT

/-- The 8 words of the 32 little-endian bytes of a field value: its limbs in halves, with bit
255 zero. -/
def fieldWords (x : FieldValue) : Vector (Value 32) 8 :=
  #v[x.low[0].slice 0 32, x.low[0].slice 32 32, x.low[1].slice 0 32, x.low[1].slice 32 32,
     x.low[2].slice 0 32, x.low[2].slice 32 32, x.top[0].slice 0 32,
     (x.top[0].slice 32 31).slice 0 32]

/-- BLAKE3 `derive_key` of the 64 bytes of `left` then `right`, or of `right` then `left` if
`swap` is 1, under the context whose key is `key`: one compression. -/
def treeHash (key : Vector _root_.Blake3.Word 8) (left right : Vector (Value 32) 8)
    (swap : Value 1) : CircuitM (Vector (Value 32) 8) :=
  compress (key.map fun word => Value.constant 32 word.toNat)
    (Vector.ofFn fun j : Fin 16 => if h : j.val < 8 then left[j.val] else right[j.val - 8])
    (Value.constant 32 64) (Value.constant 32 materialFlags.toNat) (.wide swap)

/-- **Membership**, a composite chip: the note whose commitment has `x` `cmx`, with `rho`, is in
the tree under `anchor` at `position`, with `siblings` on the way up from the leaf, unless
`value` is zero. `cmx` and `rho` are below the base field's modulus. `position` is the
position's 32 bits, least significant first: bit `i` set means that sibling `i` is the left
child. It is 33 calls of the compression chip and one of the anchor check chip. -/
def membership (cmx rho : FieldValue) (value : Value 64) (position : Vector (Value 1) 32)
    (siblings : Vector (Vector (Value 32) 8) 32) (anchor : Vector (Value 32) 8) :
    CircuitM Unit :=
  composite "membership" do
    let leaf ← treeHash leafKey (fieldWords cmx) (fieldWords rho) (Value.constant 1 0)
    let root ← (List.finRange 32).foldlM (fun node level =>
      treeHash parentKeys[level] node siblings[level] position[level]) leaf
    assertAnchor value root anchor

end Gadgets.Membership
