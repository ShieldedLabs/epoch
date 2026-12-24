import Epoch.Arithmetization.Compile
import Epoch.Gadgets.BlincsWots

/-!
# Volatile Option 3 + Design X BLINCS signature verifier circuit

Implements a complete, zero-division, `binius64`-optimized verifier circuit for strictly Volatile
(`has_e_hi = 0`, `H ≤ 40`) BLINCS Option 3 + SME2-Contiguous Design X signatures inside Epoch's
`CircuitM` DSL:

- **Sparse zero-word `BLAKE3f` chips** (`Epoch/Gadgets/BlincsCompression.lean`): skips 75% of
  message additions on 16-byte inputs (`278 / 515` calls), 50% on 32-byte inputs (`166 / 515`
  calls), 25% on 48-byte inputs, constant-folds `H_VK` (`IV`, `"BLINCS-VK-v1"`, `shape4`), and
  materializes only the active 16-byte / 24-byte output words.
- **Zero-AND byte-aligned `Parse(X)` and Design X tweaks**: extracts eleven 12-bit FORS leaf
  indices `x[0..10]` and the `H`-bit hypertree slot `J` with zero AND rows.
- **Exact 89-call pooled `WOTS-MT`** (`Epoch/Gadgets/BlincsWots.lean`): 0-AND 1-hot CNS unranking
  plus a 64-element 11-stage Beneš permutation network executes the theoretical minimum `515`
  compressions on canonical Volatile `[10, 10, 14]` for single-block messages (`≤ 64 B` framed,
  such as a 32-byte Epoch `sighash`), and `516` compressions for two-block framed messages
  (`65..128 B`, such as the canonical `volatile_10_10_14_canon` KAT).

Note: Strictly Volatile-side only (`has_e_hi = false`, `H ≤ 40`); no on-disk persistence WAL state.
-/

namespace Circuits.BlincsVerify

open Arithmetization Gadgets.Blincs

/-! ## Volatile Option 3 shape configuration -/

/-- A validated Volatile Option 3 hypertree geometry (`has_e_hi = false`, `H ≤ 40`). -/
structure VolatileShape where
  /-- Human-readable profile name. -/
  name : String
  /-- Packed 32-bit little-endian `shape4` header word. -/
  shape4 : Nat
  /-- Hypertree layer heights `[h_0, ..., h_{d-1}]` (`1 ≤ d ≤ 4`, `8 ≤ sum ≤ 40`). -/
  heights : List Nat
  /-- Total hypertree height `H = sum heights`. -/
  totalHeight : Nat
  /-- Proof that `totalHeight ≤ 40` (Volatile `hi6 = 0` domain). -/
  hTotal : totalHeight ≤ 40 := by decide

/-- Canonical Volatile `[10, 10, 14]` (`shape4 = 0x08038A2A`, `H = 34`, `5,972 B` wire signature,
`515` compressions on `≤ 64 B` framed messages). -/
def volatile10_10_14 : VolatileShape :=
  { name := "volatile-10-10-14", shape4 := 0x08038A2A, heights := [10, 10, 14], totalHeight := 34 }

/-- Compact Volatile `[4, 4]` (`shape4 = 0x08000411`, `H = 8`, `4,532 B` wire signature,
`379` compressions on `≤ 64 B` framed messages). -/
def volatile4_4 : VolatileShape :=
  { name := "volatile-4-4", shape4 := 0x08000411, heights := [4, 4], totalHeight := 8 }

/-- Circuit configuration: Volatile shape and fixed byte length of `ctxFrame = [0x00, |ctx|] || ctx || msg`
(`1 ≤ framedBytes ≤ 128`, covering both single-block Epoch `sighash` and two-block KATs). -/
structure Config where
  /-- Volatile Option 3 hypertree geometry. -/
  shape : VolatileShape
  /-- Exact byte length of `ctxFrame` (`1 ≤ framedBytes ≤ 128`). -/
  framedBytes : Nat
  /-- Proof `1 ≤ framedBytes`. -/
  hPos : 1 ≤ framedBytes := by decide
  /-- Proof `framedBytes ≤ 128`. -/
  hMax : framedBytes ≤ 128 := by decide

/-- Number of 64-bit public words holding `ctxFrame` (rounded up to 8-byte words). -/
def Config.msgPubWords (cfg : Config) : Nat := (cfg.framedBytes + 7) / 8

/-- Total number of 64-bit public words: 3 words for the 24-byte `VK`, followed by `msgPubWords`
words for `ctxFrame`. -/
def Config.publicWordCount (cfg : Config) : Nat := 3 + cfg.msgPubWords

/-! ## Helper wiring routines -/

/-- Stores an 8-word (`32`-byte) chip output consecutively in the caller's own frame. -/
def ownVec8 (v : Vector (Value 32) 8) : CircuitM (Vector (Value 32) 8) := do
  align true false
  Vector.ofFnM fun i : Fin 8 => own v[i]

/-- Concatenates two 16-byte nodes into an 8-word (`32`-byte) block at zero AND gates. -/
def pack2Nodes (a b : Vector (Value 32) 4) : Vector (Value 32) 8 :=
  #v[a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]

/-- Concatenates three 16-byte nodes into a 12-word (`48`-byte) block at zero AND gates. -/
def pack3Nodes (a b c : Vector (Value 32) 4) : Vector (Value 32) 12 :=
  #v[a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3]]

/-- Concatenates two 32-byte vectors into a 16-word (`64`-byte) block at zero AND gates. -/
def pack2Vec8 (a b : Vector (Value 32) 8) : Vector (Value 32) 16 :=
  #v[a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7],
     b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]

/-- Extracts the `k`-th little-endian 32-bit word from a vector of 64-bit public words, or
constant zero if past the end. -/
def pubWord32 {n : Nat} (pub : Vector (Value 64) n) (k : Nat) : Value 32 :=
  if h : k / 2 < n then
    if k % 2 == 0 then pub[k / 2].slice 0 32 else pub[k / 2].slice 32 32
  else Value.constant 32 0

/-- 4-call `Fold11` (`4 + 4 + 3 -> 3 -> 1`): folds 11 FORS tree roots into a 16-byte root. -/
def fold11 (pubKey : Vector (Value 32) 8) (j : Value 40)
    (roots : Vector (Vector (Value 32) 4) 11) : CircuitM (Vector (Value 32) 4) := do
  let g0 ← call chip64Out16
    (pubKey, pack4Nodes roots[0] roots[1] roots[2] roots[3], tweakForsFold j 0)
  let g0 ← ownNode g0
  let g1 ← call chip64Out16
    (pubKey, pack4Nodes roots[4] roots[5] roots[6] roots[7], tweakForsFold j 1)
  let g1 ← ownNode g1
  let g2 ← call chip48Out16
    (pubKey, pack3Nodes roots[8] roots[9] roots[10], tweakForsFold j 2)
  let g2 ← ownNode g2
  let top ← call chip48Out16 (pubKey, pack3Nodes g0 g1 g2, tweakForsFold j 3)
  ownNode top

/-- Verifies one hypertree layer `l` of height `hl` (`bitOffset + hl ≤ 40`): runs pooled 89-call
`wotsVerifyLayer`, then walks `hl` binary-heap `HT_NODE` Merkle steps. -/
def verifyHtLayer (pubKey : Vector (Value 32) 8) (p16 : PrecompP16) (j : Value 40)
    (l hl bitOffset : Nat) (cur : Vector (Value 32) 4) : CircuitM (Vector (Value 32) 4) := do
  let pos : Value 40 := j.place bitOffset (40 - bitOffset) 0 40
  let leaf : Value hl := j.slice bitOffset hl
  let tree : Value (40 - hl) := j.place (bitOffset + hl) (40 - bitOffset - hl) 0 (40 - hl)
  let cur ← call wotsVerifyLayer (pubKey, p16, cur, Value.constant 2 l, pos)
  let mut node ← ownNode cur
  for s in List.range hl do
    let h := s + 1
    let sib ← privateInputs 4 32
    let (left, right) ← Gadgets.swap (leaf.slice s 1) node sib
    let u : Value (hl - h) := leaf.slice h (hl - h)
    let parent ← call chip32Out16 (pubKey, pack2Nodes left right, tweakHtNode l hl h tree u)
    node ← ownNode parent
  return node

/-- Recursive walk over all hypertree layers `heights`. -/
def verifyHtLayers (pubKey : Vector (Value 32) 8) (p16 : PrecompP16) (j : Value 40) :
    (l bitOffset : Nat) → List Nat → Vector (Value 32) 4 → CircuitM (Vector (Value 32) 4)
  | _, _, [], cur => pure cur
  | l, off, hl :: rest, cur => do
    let nxt ← verifyHtLayer pubKey p16 j l hl off cur
    verifyHtLayers pubKey p16 j (l + 1) (off + hl) rest nxt

/-- Complete Volatile Option 3 + Design X BLINCS verifier circuit program for `cfg`. -/
def program (cfg : Config) (publics : Vector (Value 64) cfg.publicWordCount) : CircuitM Unit := do
  -- 1. Extract public 24-byte `VK` (6 words) and framed message words from `publics`.
  let vk6 : Vector (Value 32) 6 := Vector.ofFn fun k : Fin 6 => pubWord32 publics k.val
  let msgWords (k : Nat) : Value 32 := pubWord32 publics (6 + k)

  -- 2. Private header `(P, R)` (32 B + 32 B) + one-time `P`-only Round-0 precomputations.
  let pubKey ← privateInputs 8 32
  let saltR  ← privateInputs 8 32
  let r7 : Vector (Value 32) 7 := Vector.ofFn fun i : Fin 7 => saltR[i.val]
  let p16 ← precomputeP16 pubKey
  let p32 ← precomputeP32 pubKey

  -- 3. Randomized message digest `K_MSG -> D_MSG -> X`.
  let kMsg ← call (chipKMsg cfg.shape.shape4) (pubKey, r7, vk6)
  let kMsg ← ownVec8 kMsg
  let dMsg ←
    if cfg.framedBytes ≤ 64 then
      let n0 := (cfg.framedBytes + 3) / 4
      let blk0 : Vector (Value 32) n0 := Vector.ofFn fun k : Fin n0 => msgWords k.val
      let d ← call (chipMsgBlock n0 cfg.framedBytes 0x1B) (kMsg, blk0)
      ownVec8 d
    else
      let blk0 : Vector (Value 32) 16 := Vector.ofFn fun k : Fin 16 => msgWords k.val
      let cv1 ← call (chipMsgBlock 16 64 0x11) (kMsg, blk0)
      let cv1 ← ownVec8 cv1
      let rem := cfg.framedBytes - 64
      let n1 := (rem + 3) / 4
      let blk1 : Vector (Value 32) n1 := Vector.ofFn fun k : Fin n1 => msgWords (16 + k.val)
      let d ← call (chipMsgBlock n1 rem 0x1A) (cv1, blk1)
      ownVec8 d
  let x ← call chipHMsgX (pubKey, pack2Vec8 dMsg saltR)
  let x ← ownVec8 x

  -- 4. Zero-AND byte-aligned `Parse(X)`: 11 × 12-bit FORS indices + `H`-bit hypertree slot `J`.
  let xs : Vector (Value 12) 11 := Vector.ofFn fun i : Fin 11 =>
    let w := x[i.val / 2]'(by omega)
    if i.val % 2 == 0 then w.slice 0 12 else w.slice 16 12
  let j : Value 40 :=
    if cfg.shape.totalHeight ≤ 32 then
      x[6].place 0 cfg.shape.totalHeight 0 40
    else
      (x[6].raise 0 40).xor (x[7].place 0 (cfg.shape.totalHeight - 32) 32 40)

  -- 5. Unified 11-way binary FORS `F2(11 × 2^12)` (level-major, batched `chip16x2` + `chip32x3`).
  let leafSecrets ← Vector.ofFnM fun _ : Fin 11 => privateInputs 4 32
  let mut leafBatch : Array (Vector (Value 32) 4 × Value 64) := #[]
  for i in List.finRange 11 do
    leafBatch := leafBatch.push (leafSecrets[i], tweakForsLeaf j i.val xs[i])
  let leafHashes ← runBatch16 pubKey p16 leafBatch
  let mut y : Vector (Vector (Value 32) 4) 11 := Vector.ofFn fun i : Fin 11 => leafHashes[i.val]!
  for s in List.range 12 do
    let h := s + 1
    let mut nodeBatch : Array (Vector (Value 32) 8 × Value 64) := #[]
    for i in List.finRange 11 do
      let sib ← privateInputs 4 32
      let (left, right) ← Gadgets.swap (xs[i].slice s 1) y[i] sib
      let u : Value (12 - h) := xs[i].slice h (12 - h)
      nodeBatch := nodeBatch.push (pack2Nodes left right, tweakForsNode j i.val h u)
    let parents ← runBatch32 pubKey p32 nodeBatch
    y := Vector.ofFn fun i : Fin 11 => parents[i.val]!
  let forsRoot ← fold11 pubKey j y

  -- 6. Self-describing Volatile hypertree (`d` pooled 89-call WOTS layers + `H` binary-heap HT nodes).
  let root ← verifyHtLayers pubKey p16 j 0 0 cfg.shape.heights forsRoot

  -- 7. Unkeyed 24-byte `H_VK` commitment equality assertion against public `vk6`.
  let candVk ← call (chipVK cfg.shape.shape4) (pubKey, root)
  let candVk ← Vector.ofFnM fun k : Fin 6 => own candVk[k]
  for k in List.finRange 6 do
    assertEqual candVk[k] vk6[k]

/-- Compiled-ready `Circuit` for Volatile Option 3 + Design X BLINCS verification under `cfg`. -/
def circuit (cfg : Config) : Circuit := Circuit.of cfg.publicWordCount (program cfg)

/-! ## Pure Lean reference evaluator and witness generator -/

/-- Reads a little-endian 32-bit word from `bs` at byte offset `off` (zero-padded past end). -/
def readU32LE (bs : ByteArray) (off : Nat) : Nat :=
  let b (k : Nat) := if off + k < bs.size then (bs.get! (off + k)).toNat else 0
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24)

/-- Reads a little-endian 64-bit word from `bs` at byte offset `off` (zero-padded past end). -/
def readU64LE (bs : ByteArray) (off : Nat) : Nat :=
  readU32LE bs off ||| (readU32LE bs (off + 4) <<< 32)

/-- Reads `n` consecutive little-endian 32-bit words from `bs` starting at byte offset `off`. -/
def readWords32 (bs : ByteArray) (off n : Nat) : Vector Nat n :=
  Vector.ofFn fun i : Fin n => readU32LE bs (off + 4 * i.val)

/-- Converts a vector of `Nat` 32-bit words to `BitVec 32` words. -/
def toBV32 {n : Nat} (v : Vector Nat n) : Vector (BitVec 32) n :=
  v.map (BitVec.ofNat 32)

/-- Converts a vector of `BitVec 32` words back to `Nat`. -/
def fromBV32 {n : Nat} (v : Vector (BitVec 32) n) : Vector Nat n :=
  v.map (·.toNat)

/-- Builds `ctxFrame = [0x00, ctx.size] || ctx || msg`. -/
def buildCtxFrame (ctx msg : ByteArray) : ByteArray :=
  (ByteArray.mk #[0, ctx.size.toUInt8]) ++ ctx ++ msg

/-- Encodes `(vk, ctx, msg)` into the exact `cfg.publicWordCount` 64-bit public words expected by
`circuit cfg`. -/
def encodePublic (cfg : Config) (vk ctx msg : ByteArray) : Array Nat := Id.run do
  let framed := buildCtxFrame ctx msg
  let mut out : Array Nat := #[]
  for i in [0:3] do
    out := out.push (readU64LE vk (8 * i))
  for i in [0:cfg.msgPubWords] do
    out := out.push (readU64LE framed (8 * i))
  return out

/-- Pure single-block keyed `BLAKE3f` (`flags = 0x1B`) returning 4 words (`16 B`). -/
def pureThash16 (cv : Vector (BitVec 32) 8) (msgWords : List Nat) (blockLen ctr : Nat) :
    Vector Nat 4 :=
  let blk : Vector (BitVec 32) 16 :=
    Vector.ofFn fun i : Fin 16 => BitVec.ofNat 32 (msgWords.getD i.val 0)
  let out := _root_.Blake3.chainingValue cv blk (BitVec.ofNat 64 ctr)
    (BitVec.ofNat 32 blockLen) (BitVec.ofNat 32 FLAGS_KEYED_SINGLE)
  Vector.ofFn fun i : Fin 4 => out[i.val].toNat

/-- Pure single-block keyed `BLAKE3f` with explicit `(blockLen, flags)` returning 8 words (`32 B`). -/
def pureCompress32 (cv : Vector (BitVec 32) 8) (msgWords : List Nat) (ctr blockLen flags : Nat) :
    Vector (BitVec 32) 8 :=
  let blk : Vector (BitVec 32) 16 :=
    Vector.ofFn fun i : Fin 16 => BitVec.ofNat 32 (msgWords.getD i.val 0)
  _root_.Blake3.chainingValue cv blk (BitVec.ofNat 64 ctr)
    (BitVec.ofNat 32 blockLen) (BitVec.ofNat 32 flags)

/-- Pure Design X `WOTS_CHAIN` counter (`H ≤ 40`). -/
def pureTWotsChain (layer pos chain step : Nat) : Nat :=
  (1 <<< 54) ||| (layer <<< 49) ||| (pos <<< 8) ||| (chain <<< 2) ||| step

/-- Pure Design X `WOTS_FOLD` counter (`H ≤ 40`). -/
def pureTWotsFold (layer pos st : Nat) : Nat :=
  (1 <<< 54) ||| (2 <<< 51) ||| (layer <<< 49) ||| (pos <<< 9) ||| st

/-- Pure Design X `FORS_LEAF` counter (`H ≤ 40`). -/
def pureTForsLeaf (j tree leaf : Nat) : Nat :=
  (2 <<< 56) ||| (j <<< 16) ||| (tree <<< 12) ||| leaf

/-- Pure Design X `FORS_NODE` counter (`H ≤ 40`). -/
def pureTForsNode (j tree h u : Nat) : Nat :=
  (3 <<< 56) ||| (j <<< 16) ||| (tree <<< 12) ||| ((1 <<< (12 - h)) ||| u)

/-- Pure Design X `FORS_FOLD` counter (`H ≤ 40`). -/
def pureTForsFold (j st : Nat) : Nat :=
  (1 <<< 54) ||| (3 <<< 51) ||| (j <<< 4) ||| st

/-- Pure Design X `HT_NODE` counter (`H ≤ 40`). -/
def pureTHtNode (layer tree hl h u : Nat) : Nat :=
  (1 <<< 54) ||| (4 <<< 51) ||| (layer <<< 40) ||| (tree <<< hl) ||| (1 <<< (hl - h)) ||| u

/-- Extracts the exact private-input number stream consumed by `circuit cfg` from a wire-format
Volatile Option 3 + Design X signature `sig`, public `vk` (24 B), `ctx`, and `msg`. -/
def witnessPrivateInputs (cfg : Config) (vk ctx msg sig : ByteArray) : List Nat := Id.run do
  let framed := buildCtxFrame ctx msg
  let pWords := readWords32 sig 4 8
  let rWords := readWords32 sig 36 8
  let pBV := toBV32 pWords
  let vkWords := readWords32 vk 0 6
  let mut ps : List Nat := pWords.toList ++ rWords.toList

  -- Recompute `K_MSG -> D_MSG -> X` to obtain `(xs, j)` and every WOTS layer digest.
  let kMsgBlk : List Nat :=
    (rWords.toList.take 7) ++ vkWords.toList ++ [cfg.shape.shape4, 0, 0]
  let kMsg := pureCompress32 pBV kMsgBlk T_K_MSG 60 FLAGS_KEYED_SINGLE
  let dMsg :=
    if framed.size ≤ 64 then
      let ws := (readWords32 framed 0 16).toList
      pureCompress32 kMsg ws 0 framed.size FLAGS_KEYED_SINGLE
    else
      let ws0 := (readWords32 framed 0 16).toList
      let cv1 := pureCompress32 kMsg ws0 0 64 0x11
      let ws1 := (readWords32 framed 64 16).toList
      pureCompress32 cv1 ws1 0 (framed.size - 64) 0x1A
  let xBV := pureCompress32 pBV ((fromBV32 dMsg).toList ++ rWords.toList)
    T_H_MSG_X 64 FLAGS_KEYED_SINGLE
  let xW := fromBV32 xBV

  -- Parse `xs[0..10]` and `j`.
  let mut xs : Array Nat := #[]
  for i in [0:11] do
    let w := xW[i / 2]!
    let idx := if i % 2 == 0 then w % 4096 else (w >>> 16) % 4096
    xs := xs.push idx
  let jRaw := xW[6] + (xW[7] <<< 32)
  let j := jRaw % (1 <<< cfg.shape.totalHeight)

  -- FORS leaves (11 × 16 B) + 12 levels × 11 siblings.
  let mut off := 68
  let mut y : Array (Vector Nat 4) := #[]
  for i in [0:11] do
    let leaf := readWords32 sig off 4
    off := off + 16
    ps := ps ++ leaf.toList
    y := y.push (pureThash16 pBV leaf.toList 16 (pureTForsLeaf j i xs[i]!))
  let mut idx := xs
  for s in [0:12] do
    let h := s + 1
    for i in [0:11] do
      let sib := readWords32 sig off 4
      off := off + 16
      ps := ps ++ sib.toList
      let cur := y[i]!
      let pair := if idx[i]! % 2 == 0 then cur.toList ++ sib.toList else sib.toList ++ cur.toList
      let nextIdx := idx[i]! >>> 1
      idx := idx.set! i nextIdx
      y := y.set! i (pureThash16 pBV pair 32 (pureTForsNode j i h nextIdx))

  -- Fold11.
  let g0 := pureThash16 pBV (y[0]!.toList ++ y[1]!.toList ++ y[2]!.toList ++ y[3]!.toList)
    64 (pureTForsFold j 0)
  let g1 := pureThash16 pBV (y[4]!.toList ++ y[5]!.toList ++ y[6]!.toList ++ y[7]!.toList)
    64 (pureTForsFold j 1)
  let g2 := pureThash16 pBV (y[8]!.toList ++ y[9]!.toList ++ y[10]!.toList)
    48 (pureTForsFold j 2)
  let mut cur := pureThash16 pBV (g0.toList ++ g1.toList ++ g2.toList) 48 (pureTForsFold j 3)

  -- Hypertree layers: WOTS pooled witness + HT siblings.
  let mut rem := j
  let mut layer := 0
  for hl in cfg.shape.heights do
    let leaf := rem % (1 <<< hl)
    let tree := rem >>> hl
    let pos := rem
    rem := tree

    let mut sigNodes : Array (Vector Nat 4) := #[]
    for _ in [0:64] do
      sigNodes := sigNodes.push (readWords32 sig off 4)
      off := off + 16
    ps := ps ++ wotsLayerPrivateInputs cur sigNodes

    -- Advance pure WOTS endpoints + QuadFold64 to get `cur` for HT path.
    let (v, _, _, _, _) := wotsMtUnrankWords cur
    let mut ends : Array (Vector Nat 4) := #[]
    for c in [0:64] do
      let d := v.getD c 4
      let mut node := sigNodes[c]!
      for step in [4 - d : 4] do
        node := pureThash16 pBV node.toList 16 (pureTWotsChain layer pos c step)
      ends := ends.push node
    let mut mid16 : Array (Vector Nat 4) := #[]
    for i in [0:16] do
      let blk := ends[4 * i]!.toList ++ ends[4 * i + 1]!.toList ++
        ends[4 * i + 2]!.toList ++ ends[4 * i + 3]!.toList
      mid16 := mid16.push (pureThash16 pBV blk 64 (pureTWotsFold layer pos i))
    let mut mid4 : Array (Vector Nat 4) := #[]
    for i in [0:4] do
      let blk := mid16[4 * i]!.toList ++ mid16[4 * i + 1]!.toList ++
        mid16[4 * i + 2]!.toList ++ mid16[4 * i + 3]!.toList
      mid4 := mid4.push (pureThash16 pBV blk 64 (pureTWotsFold layer pos (16 + i)))
    cur := pureThash16 pBV
      (mid4[0]!.toList ++ mid4[1]!.toList ++ mid4[2]!.toList ++ mid4[3]!.toList)
      64 (pureTWotsFold layer pos 20)

    -- Walk HT Merkle path (`hl` siblings).
    let mut u := leaf
    for s in [0:hl] do
      let h := s + 1
      let sib := readWords32 sig off 4
      off := off + 16
      ps := ps ++ sib.toList
      let pair := if u % 2 == 0 then cur.toList ++ sib.toList else sib.toList ++ cur.toList
      u := u >>> 1
      cur := pureThash16 pBV pair 32 (pureTHtNode layer tree hl h u)
    layer := layer + 1

  return ps

end Circuits.BlincsVerify
