import Epoch.Gadgets.Compression

/-!
# Sparse zero-word BLAKE3 compression chips for BLINCS Option 3 + Design X

BLINCS Option 3 + Design X signatures invoke single-block `BLAKE3f` with predominantly short
inputs and truncated 16-byte outputs:
- 16-byte inputs (`m[4..15] = 0`, 75% zero message words) account for `278 / 515` calls (`54.0%`)
  in canonical Volatile `[10, 10, 14]`: 11 FORS leaves and `3 × 89 = 267` WOTS chain steps.
- 32-byte inputs (`m[8..15] = 0`, 50% zero message words) account for `166 / 515` calls (`32.2%`):
  132 FORS nodes and 34 hypertree nodes.
- 48-byte inputs (`m[12..15] = 0`, 25% zero message words) account for 2 `Fold11` calls.
- 64-byte inputs with 16-byte output account for 65 calls (2 `Fold11` + `3 × 21 = 63` `QuadFold64`).
- `K_MSG` uses 60-byte input (`e_hi = 0` for Volatile shapes so `m[14..15] = 0`) and constant tweak
  `T_K_MSG`.
- `H_VK` uses unkeyed `IV`, constant 12-byte prefix `"BLINCS-VK-v1"`, constant `shape4`, constant
  counter `0`, constant length `64`, constant flags `0x0B`, and 24-byte (6-word) output.

Whenever a message word (or both operands of an addition) is statically constant zero (or constant),
the corresponding 32-bit `wrappingAdd` / `wrappingAddXor` collapses to pure linear wiring with zero
committed bits and zero AND rows. All remaining 32-bit commits pack back-to-back two per 64-bit
word with zero half-word waste.
-/

namespace Gadgets.Blincs

open Arithmetization Gadgets.Blake3

/-- `some c` if `v` has no variable terms and equals the constant `c`, else `none`. -/
def isConst (v : Value 32) : Option Nat :=
  if v.term.terms.isEmpty then some v.term.constant else none

/-- `true` if `v` has no variable terms and equals constant zero. -/
def isConstZero (v : Value 32) : Bool :=
  v.term.terms.isEmpty && v.term.constant == 0

/-- `x + y` modulo `2 ^ 32`, skipping the adder when either operand is constant zero or both are
constants. -/
def wrappingAddOpt (x y : Value 32) : CircuitM (Value 32) :=
  match isConst x, isConst y with
  | some vx, some vy => pure (Value.constant 32 ((vx + vy) % 2 ^ 32))
  | _, _ =>
    if isConstZero x then pure y
    else if isConstZero y then pure x
    else wrappingAdd x y

/-- `(x + y, (x + y) ⊕ mask)` modulo `2 ^ 32`, skipping the adder when `x` or `y` is constant zero
or both are constants. -/
def wrappingAddXorOpt (x y mask : Value 32) : CircuitM (Value 32 × Value 32) :=
  match isConst x, isConst y with
  | some vx, some vy =>
    let s := Value.constant 32 ((vx + vy) % 2 ^ 32)
    pure (s, s.xor mask)
  | _, _ =>
    if isConstZero y then pure (x, x.xor mask)
    else if isConstZero x then pure (y, y.xor mask)
    else wrappingAddXor x y mask

/-- Sparse half-`G` pair: identical semantics to `Gadgets.Blake3.halfPair`, eliminating every
constant-zero message addition and folding constant additions without introducing half-word gaps. -/
def halfPairOpt (g h : Mixed) (m n : Value 32) (r₁ r₂ : Nat) : CircuitM (Mixed × Mixed) := do
  let sum ← wrappingAddOpt g.a g.b
  let sum' ← wrappingAddOpt h.a h.b
  let (a, mixed) ← wrappingAddXorOpt sum m g.d
  let (a', mixed') ← wrappingAddXorOpt sum' n h.d
  let d := mixed.rotateRight r₁
  let d' := mixed'.rotateRight r₁
  let (c, mixed₂) ← wrappingAddXorOpt g.c d g.b
  let (c', mixed₂') ← wrappingAddXorOpt h.c d' h.b
  return (⟨a, mixed₂.rotateRight r₂, c, d⟩, ⟨a', mixed₂'.rotateRight r₂, c', d'⟩)

/-- Two sparse `G`s at once: rotations 16 and 12, then 8 and 7. -/
def quarterPairOpt (state : Vector (Value 32) 16) (p : PairStep) (m : Vector (Value 32) 16) :
    CircuitM (Vector (Value 32) 16) := do
  let (g, h) ← halfPairOpt ⟨state[p.a], state[p.b], state[p.c], state[p.d]⟩
    ⟨state[p.a'], state[p.b'], state[p.c'], state[p.d']⟩ m[p.x] m[p.x'] 16 12
  let (g, h) ← halfPairOpt g h m[p.y] m[p.y'] 8 7
  let state := ((state.set p.a g.a).set p.b g.b |>.set p.c g.c).set p.d g.d
  return ((state.set p.a' h.a).set p.b' h.b |>.set p.c' h.c).set p.d' h.d

/-- One sparse BLAKE3 round across all four column pairs and four diagonal pairs. -/
def applyRoundOpt (state m : Vector (Value 32) 16) : CircuitM (Vector (Value 32) 16) :=
  roundSteps.foldlM (fun s p => quarterPairOpt s p m) state

/-- `n` sparse BLAKE3 rounds, permuting the message schedule between rounds so zero words track
statically across all 7 rounds. -/
def applyRoundsOpt :
    Nat → Vector (Value 32) 16 → Vector (Value 32) 16 → CircuitM (Vector (Value 32) 16)
  | 0, s, _ => pure s
  | n + 1, s, m => do
    let s ← applyRoundOpt s m
    applyRoundsOpt n s (Vector.ofFn fun i => m[_root_.Blake3.MSG_PERMUTATION[i]])

/-- Generalized sparse BLAKE3 compression returning the first `outWords` (`≤ 8`) chaining-value
words (`state[k] ⊕ state[k + 8]`), materialized into aligned 64-bit output words. -/
def compressTrunc (outWords : Nat) (hOut : outWords ≤ 8)
    (cv : Vector (Value 32) 8) (block : Vector (Value 32) 16) (counter : Value 64)
    (blockLength flags : Value 32) : CircuitM (Vector (Value 32) outWords) := do
  let iv : Vector (Value 32) 8 :=
    Vector.ofFn fun i => Value.constant 32 _root_.Blake3.IV[i].toNat
  let state : Vector (Value 32) 16 :=
    #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
       iv[0], iv[1], iv[2], iv[3], counter.slice 0 32, counter.slice 32 32, blockLength, flags]
  align true true
  let state ← applyRoundsOpt 7 state block
  align true true
  Vector.ofFnM fun k : Fin outWords =>
    materialize (state[k.val]'(by omega) |>.xor (state[k.val + 8]'(by omega)))

/-- Pads an `n`-word block (`n ≤ 16`) with static constant zeros to 16 words. -/
def padBlock {n : Nat} (m : Vector (Value 32) n) : Vector (Value 32) 16 :=
  Vector.ofFn fun i : Fin 16 =>
    if h : i.val < n then m[i.val] else Value.constant 32 0

/-- Pads an `n`-word `BitVec 32` block to 16 words with `0#32`. -/
def padBlockWords {n : Nat} (m : Vector (BitVec 32) n) : Vector (BitVec 32) 16 :=
  Vector.ofFn fun i : Fin 16 => if h : i.val < n then m[i.val] else 0#32

/-- Truncates an 8-word chaining value to its first `outWords` (`≤ 8`) words. -/
def truncWords (outWords : Nat) (hOut : outWords ≤ 8) (v : Vector (BitVec 32) 8) :
    Vector (BitVec 32) outWords :=
  Vector.ofFn fun k : Fin outWords => v[k.val]'(by omega)

/-- Single-block keyed-root BLAKE3 domain flags: `KEYED_HASH | CHUNK_START | CHUNK_END | ROOT`. -/
def FLAGS_KEYED_SINGLE : Nat := 0x1B

/-- Single-block unkeyed-root BLAKE3 domain flags: `CHUNK_START | CHUNK_END | ROOT`. -/
def FLAGS_UNKEYED_SINGLE : Nat := 0x0B

/-- Design X KDF tweak `(1 << 54) | (5 << 51) | (dom << 47) | tag`. -/
def tKdf (dom tag : Nat) : Nat :=
  (1 <<< 54) ||| (5 <<< 51) ||| (dom <<< 47) ||| tag

/-- Design X tweak `T_K_MSG = tKdf 0xC 0`. -/
def T_K_MSG : Nat := tKdf 0xC 0

/-- Design X tweak `T_H_MSG_X = tKdf 0x1 0`. -/
def T_H_MSG_X : Nat := tKdf 0x1 0

/-- First three 32-bit little-endian words of `"BLINCS-VK-v1"`. -/
def VK_PREFIX_WORDS : Vector Nat 3 :=
  #v[0x4E494C42, 0x562D5343, 0x31762D4B]

/-! ## Specialized BLINCS Option 3 + Design X compression chips -/

/-- Inputs for 16-byte keyed single-block `thash_16`: `(cv, msg4, counter)`. -/
abbrev Inputs16 := Vector (Value 32) 8 × Vector (Value 32) 4 × Value 64

/-- Program for `blake3Compress16Out16` (`m[4..15] = 0`, `len = 16`, `flags = 0x1B`, 16 B out). -/
def compress16Out16 (inputs : Inputs16) : CircuitM (Vector (Value 32) 4) :=
  let (cv, msg, counter) := inputs
  compressTrunc 4 (by decide) cv (padBlock msg) counter
    (Value.constant 32 16) (Value.constant 32 FLAGS_KEYED_SINGLE)

/-- Reusable chip for 16-byte `thash_16` (`FORS_LEAF` and `WOTS_CHAIN`: `278/515` calls). -/
def chip16Out16 : Template Inputs16 (Vector (Value 32) 4) :=
  Template.of "blincsCompress16Out16" compress16Out16

/-- Inputs for 32-byte keyed single-block `thash_16`: `(cv, msg8, counter)`. -/
abbrev Inputs32 := Vector (Value 32) 8 × Vector (Value 32) 8 × Value 64

/-- Program for `blake3Compress32Out16` (`m[8..15] = 0`, `len = 32`, `flags = 0x1B`, 16 B out). -/
def compress32Out16 (inputs : Inputs32) : CircuitM (Vector (Value 32) 4) :=
  let (cv, msg, counter) := inputs
  compressTrunc 4 (by decide) cv (padBlock msg) counter
    (Value.constant 32 32) (Value.constant 32 FLAGS_KEYED_SINGLE)

/-- Reusable chip for 32-byte `thash_16` (`FORS_NODE` and `HT_NODE`: `166/515` calls). -/
def chip32Out16 : Template Inputs32 (Vector (Value 32) 4) :=
  Template.of "blincsCompress32Out16" compress32Out16

/-- Inputs for 48-byte keyed single-block `thash_16`: `(cv, msg12, counter)`. -/
abbrev Inputs48 := Vector (Value 32) 8 × Vector (Value 32) 12 × Value 64

/-- Program for `blake3Compress48Out16` (`m[12..15] = 0`, `len = 48`, `flags = 0x1B`, 16 B out). -/
def compress48Out16 (inputs : Inputs48) : CircuitM (Vector (Value 32) 4) :=
  let (cv, msg, counter) := inputs
  compressTrunc 4 (by decide) cv (padBlock msg) counter
    (Value.constant 32 48) (Value.constant 32 FLAGS_KEYED_SINGLE)

/-- Reusable chip for 48-byte `thash_16` (`Fold11` stages 2 and 3). -/
def chip48Out16 : Template Inputs48 (Vector (Value 32) 4) :=
  Template.of "blincsCompress48Out16" compress48Out16

/-- Inputs for 64-byte keyed single-block `thash_16`: `(cv, msg16, counter)`. -/
abbrev Inputs64 := Vector (Value 32) 8 × Vector (Value 32) 16 × Value 64

/-- Program for `blake3Compress64Out16` (`len = 64`, `flags = 0x1B`, 16 B out). -/
def compress64Out16 (inputs : Inputs64) : CircuitM (Vector (Value 32) 4) :=
  let (cv, msg, counter) := inputs
  compressTrunc 4 (by decide) cv msg counter
    (Value.constant 32 64) (Value.constant 32 FLAGS_KEYED_SINGLE)

/-- Reusable chip for 64-byte `thash_16` (`Fold11` stages 0–1 and `QuadFold64`: `65/515` calls). -/
def chip64Out16 : Template Inputs64 (Vector (Value 32) 4) :=
  Template.of "blincsCompress64Out16" compress64Out16

/-- Inputs for `K_MSG` per `blincs#91` (`226c9583`): full 32-byte `R[0..32]` (8 words) followed
by `VK[0..24]` (6 words), `shape4` (constant word 14), and zero padding word 15
(`len = 60`, `ctr = T_K_MSG`, `flags = 0x1B`). -/
abbrev InputsKMsg := Vector (Value 32) 8 × Vector (Value 32) 8 × Vector (Value 32) 6

/-- Program for `K_MSG = thash(P, R[0..32] || VK[0..24] || shape4, T_K_MSG, 32)` parameterized by
fixed `shape4` word. -/
def compressKMsg (shape4 : Nat) (inputs : InputsKMsg) : CircuitM (Vector (Value 32) 8) :=
  let (cv, r8, vk6) := inputs
  let block : Vector (Value 32) 16 :=
    #v[r8[0], r8[1], r8[2], r8[3], r8[4], r8[5], r8[6], r8[7],
       vk6[0], vk6[1], vk6[2], vk6[3], vk6[4], vk6[5],
       Value.constant 32 shape4, Value.constant 32 0]
  compressTrunc 8 (by decide) cv block (Value.constant 64 T_K_MSG)
    (Value.constant 32 60) (Value.constant 32 FLAGS_KEYED_SINGLE)

/-- Chip for `K_MSG` (60-byte preimage binding full 32-byte `R`) for a fixed `shape4`. -/
def chipKMsg (shape4 : Nat) : Template InputsKMsg (Vector (Value 32) 8) :=
  Template.of "blincsCompressKMsg" (compressKMsg shape4)

/-- Inputs for `H_MSG_X` (`D_MSG || R` = 64 B, `ctr = T_H_MSG_X`, `len = 64`, `flags = 0x1B`). -/
abbrev InputsHMsgX := Vector (Value 32) 8 × Vector (Value 32) 16

/-- Program for `H_MSG_X` (`32 B` output). -/
def compressHMsgX (inputs : InputsHMsgX) : CircuitM (Vector (Value 32) 8) :=
  let (cv, block) := inputs
  compressTrunc 8 (by decide) cv block (Value.constant 64 T_H_MSG_X)
    (Value.constant 32 64) (Value.constant 32 FLAGS_KEYED_SINGLE)

/-- Chip for `H_MSG_X`. -/
def chipHMsgX : Template InputsHMsgX (Vector (Value 32) 8) :=
  Template.of "blincsCompressHMsgX" compressHMsgX

/-- Inputs for one `D_MSG` chunk-0 block with constant `(blockLen, flags)` and zero-padded tail:
`(cv, msgN)` where `n ≤ 16` nonzero message words are provided. -/
abbrev InputsMsgBlock (n : Nat) := Vector (Value 32) 8 × Vector (Value 32) n

/-- Program for one chunk-0 `D_MSG` block (`ctr = 0`, constant `blockLen` and `flags`, `n ≤ 16`). -/
def compressMsgBlock (n blockLen flags : Nat) (inputs : InputsMsgBlock n) :
    CircuitM (Vector (Value 32) 8) :=
  let (cv, msg) := inputs
  compressTrunc 8 (by decide) cv (padBlock msg) (Value.constant 64 0)
    (Value.constant 32 blockLen) (Value.constant 32 flags)

/-- Chip for one chunk-0 `D_MSG` block with `n` active 32-bit words, length `blockLen`, and
`flags`. -/
def chipMsgBlock (n blockLen flags : Nat) :
    Template (InputsMsgBlock n) (Vector (Value 32) 8) :=
  Template.of s!"blincsCompressMsg{n}L{blockLen}F{flags}" (compressMsgBlock n blockLen flags)

/-- Little-endian 32-bit words of the 16-byte Epoch spend-authorization framing prefix
`[0x00, 14] || "epoch.v0.spend"`. -/
def EPOCH_SPEND_PREFIX_WORDS : Vector Nat 4 :=
  #v[0x70650e00, 0x2e68636f, 0x732e3076, 0x646e6570]

/-- Program for Epoch spend-authorization `D_MSG = B3Keyed(K_MSG, [0x00, 14] || "epoch.v0.spend" || sighash)`
(`48` bytes total: 4 constant prefix words + 8 `sighash` words + 4 zero words). -/
def compressEpochSpendMsg (inputs : InputsMsgBlock 8) : CircuitM (Vector (Value 32) 8) :=
  let (cv, sighash) := inputs
  let block : Vector (Value 32) 16 :=
    #v[Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[0],
       Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[1],
       Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[2],
       Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[3],
       sighash[0], sighash[1], sighash[2], sighash[3],
       sighash[4], sighash[5], sighash[6], sighash[7],
       Value.constant 32 0, Value.constant 32 0, Value.constant 32 0, Value.constant 32 0]
  compressTrunc 8 (by decide) cv block (Value.constant 64 0)
    (Value.constant 32 48) (Value.constant 32 FLAGS_KEYED_SINGLE)

/-- Chip for single-block Epoch spend-authorization `D_MSG` with hardcoded 16-byte framing prefix. -/
def chipEpochSpendMsg : Template (InputsMsgBlock 8) (Vector (Value 32) 8) :=
  Template.of "blincsCompressEpochSpendMsg" compressEpochSpendMsg

/-- Inputs for `H_VK`: `(P, root)` (`32 B + 16 B`). -/
abbrev InputsVK := Vector (Value 32) 8 × Vector (Value 32) 4

/-- Program for `H_VK = BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]` with constant `IV`,
prefix, `shape4`, counter `0`, length `64`, and flags `0x0B`. -/
def compressVK (shape4 : Nat) (inputs : InputsVK) : CircuitM (Vector (Value 32) 6) :=
  let (p, root) := inputs
  let iv : Vector (Value 32) 8 :=
    Vector.ofFn fun i => Value.constant 32 _root_.Blake3.IV[i].toNat
  let block : Vector (Value 32) 16 :=
    #v[Value.constant 32 VK_PREFIX_WORDS[0], Value.constant 32 VK_PREFIX_WORDS[1],
       Value.constant 32 VK_PREFIX_WORDS[2],
       p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7],
       root[0], root[1], root[2], root[3],
       Value.constant 32 shape4]
  compressTrunc 6 (by decide) iv block (Value.constant 64 0)
    (Value.constant 32 64) (Value.constant 32 FLAGS_UNKEYED_SINGLE)

/-- Chip for `H_VK` for a fixed `shape4`. -/
def chipVK (shape4 : Nat) : Template InputsVK (Vector (Value 32) 6) :=
  Template.of "blincsCompressVK" (compressVK shape4)

/-! ## Key-shared multi-call sparse BLAKE3 chips (`chip16x2Out16` and `chip32x3Out16`)

Every single keyed `thash(P, ·)` call in a BLINCS verification (`511 / 515` calls in canonical
Volatile `[10, 10, 14]`) shares the same 256-bit chaining value `cv = P`. Precomputing the
`P`-only Round-0 subterms once per signature and sharing them across paired calls packs:
- **Two 16-byte compressions** into a single `256`-word (`wordLog = 8`), `256`-gate (`gateLog = 8`)
  chip (`chip16x2Out16`: `253 ≤ 256` words, `241 ≤ 256` gates -> `128` words/call instead of `256`!),
- **Three 32-byte compressions** into a single `512`-word (`wordLog = 9`), `512`-gate (`gateLog = 9`)
  chip (`chip32x3Out16`: `433 ≤ 512` words, `414 ≤ 512` gates -> `171` words/call instead of `256`!).
-/

/-- `halfPairOpt` when the first `a + b` sums (`sum`, `sum'`) are already precomputed. -/
def halfPairPreSum (g h : Mixed) (sum sum' m n : Value 32) (r₁ r₂ : Nat) :
    CircuitM (Mixed × Mixed) := do
  let (a, mixed) ← wrappingAddXorOpt sum m g.d
  let (a', mixed') ← wrappingAddXorOpt sum' n h.d
  let d := mixed.rotateRight r₁
  let d' := mixed'.rotateRight r₁
  let (c, mixed₂) ← wrappingAddXorOpt g.c d g.b
  let (c', mixed₂') ← wrappingAddXorOpt h.c d' h.b
  return (⟨a, mixed₂.rotateRight r₂, c, d⟩, ⟨a', mixed₂'.rotateRight r₂, c', d'⟩)

/-- `quarterPairOpt` when the first half's `a + b` sums (`sum`, `sum'`) are precomputed. -/
def quarterPairPreSum (state : Vector (Value 32) 16) (p : PairStep) (m : Vector (Value 32) 16)
    (sum sum' : Value 32) : CircuitM (Vector (Value 32) 16) := do
  let (g, h) ← halfPairPreSum ⟨state[p.a], state[p.b], state[p.c], state[p.d]⟩
    ⟨state[p.a'], state[p.b'], state[p.c'], state[p.d']⟩ sum sum' m[p.x] m[p.x'] 16 12
  let (g, h) ← halfPairOpt g h m[p.y] m[p.y'] 8 7
  let state := ((state.set p.a g.a).set p.b g.b |>.set p.c g.c).set p.d g.d
  return ((state.set p.a' h.a).set p.b' h.b |>.set p.c' h.c).set p.d' h.d

/-- Twelve `P`-only Round-0 precomputed words shared by all 16-byte `thash(P, ·)` calls:
`[P0+P4, P1+P5, P4, P5, a2+b3, b2, c2, d2, a3, b3, c3, d3]`, where `(a2..d2)` and `(a3..d3)` are
the exact outputs of Round-0 columns 2 and 3 on `(P, len=16, flags=0x1B, m[4..7]=0)`. -/
abbrev PrecompP16 := Vector (Value 32) 12

/-- Precomputes `PrecompP16` once per signature from `P`. -/
def precomputeP16 (p : Vector (Value 32) 8) : CircuitM PrecompP16 := do
  let iv2 := Value.constant 32 _root_.Blake3.IV[2].toNat
  let iv3 := Value.constant 32 _root_.Blake3.IV[3].toNat
  let z := Value.constant 32 0
  let s0 ← wrappingAddOpt p[0] p[4]
  let s1 ← wrappingAddOpt p[1] p[5]
  let (g2, g3) ← halfPairOpt ⟨p[2], p[6], iv2, Value.constant 32 16⟩
    ⟨p[3], p[7], iv3, Value.constant 32 FLAGS_KEYED_SINGLE⟩ z z 16 12
  let (g2, g3) ← halfPairOpt g2 g3 z z 8 7
  let d2Sum ← wrappingAddOpt g2.a g3.b
  return #v[s0, s1, p[4], p[5], d2Sum, g2.b, g2.c, g2.d, g3.a, g3.b, g3.c, g3.d]

/-- One 16-byte keyed single-block compression starting from `PrecompP16` (skips 11 additions in
Round 0 plus 84 zero-message additions across all 7 rounds; no output `materialize`). -/
def compress16FromPrecomp (p16 : PrecompP16) (msg : Vector (Value 32) 4) (counter : Value 64) :
    CircuitM (Vector (Value 32) 4) := do
  let z := Value.constant 32 0
  let iv0 := Value.constant 32 _root_.Blake3.IV[0].toNat
  let iv1 := Value.constant 32 _root_.Blake3.IV[1].toNat
  let blk := padBlock msg
  -- Round 0 columns 0 and 1 (reusing precomputed `s0 = P0+P4` and `s1 = P1+P5`).
  let (g0, g1) ← halfPairPreSum
    ⟨z, p16[2], iv0, counter.slice 0 32⟩ ⟨z, p16[3], iv1, counter.slice 32 32⟩
    p16[0] p16[1] msg[0] msg[2] 16 12
  let (g0, g1) ← halfPairOpt g0 g1 msg[1] msg[3] 8 7
  -- Assemble state after Round 0 columns 0..3 (`state[2]` is unused; Diag 2 uses `p16[4] = a2+b3`).
  let st : Vector (Value 32) 16 :=
    #v[g0.a, g1.a, z, p16[8], g0.b, g1.b, p16[5], p16[9],
       g0.c, g1.c, p16[6], p16[10], g0.d, g1.d, p16[7], p16[11]]
  -- Round 0 diagonals 0 & 1 (`m[8..11] = 0`).
  let st ← quarterPairOpt st ⟨0, 5, 10, 15, 8, 9, 1, 6, 11, 12, 10, 11, by decide⟩ blk
  -- Round 0 diagonals 2 & 3 (`m[12..15] = 0`, reusing `p16[4] = a2+b3` on Diag 2!).
  let sumD3 ← wrappingAddOpt st[3] st[4]
  let st ← quarterPairPreSum st ⟨2, 7, 8, 13, 12, 13, 3, 4, 9, 14, 14, 15, by decide⟩ blk
    p16[4] sumD3
  -- Rounds 1..6 with permuted zero-padded message schedule.
  let blk1 := Vector.ofFn fun i => blk[_root_.Blake3.MSG_PERMUTATION[i]]
  let st ← applyRoundsOpt 6 st blk1
  return Vector.ofFn fun k : Fin 4 => st[k.val].xor st[k.val + 8]

/-- Single 16-byte `thash(P, ·)` chip reusing `PrecompP16`: fits in `128` words (`log 7`,
`~126.5 ≤ 128`) and `128` gates (`log 7`), cutting odd-tail 16-byte compressions in half vs
`chip16Out16` (`256` words). -/
def compress16PrecompOut16 (inputs : PrecompP16 × Vector (Value 32) 4 × Value 64) :
    CircuitM (Vector (Value 32) 4) := do
  let (p16, msg, ctr) := inputs
  align true true
  compress16FromPrecomp p16 msg ctr

/-- Single 16-byte precomputed `thash(P, ·)` chip (`128` words / `128` gates). -/
def chip16PrecompOut16 :
    Template (PrecompP16 × Vector (Value 32) 4 × Value 64) (Vector (Value 32) 4) :=
  Template.of "blincsCompress16PrecompOut16" compress16PrecompOut16

/-- Inputs for `chip16x2Out16`: shared `PrecompP16` plus two `(msg4, counter)` pairs. -/
abbrev Inputs16x2 :=
  PrecompP16 × (Vector (Value 32) 4 × Value 64) × (Vector (Value 32) 4 × Value 64)

/-- Runs two independent 16-byte `thash(P, ·)` compressions in one `256`-word / `256`-gate chip
(`253 ≤ 256` words, `241 ≤ 256` gates). -/
def compress16x2Out16 (inputs : Inputs16x2) :
    CircuitM (Vector (Value 32) 4 × Vector (Value 32) 4) := do
  let (p16, (m0, c0), (m1, c1)) := inputs
  align true true
  let out0 ← compress16FromPrecomp p16 m0 c0
  let out1 ← compress16FromPrecomp p16 m1 c1
  return (out0, out1)

/-- Dual 16-byte `thash(P, ·)` chip: `256` words / `256` gates for TWO compressions (`128` w64/call). -/
def chip16x2Out16 : Template Inputs16x2 (Vector (Value 32) 4 × Vector (Value 32) 4) :=
  Template.of "blincsCompress16x2Out16" compress16x2Out16

/-- Eight `P`-only Round-0 precomputed words shared by all 32-byte `thash(P, ·)` calls:
`[P0+P4, P1+P5, P2+P6, P3+P7, P4, P5, P6, P7]`. -/
abbrev PrecompP32 := Vector (Value 32) 8

/-- Precomputes `PrecompP32` once per signature from `P`. -/
def precomputeP32 (p : Vector (Value 32) 8) : CircuitM PrecompP32 := do
  let s0 ← wrappingAddOpt p[0] p[4]
  let s1 ← wrappingAddOpt p[1] p[5]
  let s2 ← wrappingAddOpt p[2] p[6]
  let s3 ← wrappingAddOpt p[3] p[7]
  return #v[s0, s1, s2, s3, p[4], p[5], p[6], p[7]]

/-- One 32-byte keyed single-block compression starting from `PrecompP32` (skips 4 additions in
Round 0 plus 56 zero-message additions across all 7 rounds; no output `materialize`). -/
def compress32FromPrecomp (p32 : PrecompP32) (msg : Vector (Value 32) 8) (counter : Value 64) :
    CircuitM (Vector (Value 32) 4) := do
  let z := Value.constant 32 0
  let iv : Vector (Value 32) 4 :=
    Vector.ofFn fun i : Fin 4 => Value.constant 32 _root_.Blake3.IV[i.val].toNat
  let blk := padBlock msg
  let (g0, g1) ← halfPairPreSum
    ⟨z, p32[4], iv[0], counter.slice 0 32⟩ ⟨z, p32[5], iv[1], counter.slice 32 32⟩
    p32[0] p32[1] msg[0] msg[2] 16 12
  let (g0, g1) ← halfPairOpt g0 g1 msg[1] msg[3] 8 7
  let (g2, g3) ← halfPairPreSum
    ⟨z, p32[6], iv[2], Value.constant 32 32⟩
    ⟨z, p32[7], iv[3], Value.constant 32 FLAGS_KEYED_SINGLE⟩
    p32[2] p32[3] msg[4] msg[6] 16 12
  let (g2, g3) ← halfPairOpt g2 g3 msg[5] msg[7] 8 7
  let st : Vector (Value 32) 16 :=
    #v[g0.a, g1.a, g2.a, g3.a, g0.b, g1.b, g2.b, g3.b,
       g0.c, g1.c, g2.c, g3.c, g0.d, g1.d, g2.d, g3.d]
  let st ← quarterPairOpt st ⟨0, 5, 10, 15, 8, 9, 1, 6, 11, 12, 10, 11, by decide⟩ blk
  let st ← quarterPairOpt st ⟨2, 7, 8, 13, 12, 13, 3, 4, 9, 14, 14, 15, by decide⟩ blk
  let blk1 := Vector.ofFn fun i => blk[_root_.Blake3.MSG_PERMUTATION[i]]
  let st ← applyRoundsOpt 6 st blk1
  return Vector.ofFn fun k : Fin 4 => st[k.val].xor st[k.val + 8]

/-- Inputs for `chip32x3Out16`: shared `PrecompP32` plus three `(msg8, counter)` triples. -/
abbrev Inputs32x3 :=
  PrecompP32 × (Vector (Value 32) 8 × Value 64) × (Vector (Value 32) 8 × Value 64) ×
    (Vector (Value 32) 8 × Value 64)

/-- Runs three independent 32-byte `thash(P, ·)` compressions in one `512`-word / `512`-gate chip
(`433 ≤ 512` words, `414 ≤ 512` gates). -/
def compress32x3Out16 (inputs : Inputs32x3) :
    CircuitM (Vector (Value 32) 4 × Vector (Value 32) 4 × Vector (Value 32) 4) := do
  let (p32, (m0, c0), (m1, c1), (m2, c2)) := inputs
  align true true
  let out0 ← compress32FromPrecomp p32 m0 c0
  let out1 ← compress32FromPrecomp p32 m1 c1
  let out2 ← compress32FromPrecomp p32 m2 c2
  return (out0, out1, out2)

/-- Triple 32-byte `thash(P, ·)` chip: `512` words / `512` gates for THREE compressions
(`170.7` w64/call). -/
def chip32x3Out16 :
    Template Inputs32x3 (Vector (Value 32) 4 × Vector (Value 32) 4 × Vector (Value 32) 4) :=
  Template.of "blincsCompress32x3Out16" compress32x3Out16

/-- Inputs for `chip32x7Out16`: shared `PrecompP32` plus 7 `(msg8, counter)` pairs. -/
abbrev Inputs32x7 := PrecompP32 × Vector (Vector (Value 32) 8 × Value 64) 7

/-- Runs seven independent 32-byte `thash(P, ·)` compressions in one `1,024`-word / `1,024`-gate
chip (`~1,001 ≤ 1,024` words, `146.3` w64/call — an exact divisor of the `132 + 22 = 154` 32-byte
FORS + HT Merkle compressions in BLINCS Embedded `[9, 13]`). -/
def compress32x7Out16 (inputs : Inputs32x7) : CircuitM (Vector (Vector (Value 32) 4) 7) := do
  let (p32, batch) := inputs
  align true true
  Vector.ofFnM fun i : Fin 7 => compress32FromPrecomp p32 batch[i].1 batch[i].2

/-- Seven-way 32-byte `thash(P, ·)` chip (`1,024` words / `1,024` gates = `146.3` w64/call). -/
def chip32x7Out16 : Template Inputs32x7 (Vector (Vector (Value 32) 4) 7) :=
  Template.of "blincsCompress32x7Out16" compress32x7Out16

/-- Inputs for `chip32x7Check`: shared `PrecompP32` plus 7 `(msg8, counter, expectedOut4)` items. -/
abbrev Inputs32x7Check :=
  PrecompP32 × Vector ((Vector (Value 32) 8 × Value 64) × Vector (Value 32) 4) 7

/-- Runs 7 independent 32-byte `thash(P, ·)` compressions and asserts equality against their
witnessed outputs inside the chip (`1,024` words / `1,024` gates; zero return-value copies in
the caller frame). -/
def compress32x7Check (inputs : Inputs32x7Check) : CircuitM Unit := do
  let (p32, batch) := inputs
  align true true
  for i in List.finRange 7 do
    let out ← compress32FromPrecomp p32 batch[i].1.1 batch[i].1.2
    for w in List.finRange 4 do
      assertEqual out[w] batch[i].2[w]

/-- Seven-way 32-byte equality-checking chip (`1,024` words / `1,024` gates, `0` caller copies). -/
def chip32x7Check : Template Inputs32x7Check Unit :=
  Template.of "blincsCompress32x7Check" compress32x7Check

/-- Inputs for `chip32x3Check`: shared `PrecompP32` plus 3 `(msg8, counter, expectedOut4)` items. -/
abbrev Inputs32x3Check :=
  PrecompP32 × Vector ((Vector (Value 32) 8 × Value 64) × Vector (Value 32) 4) 3

/-- Runs 3 independent 32-byte `thash(P, ·)` compressions and asserts equality inside the chip
(`512` words / `512` gates, zero return-value copies in the caller frame). -/
def compress32x3Check (inputs : Inputs32x3Check) : CircuitM Unit := do
  let (p32, batch) := inputs
  align true true
  for i in List.finRange 3 do
    let out ← compress32FromPrecomp p32 batch[i].1.1 batch[i].1.2
    for w in List.finRange 4 do
      assertEqual out[w] batch[i].2[w]

/-- Three-way 32-byte equality-checking chip (`512` words / `512` gates, `0` caller copies). -/
def chip32x3Check : Template Inputs32x3Check Unit :=
  Template.of "blincsCompress32x3Check" compress32x3Check

/-- One 64-byte keyed single-block compression starting from `PrecompP32` (reuses `P[i]+P[i+4]`
for Round-0 columns 0..3; no output `materialize`). -/
def compress64FromPrecomp (p32 : PrecompP32) (msg : Vector (Value 32) 16) (counter : Value 64) :
    CircuitM (Vector (Value 32) 4) := do
  let z := Value.constant 32 0
  let iv : Vector (Value 32) 4 :=
    Vector.ofFn fun i : Fin 4 => Value.constant 32 _root_.Blake3.IV[i.val].toNat
  let (g0, g1) ← halfPairPreSum
    ⟨z, p32[4], iv[0], counter.slice 0 32⟩ ⟨z, p32[5], iv[1], counter.slice 32 32⟩
    p32[0] p32[1] msg[0] msg[2] 16 12
  let (g0, g1) ← halfPairOpt g0 g1 msg[1] msg[3] 8 7
  let (g2, g3) ← halfPairPreSum
    ⟨z, p32[6], iv[2], Value.constant 32 64⟩
    ⟨z, p32[7], iv[3], Value.constant 32 FLAGS_KEYED_SINGLE⟩
    p32[2] p32[3] msg[4] msg[6] 16 12
  let (g2, g3) ← halfPairOpt g2 g3 msg[5] msg[7] 8 7
  let st : Vector (Value 32) 16 :=
    #v[g0.a, g1.a, g2.a, g3.a, g0.b, g1.b, g2.b, g3.b,
       g0.c, g1.c, g2.c, g3.c, g0.d, g1.d, g2.d, g3.d]
  let st ← quarterPairOpt st ⟨0, 5, 10, 15, 8, 9, 1, 6, 11, 12, 10, 11, by decide⟩ msg
  let st ← quarterPairOpt st ⟨2, 7, 8, 13, 12, 13, 3, 4, 9, 14, 14, 15, by decide⟩ msg
  let blk1 := Vector.ofFn fun i => msg[_root_.Blake3.MSG_PERMUTATION[i]]
  let st ← applyRoundsOpt 6 st blk1
  return Vector.ofFn fun k : Fin 4 => st[k.val].xor st[k.val + 8]

/-- Inputs for `chip64x5Out16`: shared `PrecompP32` plus 5 `(msg16, counter)` pairs. -/
abbrev Inputs64x5 := PrecompP32 × Vector (Vector (Value 32) 16 × Value 64) 5

/-- Runs five independent 64-byte `thash(P, ·)` compressions in one `1,024`-word / `1,024`-gate
chip (`~990 ≤ 1,024` words, `204.8` w64/call instead of `256` w64/call). -/
def compress64x5Out16 (inputs : Inputs64x5) : CircuitM (Vector (Vector (Value 32) 4) 5) := do
  let (p32, batch) := inputs
  align true true
  Vector.ofFnM fun i : Fin 5 => compress64FromPrecomp p32 batch[i].1 batch[i].2

/-- Five-way 64-byte `thash(P, ·)` chip (`1,024` words / `1,024` gates = `204.8` w64/call). -/
def chip64x5Out16 : Template Inputs64x5 (Vector (Vector (Value 32) 4) 5) :=
  Template.of "blincsCompress64x5Out16" compress64x5Out16

/-- Inputs for `chip64x5Check`: shared `PrecompP32` plus 5 `(msg16, counter, expectedOut4)` items. -/
abbrev Inputs64x5Check :=
  PrecompP32 × Vector ((Vector (Value 32) 16 × Value 64) × Vector (Value 32) 4) 5

/-- Runs 5 independent 64-byte `thash(P, ·)` compressions and asserts equality inside the chip
(`1,024` words / `1,024` gates, zero return-value copies in the caller frame). -/
def compress64x5Check (inputs : Inputs64x5Check) : CircuitM Unit := do
  let (p32, batch) := inputs
  align true true
  for i in List.finRange 5 do
    let out ← compress64FromPrecomp p32 batch[i].1.1 batch[i].1.2
    for w in List.finRange 4 do
      assertEqual out[w] batch[i].2[w]

/-- Five-way 64-byte equality-checking chip (`1,024` words / `1,024` gates, `0` caller copies). -/
def chip64x5Check : Template Inputs64x5Check Unit :=
  Template.of "blincsCompress64x5Check" compress64x5Check

/-- Inputs for `chip64x11Check`: shared `PrecompP32` plus 11 `(msg16, counter, expectedOut4)` items. -/
abbrev Inputs64x11Check :=
  PrecompP32 × Vector ((Vector (Value 32) 16 × Value 64) × Vector (Value 32) 4) 11

/-- Runs 11 independent 64-byte `thash(P, ·)` compressions and asserts equality against their
witnessed outputs inside the chip (`~1,934 ≤ 2,048` words, `186.2` w64/call). -/
def compress64x11Check (inputs : Inputs64x11Check) : CircuitM Unit := do
  let (p32, batch) := inputs
  align true true
  for i in List.finRange 11 do
    let out ← compress64FromPrecomp p32 batch[i].1.1 batch[i].1.2
    for w in List.finRange 4 do
      assertEqual out[w] batch[i].2[w]

/-- Eleven-way 64-byte equality-checking chip (`2,048` words / `2,048` gates = `186.2` w64/call). -/
def chip64x11Check : Template Inputs64x11Check Unit :=
  Template.of "blincsCompress64x11Check" compress64x11Check

/-- One 64-byte keyed single-block compression returning 32 bytes (8 words), reusing `PrecompP32`
and fixed `(blockLen, ctr, flags)` (no output `materialize`). -/
def compress32OutFromPrecomp (p32 : PrecompP32) (msg : Vector (Value 32) 16)
    (ctr : Value 64) (blockLen flags : Nat) : CircuitM (Vector (Value 32) 8) := do
  let z := Value.constant 32 0
  let iv : Vector (Value 32) 4 :=
    Vector.ofFn fun i : Fin 4 => Value.constant 32 _root_.Blake3.IV[i.val].toNat
  let (g0, g1) ← halfPairPreSum
    ⟨z, p32[4], iv[0], ctr.slice 0 32⟩ ⟨z, p32[5], iv[1], ctr.slice 32 32⟩
    p32[0] p32[1] msg[0] msg[2] 16 12
  let (g0, g1) ← halfPairOpt g0 g1 msg[1] msg[3] 8 7
  let (g2, g3) ← halfPairPreSum
    ⟨z, p32[6], iv[2], Value.constant 32 blockLen⟩
    ⟨z, p32[7], iv[3], Value.constant 32 flags⟩
    p32[2] p32[3] msg[4] msg[6] 16 12
  let (g2, g3) ← halfPairOpt g2 g3 msg[5] msg[7] 8 7
  let st : Vector (Value 32) 16 :=
    #v[g0.a, g1.a, g2.a, g3.a, g0.b, g1.b, g2.b, g3.b,
       g0.c, g1.c, g2.c, g3.c, g0.d, g1.d, g2.d, g3.d]
  let st ← quarterPairOpt st ⟨0, 5, 10, 15, 8, 9, 1, 6, 11, 12, 10, 11, by decide⟩ msg
  let st ← quarterPairOpt st ⟨2, 7, 8, 13, 12, 13, 3, 4, 9, 14, 14, 15, by decide⟩ msg
  let blk1 := Vector.ofFn fun i => msg[_root_.Blake3.MSG_PERMUTATION[i]]
  let st ← applyRoundsOpt 6 st blk1
  return Vector.ofFn fun k : Fin 8 => st[k.val].xor st[k.val + 8]

/-- Inputs for `chipEpochDigest3`: `(p32, saltR, vk6, sighash)` — computes `K_MSG` (`60 B`, full
32 B `R`), `D_MSG` (`48 B`, hardcoded `[0x00, 14] || "epoch.v0.spend"`), and `X = H_MSG_X` (`64 B`)
inside a single `512`-word / `512`-gate chip (saving 256 words over three 256-word chips). -/
abbrev InputsEpochDigest3 :=
  PrecompP32 × Vector (Value 32) 8 × Vector (Value 32) 6 × Vector (Value 32) 8

/-- Combined `K_MSG -> D_MSG -> X` pipeline for Epoch spend authorization (`512` words / `512` gates). -/
def compressEpochDigest3 (shape4 : Nat) (inputs : InputsEpochDigest3) :
    CircuitM (Vector (Value 32) 8) := do
  let (p32, r8, vk6, sighash) := inputs
  align true true
  let kMsgBlk : Vector (Value 32) 16 :=
    #v[r8[0], r8[1], r8[2], r8[3], r8[4], r8[5], r8[6], r8[7],
       vk6[0], vk6[1], vk6[2], vk6[3], vk6[4], vk6[5],
       Value.constant 32 shape4, Value.constant 32 0]
  let kMsg ← compress32OutFromPrecomp p32 kMsgBlk (Value.constant 64 T_K_MSG) 60 FLAGS_KEYED_SINGLE
  let dMsgBlk : Vector (Value 32) 16 :=
    #v[Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[0],
       Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[1],
       Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[2],
       Value.constant 32 EPOCH_SPEND_PREFIX_WORDS[3],
       sighash[0], sighash[1], sighash[2], sighash[3],
       sighash[4], sighash[5], sighash[6], sighash[7],
       Value.constant 32 0, Value.constant 32 0, Value.constant 32 0, Value.constant 32 0]
  let dMsg ← compressTrunc 8 (by decide) kMsg dMsgBlk (Value.constant 64 0)
    (Value.constant 32 48) (Value.constant 32 FLAGS_KEYED_SINGLE)
  let xBlk : Vector (Value 32) 16 :=
    #v[dMsg[0], dMsg[1], dMsg[2], dMsg[3], dMsg[4], dMsg[5], dMsg[6], dMsg[7],
       r8[0], r8[1], r8[2], r8[3], r8[4], r8[5], r8[6], r8[7]]
  compress32OutFromPrecomp p32 xBlk (Value.constant 64 T_H_MSG_X) 64 FLAGS_KEYED_SINGLE

/-- Combined `K_MSG -> D_MSG -> X` chip for Epoch spend authorization (`512` words / `512` gates). -/
def chipEpochDigest3 (shape4 : Nat) : Template InputsEpochDigest3 (Vector (Value 32) 8) :=
  Template.of "blincsEpochDigest3" (compressEpochDigest3 shape4)

/-- Inputs for `chipFold11AndVK`: `(P, p32, j, forsRoots[11], expectedForsRoot, htRoot, vk6)` —
runs all 4 `Fold11` compressions (`g0, g1, g2, top`) plus the 24-byte `H_VK` commitment check
inside one `1,024`-word / `1,024`-gate chip (saving 256 words over five 256-word chips). -/
abbrev InputsFold11AndVK :=
  Vector (Value 32) 8 × PrecompP32 × Value 40 × Vector (Vector (Value 32) 4) 11 ×
    Vector (Value 32) 4 × Vector (Value 32) 4 × Vector (Value 32) 6

/-- Verifies `Fold11(forsRoots) == expectedForsRoot` and `H_VK(P, htRoot, shape4) == vk6` in one
`1,024`-word / `1,024`-gate chip. -/
def compressFold11AndVK (shape4 : Nat) (inputs : InputsFold11AndVK) : CircuitM Unit := do
  let (pubKey, p32, j, roots, expForsRoot, htRoot, vk6) := inputs
  align true true
  let tweakFold (st : Nat) : Value 64 :=
    (Value.constant 64 ((1 <<< 54) ||| (3 <<< 51) ||| st)).xor (j.raise 4 64)
  let b0 : Vector (Value 32) 16 :=
    #v[roots[0][0], roots[0][1], roots[0][2], roots[0][3],
       roots[1][0], roots[1][1], roots[1][2], roots[1][3],
       roots[2][0], roots[2][1], roots[2][2], roots[2][3],
       roots[3][0], roots[3][1], roots[3][2], roots[3][3]]
  let b1 : Vector (Value 32) 16 :=
    #v[roots[4][0], roots[4][1], roots[4][2], roots[4][3],
       roots[5][0], roots[5][1], roots[5][2], roots[5][3],
       roots[6][0], roots[6][1], roots[6][2], roots[6][3],
       roots[7][0], roots[7][1], roots[7][2], roots[7][3]]
  let g0 ← compress64FromPrecomp p32 b0 (tweakFold 0)
  let g1 ← compress64FromPrecomp p32 b1 (tweakFold 1)
  let b2 : Vector (Value 32) 12 :=
    #v[roots[8][0], roots[8][1], roots[8][2], roots[8][3],
       roots[9][0], roots[9][1], roots[9][2], roots[9][3],
       roots[10][0], roots[10][1], roots[10][2], roots[10][3]]
  let g2 ← compressTrunc 4 (by decide) pubKey (padBlock b2) (tweakFold 2)
    (Value.constant 32 48) (Value.constant 32 FLAGS_KEYED_SINGLE)
  let b3 : Vector (Value 32) 12 :=
    #v[g0[0], g0[1], g0[2], g0[3], g1[0], g1[1], g1[2], g1[3], g2[0], g2[1], g2[2], g2[3]]
  let top ← compressTrunc 4 (by decide) pubKey (padBlock b3) (tweakFold 3)
    (Value.constant 32 48) (Value.constant 32 FLAGS_KEYED_SINGLE)
  for w in List.finRange 4 do assertEqual top[w] expForsRoot[w]
  let iv : Vector (Value 32) 8 :=
    Vector.ofFn fun i => Value.constant 32 _root_.Blake3.IV[i].toNat
  let vkBlk : Vector (Value 32) 16 :=
    #v[Value.constant 32 VK_PREFIX_WORDS[0], Value.constant 32 VK_PREFIX_WORDS[1],
       Value.constant 32 VK_PREFIX_WORDS[2],
       pubKey[0], pubKey[1], pubKey[2], pubKey[3], pubKey[4], pubKey[5], pubKey[6], pubKey[7],
       htRoot[0], htRoot[1], htRoot[2], htRoot[3],
       Value.constant 32 shape4]
  let candVk ← compressTrunc 6 (by decide) iv vkBlk (Value.constant 64 0)
    (Value.constant 32 64) (Value.constant 32 FLAGS_UNKEYED_SINGLE)
  for k in List.finRange 6 do assertEqual candVk[k] vk6[k]

/-- Combined `Fold11` + `H_VK` chip (`1,024` words / `1,024` gates). -/
def chipFold11AndVK (shape4 : Nat) : Template InputsFold11AndVK Unit :=
  Template.of "blincsFold11AndVK" (compressFold11AndVK shape4)

end Gadgets.Blincs
