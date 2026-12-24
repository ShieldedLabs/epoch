import Epoch.Gadgets.BlincsCompression
import Epoch.Gadgets.Swap

/-!
# Pooled 89-call WOTS-MT verifier with 0-AND 1-hot CNS unranking and 64-element Beneš routing

Option 3 + Design X `WOTS-MT` (`w = 5, L = 64, S = 89`) decodes each 16-byte message digest into
64 chain step counts `v[0..64] ∈ {0, 1, 2, 3, 4}` with fixed multiplicities `(23, 14, 12, 9, 6)`
and exact total step sum `14·1 + 12·2 + 9·3 + 6·4 = 89`.

A naive circuit executing up to 4 conditional compressions per chain would require `4 × 64 = 256`
compressions per layer (`768` across 3 layers). Instead, `wotsVerifyLayer` achieves the exact
theoretical minimum of **89** `chip16Out16` compressions per layer (`267` across 3 layers, saving
`501` full compressions) via three circuit-level mechanisms:

1. **Zero-division 1-hot CNS unranking**: for each of the four combinadic slices `(64, 23)`,
   `(41, 14)`, `(27, 12)`, `(15, 9)`, the witness provides prefix-monotone indicator vectors
   `pref[j]` (`0^d 1^{W-d}`). Exact 1-hotness and strict subset monotonicity cost one
   `assertAndZero` each, while every binomial coefficient `C(j + d_j, j + 1)` and position
   `p_j = j + d_j` is extracted by a **0-AND linear XOR** and checked without overflow against the
   digest slice `r_b` at width `bw + 1`.
2. **Exact 89-call pooled chain evaluation**: the 64 signature elements are partitioned into five
   fixed-step buckets (`23 × 0`, `14 × 1`, `12 × 2`, `9 × 3`, `6 × 4` = 89 `chip16Out16` calls).
3. **64-element 11-stage Beneš permutation network**: routes `(endpoint, chainIdx, availPos, therm)`
   from bucket order into canonical chain order `c = 0..63`, asserts `routedIdx[c] = c`, checks
   running availability positions `pos1/pos2/pos3` against `routedPos[c]`, and feeds the 64
   canonical endpoints into 21-call `QuadFold64` (`chip64Out16`).
-/

namespace Gadgets.Blincs

open Arithmetization

/-! ## Design X zero-AND tweak builders (Volatile `H ≤ 40`, `hi6 = 0`) -/

/-- Design X `WOTS_CHAIN` tweak (`tag = 0`, `step ∈ 0..3`):
`(1 << 54) | (layer << 49) | (pos << 8) | (chain << 2) | step`. Zero AND gates. -/
def tweakWotsChain (layer : Value 2) (pos : Value 40) (chain : Value 6) (step : Nat) : Value 64 :=
  let base := Value.constant 64 ((1 <<< 54) ||| step)
  base.xor (layer.raise 49 64) |>.xor (pos.raise 8 64) |>.xor (chain.raise 2 64)

/-- Design X `WOTS_FOLD` (`QuadFold64`) tweak (`tag = 2`, `st ∈ 0..20`):
`(1 << 54) | (2 << 51) | (layer << 49) | (pos << 9) | st`. Zero AND gates. -/
def tweakWotsFold (layer : Value 2) (pos : Value 40) (st : Nat) : Value 64 :=
  let base := Value.constant 64 ((1 <<< 54) ||| (2 <<< 51) ||| st)
  base.xor (layer.raise 49 64) |>.xor (pos.raise 9 64)

/-- Design X `FORS_LEAF` tweak (`role = 2`, `tree ∈ 0..10`):
`(2 << 56) | (j << 16) | (tree << 12) | leaf`. Zero AND gates. -/
def tweakForsLeaf (j : Value 40) (tree : Nat) (leaf : Value 12) : Value 64 :=
  let base := Value.constant 64 ((2 <<< 56) ||| (tree <<< 12))
  base.xor (j.raise 16 64) |>.xor (leaf.raise 0 64)

/-- Design X `FORS_NODE` tweak (`role = 3`, `h ∈ 1..12`, `u` of width `12 - h`):
`(3 << 56) | (j << 16) | (tree << 12) | ((1 << (12 - h)) | u)`. Zero AND gates. -/
def tweakForsNode (j : Value 40) (tree h : Nat) (u : Value (12 - h)) : Value 64 :=
  let base := Value.constant 64 ((3 <<< 56) ||| (tree <<< 12) ||| (1 <<< (12 - h)))
  base.xor (j.raise 16 64) |>.xor (u.raise 0 64)

/-- Design X `FORS_FOLD` (`Fold11`) tweak (`tag = 3`, `st ∈ 0..3`):
`(1 << 54) | (3 << 51) | (j << 4) | st`. Zero AND gates. -/
def tweakForsFold (j : Value 40) (st : Nat) : Value 64 :=
  let base := Value.constant 64 ((1 <<< 54) ||| (3 <<< 51) ||| st)
  base.xor (j.raise 4 64)

/-- Design X `HT_NODE` binary-heap tweak (`tag = 4`, `h ∈ 1..hl`, Volatile `H ≤ 40`):
`(1 << 54) | (4 << 51) | (layer << 40) | (tree << hl) | (1 << (hl - h)) | u`. Zero AND gates. -/
def tweakHtNode (layer hl h : Nat) (tree : Value (40 - hl)) (u : Value (hl - h)) : Value 64 :=
  let base := Value.constant 64 ((1 <<< 54) ||| (4 <<< 51) ||| (layer <<< 40) ||| (1 <<< (hl - h)))
  base.xor (tree.raise hl 64) |>.xor (u.raise 0 64)

/-! ## Pure binomial and combinadic helpers (compile-time tables & witness generation) -/

/-- Exact binomial coefficient `C(x, m)`. -/
def comb (x m : Nat) : Nat :=
  if m > x then 0
  else
    let mp := min m (x - m)
    (List.range mp).foldl (fun acc i => acc * (x - mp + i + 1) / (i + 1)) 1

/-- Unranks `r < C(n, k)` into a strictly increasing list of `k` positions in `0..n`. -/
def unrankComb (n k r : Nat) : Array Nat := Id.run do
  let mut out := Array.replicate k 0
  let mut rem := r
  let mut top := n - 1
  for step in [0:k] do
    let j := k - 1 - step
    let m := j + 1
    let mut x := top
    let mut c := comb x m
    for _ in [0:n] do
      if c > rem then
        if x ≥ m then
          c := c * (x - m) / x
          x := x - 1
    out := out.set! j x
    rem := rem - c
    if j > 0 && x > 0 then top := x - 1
  return out

/-- Pure `WOTS_MT_Unrank` on four 32-bit digest words: returns the 64 chain digits `v[0..64]`
and the four strictly increasing subset position arrays `(p0, p1, p2, p3)`. -/
def wotsMtUnrankWords (d : Vector Nat 4) :
    Array Nat × Array Nat × Array Nat × Array Nat × Array Nat := Id.run do
  let lo := d[0] + (d[1] <<< 32)
  let hi := d[2] + (d[3] <<< 32)
  let r0 := lo % (1 <<< 57)
  let r1 := ((lo >>> 57) ||| (hi <<< 7)) % (1 <<< 35)
  let r2 := (hi >>> 28) % (1 <<< 24)
  let r3 := (hi >>> 52) % (1 <<< 12)
  let p0 := unrankComb 64 23 r0
  let p1 := unrankComb 41 14 r1
  let p2 := unrankComb 27 12 r2
  let p3 := unrankComb 15 9 r3
  let mut avail := Array.range 64
  let mut v := Array.replicate 64 4
  for (digit, ps) in [(0, p0), (1, p1), (2, p2), (3, p3)] do
    let mut nextAvail : Array Nat := #[]
    let mut pi := 0
    for read in [0:avail.size] do
      if pi < ps.size && read == ps[pi]! then
        v := v.set! avail[read]! digit
        pi := pi + 1
      else
        nextAvail := nextAvail.push avail[read]!
    avail := nextAvail
  return (v, p0, p1, p2, p3)

/-- Encodes a single offset `d < W` as its prefix-monotone bitmask `0^d 1^{W - d}` (`W` bits). -/
def prefixMask (W d : Nat) : Nat :=
  ((1 <<< (W - d)) - 1) <<< d

/-! ## Zero-AND 1-hot CNS linear extraction and verification gadget -/

/-- Evaluates `f(d)` at zero AND gates from a verified prefix-monotone `W`-bit vector
`pref = 0^d 1^{W - d}` (`pref[W - 1] = 1`), using the telescoping identity
`f(d) = f(W - 1) ⊕ ⨁_{x = 0}^{W - 2} pref[x] · (f(x) ⊕ f(x + 1))`. -/
def linearFromPrefix {W : Nat} (pref : Value W) (outWidth : Nat) (f : Nat → Nat) :
    Value outWidth :=
  if W = 0 then Value.constant outWidth 0
  else
    let init := Value.constant outWidth (f (W - 1))
    (List.range (W - 1)).foldl (fun acc x =>
      let diff := (f x) ^^^ (f (x + 1))
      if diff == 0 then acc
      else
        let bit := pref.slice x 1
        (List.range outWidth).foldl (fun a b =>
          if diff.testBit b then a.xor (bit.raise b outWidth) else a) acc) init

/-- Verifies one combinadic slice `(n, k)` against target rank `target` (`bw` bits, checked at
width `bw + 1` to exclude modular overflow). Witnesses `k` prefix-monotone `W`-bit indicators
(`W = n - k + 1`) and returns the verified `k` strictly increasing 6-bit positions `p_0..p_{k-1}`
in `0..n`. -/
def verifyCnsSlice (n k bw : Nat) (target : Value bw) : CircuitM (Vector (Value 6) k) := do
  let W := n - k + 1
  let target ← own target
  align true true
  let prefs : Vector (Value W) k ← Vector.ofFnM fun _ => privateInput W
  -- Verify each `pref[j]` is prefix-monotone with top bit 1 (exact 1-hot offset `d_j < W`).
  for j in List.finRange k do
    assertZero ((prefs[j].slice (W - 1) 1).xor (Value.constant 1 1))
    if hW : 1 < W then
      let lo := prefs[j].slice 0 (W - 1)
      let hiNot := (prefs[j].slice 1 (W - 1)).xor (Value.constant (W - 1) (2 ^ (W - 1) - 1))
      assertAndZero lo hiNot
  -- Verify `d_0 ≤ d_1 ≤ ... ≤ d_{k-1}` (equivalently `p_0 < p_1 < ... < p_{k-1}`).
  let onesW := Value.constant W (2 ^ W - 1)
  for j in List.range (k - 1) do
    if h1 : j + 1 < k then
      assertAndZero prefs[j + 1] (prefs[j].xor onesW)
  -- Sum `C(j + d_j, j + 1)` at width `bw + 1` (guaranteed `< 2^(bw + 1)`, zero wrap!).
  let sumW := bw + 1
  let terms : Vector (Value sumW) k :=
    Vector.ofFn fun j : Fin k => linearFromPrefix prefs[j] sumW (fun x => comb (j.val + x) (j.val + 1))
  let mut acc : Value sumW := terms[0]!
  for j in List.range (k - 1) do
    if h1 : j + 1 < k then
      acc ← wrappingAdd acc terms[j + 1]
  assertEqual acc (target.raise 0 sumW)
  return Vector.ofFn fun j : Fin k => linearFromPrefix prefs[j] 6 (fun x => j.val + x)

/-! ## 64-element 11-stage Beneš permutation network (circuit + pure 2-coloring router) -/

/-- One wire carried through the 64-element Beneš permutation network:
- `node`: 128-bit WOTS chain endpoint (`4 × 32` bits),
- `tag`: 16-bit packed metadata `chainIdx[5:0] | availPos[11:6] | therm[15:12]`. -/
structure BenesWire where
  /-- 128-bit WOTS chain endpoint. -/
  node : Vector (Value 32) 4
  /-- Packed `(chainIdx : 6b, availPos : 6b, therm : 4b)`. -/
  tag : Value 16

instance : Inhabited BenesWire := ⟨{ node := Vector.replicate 4 default, tag := default }⟩

/-- Packs `(chainIdx : 6b, availPos : 6b, therm : 4b)` into one 16-bit wire at zero AND gates. -/
def packBenesTag (chainIdx availPos : Value 6) (therm : Nat) : Value 16 :=
  (chainIdx.raise 0 16).xor (availPos.raise 6 16) |>.xor (Value.constant 16 (therm <<< 12))

/-- Swaps `k` pairs of `BenesWire` controlled by `k` private 1-bit switch flags, packing all
`k × 128`-bit node swaps and all `k × 16`-bit metadata swaps densely with zero alignment waste. -/
def swapBenesPairs {k : Nat} (xs ys : Vector BenesWire k) :
    CircuitM (Vector BenesWire k × Vector BenesWire k) := do
  let bits ← Vector.ofFnM (n := k) fun _ => privateInput 1
  align true true
  let nodes ← Vector.ofFnM fun i : Fin k => do
    let b := bits[i]
    let x := xs[i].node
    let y := ys[i].node
    let left ← Vector.ofFnM fun w : Fin 4 => commit 32 (.mux b.term x[w].term y[w].term)
    let _ ← Vector.ofFnM fun w : Fin 4 =>
      pushRow (b.broadcast 32) (x[w].xor y[w]) (left[w].xor x[w])
    let right := Vector.ofFn fun w : Fin 4 => (x[w].xor y[w]).xor left[w]
    return (left, right)
  align true true
  let tags ← Vector.ofFnM fun i : Fin k => do
    let b := bits[i]
    let x := xs[i].tag
    let y := ys[i].tag
    let left ← commit 16 (.mux b.term x.term y.term)
    pushRow (b.broadcast 16) (x.xor y) (left.xor x)
    return (left, (x.xor y).xor left)
  let outL := Vector.ofFn fun i : Fin k => ({ node := nodes[i].1, tag := tags[i].1 } : BenesWire)
  let outR := Vector.ofFn fun i : Fin k => ({ node := nodes[i].2, tag := tags[i].2 } : BenesWire)
  return (outL, outR)

/-- Recursive `2 ^ m`-wire Beneš permutation network (`m = 6` gives 64 wires, 11 stages, 352
switches). Order of private switch bits matches `benesRoute` bit-for-bit. -/
def benesRec : (m : Nat) → Vector BenesWire (2 ^ m) → CircuitM (Vector BenesWire (2 ^ m))
  | 0, ws => pure ws
  | 1, ws => do
    let (l, r) ← swapBenesPairs #v[ws[0]] #v[ws[1]]
    return #v[l[0], r[0]]
  | m + 2, ws => do
    let half := 2 ^ (m + 1)
    have h2 : 2 * half = 2 ^ (m + 2) := by simp [half, Nat.pow_succ]; omega
    let evens : Vector BenesWire half := Vector.ofFn fun k => ws[2 * k.val]'(by omega)
    let odds  : Vector BenesWire half := Vector.ofFn fun k => ws[2 * k.val + 1]'(by omega)
    let (topIn, botIn) ← swapBenesPairs evens odds
    let topOut ← benesRec (m + 1) topIn
    let botOut ← benesRec (m + 1) botIn
    let (outE, outO) ← swapBenesPairs topOut botOut
    return Vector.ofFn fun i : Fin (2 ^ (m + 2)) =>
      if i.val % 2 == 0 then outE[i.val / 2]'(by omega)
      else outO[i.val / 2]'(by omega)

/-- Pure recursive Opferman–Tsao-Wu 2-coloring router for `benesRec m`: given permutation
`perm[i] = destination` of size `2 ^ m`, returns the exact list of `0/1` switch bits in the exact
order consumed by `benesRec m`. Total (structurally recursive on `m`). -/
def benesRoute : (m : Nat) → Array Nat → List Nat
  | 0, _ => []
  | 1, perm => [if perm.getD 0 0 == 0 then 0 else 1]
  | m + 2, perm => Id.run do
    let n := 2 ^ (m + 2)
    let half := n / 2
    -- Build inverse permutation `inv[dst] = src`.
    let mut inv := Array.replicate n 0
    for i in [0:n] do
      let dst := perm.getD i 0
      if dst < n then inv := inv.set! dst i
    -- Bipartite 2-coloring: `col[u] ∈ {0 (top), 1 (bot)}`, `-1` represented by `2`.
    let mut col := Array.replicate n 2
    for start in [0:n] do
      if col.getD start 2 == 2 then
        let mut u := start
        col := col.set! u 0
        for _ in [0:n] do
          let v := perm.getD u 0
          let vPartner := v ^^^ 1
          let u2 := inv.getD vPartner 0
          let c2 := 1 - col.getD u 0
          col := col.set! u2 c2
          let u3 := u2 ^^^ 1
          if col.getD u3 2 == 2 then
            col := col.set! u3 (1 - c2)
            u := u3
          else
            break
    let mut inSw : List Nat := []
    let mut topPerm := Array.replicate half 0
    let mut botPerm := Array.replicate half 0
    for k in [0:half] do
      let sw := if col.getD (2 * k) 0 == 1 then 1 else 0
      inSw := inSw ++ [sw]
      let srcTop := if sw == 1 then 2 * k + 1 else 2 * k
      let srcBot := if sw == 1 then 2 * k else 2 * k + 1
      topPerm := topPerm.set! k (perm.getD srcTop 0 / 2)
      botPerm := botPerm.set! k (perm.getD srcBot 0 / 2)
    let mut outSw : List Nat := []
    for q in [0:half] do
      let srcEven := inv.getD (2 * q) 0
      let sw := if col.getD srcEven 0 == 1 then 1 else 0
      outSw := outSw ++ [sw]
    return inSw ++ benesRoute (m + 1) topPerm ++ benesRoute (m + 1) botPerm ++ outSw

/-! ## 21-call `QuadFold64` and pooled 89-call `wotsVerifyLayer` chip -/

/-- Concatenates four 128-bit nodes into one 64-byte (`16 × 32`-bit) block at zero AND gates. -/
def pack4Nodes (a b c d : Vector (Value 32) 4) : Vector (Value 32) 16 :=
  #v[a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3],
     c[0], c[1], c[2], c[3], d[0], d[1], d[2], d[3]]

/-- Stores a 4-word (`16`-byte) chip output consecutively in the caller's own frame so it obeys
`Export.lean`'s single-frame contiguous return rule. -/
def ownNode (v : Vector (Value 32) 4) : CircuitM (Vector (Value 32) 4) := do
  align true false
  Vector.ofFnM fun i : Fin 4 => own v[i]

/-- Stores two 4-word outputs of `chip16x2Out16` consecutively (8 adjacent words) in the caller's
own frame so `Export.lean`'s single-frame contiguous return rule is satisfied with zero errors. -/
def ownNode2 (p : Vector (Value 32) 4 × Vector (Value 32) 4) :
    CircuitM (Vector (Value 32) 4 × Vector (Value 32) 4) := do
  align true false
  let a ← Vector.ofFnM fun i : Fin 4 => own p.1[i]
  let b ← Vector.ofFnM fun i : Fin 4 => own p.2[i]
  return (a, b)

/-- Stores three 4-word outputs of `chip32x3Out16` consecutively (12 adjacent words) in the caller's
own frame. -/
def ownNode3 (t : Vector (Value 32) 4 × Vector (Value 32) 4 × Vector (Value 32) 4) :
    CircuitM (Vector (Value 32) 4 × Vector (Value 32) 4 × Vector (Value 32) 4) := do
  align true false
  let a ← Vector.ofFnM fun i : Fin 4 => own t.1[i]
  let b ← Vector.ofFnM fun i : Fin 4 => own t.2.1[i]
  let c ← Vector.ofFnM fun i : Fin 4 => own t.2.2[i]
  return (a, b, c)

/-- Evaluates an independent batch of 16-byte `thash(P, ·)` calls in pairs using `chip16x2Out16`
(`128` `w64` words per call), with at most one trailing `chip16Out16` if the batch size is odd. -/
def runBatch16 (pubKey : Vector (Value 32) 8) (p16 : PrecompP16)
    (items : Array (Vector (Value 32) 4 × Value 64)) :
    CircuitM (Array (Vector (Value 32) 4)) := do
  let mut out : Array (Vector (Value 32) 4) := Array.emptyWithCapacity items.size
  let pairs := items.size / 2
  for k in List.range pairs do
    let (a, b) ← call chip16x2Out16 (p16, items[2 * k]!, items[2 * k + 1]!)
    let (a, b) ← ownNode2 (a, b)
    out := out.push a
    out := out.push b
  if items.size % 2 == 1 then
    let last := items[2 * pairs]!
    let a ← call chip16Out16 (pubKey, last.1, last.2)
    let a ← ownNode a
    out := out.push a
  return out

/-- Evaluates an independent batch of 32-byte `thash(P, ·)` calls in triples using `chip32x3Out16`
(`171` `w64` words per call), handling any 1 or 2 trailing items with `chip32Out16`. -/
def runBatch32 (pubKey : Vector (Value 32) 8) (p32 : PrecompP32)
    (items : Array (Vector (Value 32) 8 × Value 64)) :
    CircuitM (Array (Vector (Value 32) 4)) := do
  let mut out : Array (Vector (Value 32) 4) := Array.emptyWithCapacity items.size
  let triples := items.size / 3
  for k in List.range triples do
    let res ← call chip32x3Out16
      (p32, items[3 * k]!, items[3 * k + 1]!, items[3 * k + 2]!)
    let (a, b, c) ← ownNode3 res
    out := out.push a
    out := out.push b
    out := out.push c
  for rem in List.range (items.size % 3) do
    let it := items[3 * triples + rem]!
    let a ← call chip32Out16 (pubKey, it.1, it.2)
    let a ← ownNode a
    out := out.push a
  return out

/-- 21-call `QuadFold64` (`64 -> 16 -> 4 -> 1`) using `chip64Out16` and zero-AND Design X tweaks. -/
def quadFold64 (pubKey : Vector (Value 32) 8) (layer : Value 2) (pos : Value 40)
    (ends : Vector (Vector (Value 32) 4) 64) : CircuitM (Vector (Value 32) 4) := do
  let mid16 ← Vector.ofFnM fun i : Fin 16 => do
    let blk := pack4Nodes ends[4 * i.val] ends[4 * i.val + 1] ends[4 * i.val + 2] ends[4 * i.val + 3]
    let out ← call chip64Out16 (pubKey, blk, tweakWotsFold layer pos i.val)
    ownNode out
  let mid4 ← Vector.ofFnM fun i : Fin 4 => do
    let blk := pack4Nodes mid16[4 * i.val] mid16[4 * i.val + 1] mid16[4 * i.val + 2] mid16[4 * i.val + 3]
    let out ← call chip64Out16 (pubKey, blk, tweakWotsFold layer pos (16 + i.val))
    ownNode out
  let root ← call chip64Out16
    (pubKey, pack4Nodes mid4[0] mid4[1] mid4[2] mid4[3], tweakWotsFold layer pos 20)
  ownNode root

/-- Runs `steps` consecutive `chip16Out16` chain compressions starting from `startStep` (`0..3`),
storing each intermediate output in the caller's frame. -/
def runChainSteps (pubKey : Vector (Value 32) 8) (layer : Value 2) (pos : Value 40)
    (chain : Value 6) (startNode : Vector (Value 32) 4) (startStep : Nat) :
    (steps : Nat) → CircuitM (Vector (Value 32) 4)
  | 0 => pure startNode
  | s + 1 => do
    let nxt ← call chip16Out16
      (pubKey, startNode, tweakWotsChain layer pos chain startStep)
    let nxt ← ownNode nxt
    runChainSteps pubKey layer pos chain nxt (startStep + 1) s

/-- Inputs to the reusable pooled 89-call `wotsVerifyLayer` chip:
`(pubKey : 8×32b, p16 : PrecompP16, digest : 4×32b, layer : 2b, pos : 40b)`. -/
abbrev WotsLayerInputs :=
  Vector (Value 32) 8 × PrecompP16 × Vector (Value 32) 4 × Value 2 × Value 40

/-- Pooled 89-call `WOTS_VerifyPK` program:
1. Extracts `(r0 : 57b, r1 : 35b, r2 : 24b, r3 : 12b)` from `digest` at zero AND gates.
2. Verifies the four CNS subsets `(p0 : 23, p1 : 14, p2 : 12, p3 : 9)` via `verifyCnsSlice`.
3. Witnesses 64 `(chainIdx, sigNode)` pairs in fixed-step bucket order `(23×0, 14×1, 12×2, 9×3, 6×4)`
   and executes the exact **89** compressions in 4 lockstep waves (`40 + 28 + 14 + 6 = 88` via
   `44` calls of `chip16x2Out16` plus `1` call of `chip16Out16`).
4. Routes all 64 `(endpoint, chainIdx, availPos, therm)` wires through `benesRec 6`.
5. Checks `routedIdx[c] == c` and running availability positions `pos1/pos2/pos3` against
   `routedPos[c]` for every `c ∈ 0..63`.
6. Folds the 64 canonical endpoints with 21-call `quadFold64`. -/
def wotsVerifyLayerProgram (inputs : WotsLayerInputs) : CircuitM (Vector (Value 32) 4) := do
  let (pubKey, p16, digest, layer, pos) := inputs
  -- Zero-AND extraction of `(r0 : 57b, r1 : 35b, r2 : 24b, r3 : 12b)` from 128-bit `digest`.
  let r0 : Value 57 := (digest[0].raise 0 57).xor (digest[1].place 0 25 32 57)
  let r1 : Value 35 := (digest[1].place 25 7 0 35).xor (digest[2].place 0 28 7 35)
  let r2 : Value 24 := (digest[2].place 28 4 0 24).xor (digest[3].place 0 20 4 24)
  let r3 : Value 12 := digest[3].slice 20 12

  let p0 ← verifyCnsSlice 64 23 57 r0
  let p1 ← verifyCnsSlice 41 14 35 r1
  let p2 ← verifyCnsSlice 27 12 24 r2
  let p3 ← verifyCnsSlice 15 9 12 r3

  -- Witness all 64 `(chainIdx, sigNode)` pairs in bucket order `(23, 14, 12, 9, 6)`.
  let rawB0 ← Vector.ofFnM fun _ : Fin 23 => do return (← privateInput 6, ← privateInputs 4 32)
  let rawB1 ← Vector.ofFnM fun _ : Fin 14 => do return (← privateInput 6, ← privateInputs 4 32)
  let rawB2 ← Vector.ofFnM fun _ : Fin 12 => do return (← privateInput 6, ← privateInputs 4 32)
  let rawB3 ← Vector.ofFnM fun _ : Fin 9  => do return (← privateInput 6, ← privateInputs 4 32)
  let rawB4 ← Vector.ofFnM fun _ : Fin 6  => do return (← privateInput 6, ← privateInputs 4 32)

  -- Execute all 89 WOTS chain steps in 4 lockstep waves (`44` `chip16x2Out16` + `1` `chip16Out16`).
  -- Wave 0 (40 calls -> 20 × chip16x2): b4@0 (6), b3@1 (9), b2@2 (12), b1[0..13]@3 (13).
  let mut w0 : Array (Vector (Value 32) 4 × Value 64) := #[]
  for i in List.finRange 6  do w0 := w0.push (rawB4[i].2, tweakWotsChain layer pos rawB4[i].1 0)
  for i in List.finRange 9  do w0 := w0.push (rawB3[i].2, tweakWotsChain layer pos rawB3[i].1 1)
  for i in List.finRange 12 do w0 := w0.push (rawB2[i].2, tweakWotsChain layer pos rawB2[i].1 2)
  for i in List.range 13    do w0 := w0.push (rawB1[i]!.2, tweakWotsChain layer pos rawB1[i]!.1 3)
  let rW0 ← runBatch16 pubKey p16 w0

  -- Wave 1 (28 calls -> 14 × chip16x2): b4@1 (6), b3@2 (9), b2@3 (12), b1[13]@3 (1).
  let mut w1 : Array (Vector (Value 32) 4 × Value 64) := #[]
  for i in List.finRange 6  do w1 := w1.push (rW0[i.val]!, tweakWotsChain layer pos rawB4[i].1 1)
  for i in List.finRange 9  do w1 := w1.push (rW0[6 + i.val]!, tweakWotsChain layer pos rawB3[i].1 2)
  for i in List.finRange 12 do w1 := w1.push (rW0[15 + i.val]!, tweakWotsChain layer pos rawB2[i].1 3)
  w1 := w1.push (rawB1[13].2, tweakWotsChain layer pos rawB1[13].1 3)
  let rW1 ← runBatch16 pubKey p16 w1

  -- Wave 2 (14 calls -> 7 × chip16x2): b4@2 (6), b3[0..8]@3 (8).
  let mut w2 : Array (Vector (Value 32) 4 × Value 64) := #[]
  for i in List.finRange 6 do w2 := w2.push (rW1[i.val]!, tweakWotsChain layer pos rawB4[i].1 2)
  for i in List.range 8   do w2 := w2.push (rW1[6 + i]!, tweakWotsChain layer pos rawB3[i]!.1 3)
  let rW2 ← runBatch16 pubKey p16 w2

  -- Wave 3 (7 calls -> 3 × chip16x2 + 1 × chip16): b4@3 (6), b3[8]@3 (1).
  let mut w3 : Array (Vector (Value 32) 4 × Value 64) := #[]
  for i in List.finRange 6 do w3 := w3.push (rW2[i.val]!, tweakWotsChain layer pos rawB4[i].1 3)
  w3 := w3.push (rW1[14]!, tweakWotsChain layer pos rawB3[8].1 3)
  let rW3 ← runBatch16 pubKey p16 w3

  let b0 ← Vector.ofFnM fun i : Fin 23 => do
    return ({ node := rawB0[i].2, tag := ← own (packBenesTag rawB0[i].1 p0[i] 0b0000) } : BenesWire)
  let b1 ← Vector.ofFnM fun i : Fin 14 => do
    let endNode := if i.val < 13 then rW0[27 + i.val]! else rW1[27]!
    return ({ node := endNode, tag := ← own (packBenesTag rawB1[i].1 p1[i] 0b0001) } : BenesWire)
  let b2 ← Vector.ofFnM fun i : Fin 12 => do
    return ({ node := rW1[15 + i.val]!, tag := ← own (packBenesTag rawB2[i].1 p2[i] 0b0011) } : BenesWire)
  let b3 ← Vector.ofFnM fun i : Fin 9 => do
    let endNode := if i.val < 8 then rW2[6 + i.val]! else rW3[6]!
    return ({ node := endNode, tag := ← own (packBenesTag rawB3[i].1 p3[i] 0b0111) } : BenesWire)
  let b4 ← Vector.ofFnM fun i : Fin 6 => do
    return ({ node := rW3[i.val]!, tag := ← own (packBenesTag rawB4[i].1 (Value.constant 6 0) 0b1111) } : BenesWire)

  let bucketWires : Vector BenesWire 64 := Vector.ofFn fun i : Fin 64 =>
    if h0 : i.val < 23 then b0[i.val]
    else if h1 : i.val < 37 then b1[i.val - 23]
    else if h2 : i.val < 49 then b2[i.val - 37]
    else if h3 : i.val < 58 then b3[i.val - 49]
    else b4[i.val - 58]

  let routed ← benesRec 6 bucketWires

  -- Verify canonical order `routedIdx[c] = c` and exact CNS availability positions `pos1/pos2/pos3`.
  let mut pos1 : Value 6 := Value.constant 6 0
  let mut pos2 : Value 6 := Value.constant 6 0
  let mut pos3 : Value 6 := Value.constant 6 0
  let one1 := Value.constant 1 1
  for c in List.finRange 64 do
    let m := routed[c].tag
    let cIdx := m.slice 0 6
    let aPos := m.slice 6 6
    let ge1  := m.slice 12 1
    let ge2  := m.slice 13 1
    let ge3  := m.slice 14 1
    let ge4  := m.slice 15 1
    assertEqual cIdx (Value.constant 6 c.val)
    let is0 := ge1.xor one1
    let is1 := ge1.xor ge2
    let is2 := ge2.xor ge3
    let is3 := ge3.xor ge4
    assertAndZero (is0.broadcast 6) (aPos.xor (Value.constant 6 c.val))
    assertAndZero (is1.broadcast 6) (aPos.xor pos1)
    assertAndZero (is2.broadcast 6) (aPos.xor pos2)
    assertAndZero (is3.broadcast 6) (aPos.xor pos3)
    if c.val + 1 < 64 then
      pos1 ← wrappingAdd pos1 (ge1.raise 0 6)
      pos2 ← wrappingAdd pos2 (ge2.raise 0 6)
      pos3 ← wrappingAdd pos3 (ge3.raise 0 6)

  let ends : Vector (Vector (Value 32) 4) 64 := Vector.ofFn fun c : Fin 64 => routed[c].node
  quadFold64 pubKey layer pos ends

/-- Reusable chip template for one pooled 89-call `WOTS-MT` layer (`89` `chip16Out16` + `21`
`chip64Out16` = `110` compressions per layer). -/
def wotsVerifyLayer : Template WotsLayerInputs (Vector (Value 32) 4) :=
  Template.of "blincsWotsVerifyLayer" wotsVerifyLayerProgram

/-- Computes the exact private inputs consumed by one call of `wotsVerifyLayer`, given the 4-word
`digest` and the 64 raw 16-byte (`4 × 32`-bit) WOTS signature elements `sigNodes[0..64]`. -/
def wotsLayerPrivateInputs (digest : Vector Nat 4) (sigNodes : Array (Vector Nat 4)) :
    List Nat := Id.run do
  let (v, p0, p1, p2, p3) := wotsMtUnrankWords digest
  let mut ps : List Nat := []
  -- 1. Prefix-monotone witnesses for the 4 CNS slices.
  for (n, k, arr) in [(64, 23, p0), (41, 14, p1), (27, 12, p2), (15, 9, p3)] do
    let W := n - k + 1
    for j in [0:k] do
      let d := arr.getD j 0 - j
      ps := ps ++ [prefixMask W d]
  -- 2. Bucket-ordered `(chainIdx, sigNode)` pairs + permutation `perm[bucketSlot] = chainIdx`.
  let mut perm := Array.replicate 64 0
  let mut slot := 0
  for digit in [0:5] do
    for c in [0:64] do
      if v.getD c 4 == digit then
        perm := perm.set! slot c
        let node := sigNodes.getD c (Vector.replicate 4 0)
        ps := ps ++ [c, node[0], node[1], node[2], node[3]]
        slot := slot + 1
  -- 3. 352 Beneš switch bits routing `bucketSlot -> chainIdx`.
  ps := ps ++ benesRoute 6 perm
  return ps

end Gadgets.Blincs
