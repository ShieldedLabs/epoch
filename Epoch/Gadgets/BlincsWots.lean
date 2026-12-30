import Epoch.Gadgets.BlincsCompression
import Epoch.Gadgets.Route
import Epoch.Gadgets.Swap

/-!
# Pooled 89-call WOTS-MT verifier with 0-AND 1-hot CNS unranking and Epoch `Route` Beneš network

Option 3 + Design X `WOTS-MT` (`w = 5, L = 64, S = 89`) decodes each 16-byte message digest into
64 chain step counts `v[0..64] ∈ {0, 1, 2, 3, 4}` with fixed multiplicities `(23, 14, 12, 9, 6)`
and exact total step sum `14·1 + 12·2 + 9·3 + 6·4 = 89`.

`wotsVerifyLayer` achieves the exact theoretical minimum of **89** compressions per layer via:

1. **Zero-division 1-hot CNS unranking**: for each of the four combinadic slices `(64, 23)`,
   `(41, 14)`, `(27, 12)`, `(15, 9)`, the witness provides prefix-monotone indicator vectors
   `pref[j]` (`0^d 1^{W-d}`). Exact 1-hotness and strict subset monotonicity cost one
   `assertAndZero` each, while every binomial coefficient `C(j + d_j, j + 1)` and position
   `p_j = j + d_j` is extracted by a **0-AND linear XOR** and checked without overflow against the
   digest slice `r_b` at width `bw + 1`.
2. **Exact 89-call pooled chain evaluation**: the 64 signature elements are partitioned into five
   fixed-step buckets (`23 × 0`, `14 × 1`, `12 × 2`, `9 × 3`, `6 × 4` = 89 `chip16x2Out16` calls).
3. **Epoch-native `Gadgets.route` 64-element Beneš network**: routes `(endpoint, packedTag)` items
   (`5 × 32`-bit words) from bucket order into canonical chain order `c = 0..63` through Epoch's
   own proved switching-network template (`Epoch.Gadgets.Route.network`, inheriting permutation
   soundness from `Epoch.Proofs.Gadgets.Route`), asserts `routedIdx[c] = c`, verifies running
   availability positions `pos1/pos2/pos3` against `routedPos[c]`, and folds the 64 canonical
   endpoints with 21-call `QuadFold64` (`chip64x5Out16` + `chip64Out16`).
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

/-! ## 64-element Beneš network over Epoch's proved `Gadgets.route` -/

/-- One item carried through Epoch's `Gadgets.route` network (`5 × 32`-bit words):
4 words for the 128-bit WOTS endpoint followed by 1 word holding the 16-bit packed metadata
`chainIdx[5:0] | availPos[11:6] | therm[15:12]` in its low 16 bits. -/
abbrev RouteItem := Vector (Value 32) 5

/-- Packs `(chainIdx : 6b, availPos : 6b, therm : 4b)` into one 32-bit wire at zero AND gates. -/
def packBenesTag (chainIdx availPos : Value 6) (therm : Nat) : Value 32 :=
  (chainIdx.raise 0 32).xor (availPos.raise 6 32) |>.xor (Value.constant 32 (therm <<< 12))

/-- Constructs a 5-word `RouteItem` from a 4-word node and packed tag word. -/
def mkRouteItem (node : Vector (Value 32) 4) (tag : Value 32) : RouteItem :=
  #v[node[0], node[1], node[2], node[3], tag]

/-- Extracts the 4-word 128-bit node from a `RouteItem`. -/
def RouteItem.node (x : RouteItem) : Vector (Value 32) 4 :=
  #v[x[0], x[1], x[2], x[3]]

/-- Extracts the packed tag word from a `RouteItem`. -/
def RouteItem.tag (x : RouteItem) : Value 32 := x[4]

/-- Switches of the Beneš network on `2 ^ k` positions starting at `base`
(`(2 k - 1) 2 ^ (k - 1)` switches; `k = 6` gives 64 positions and 352 switches). -/
def benesSwitches : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | 1, base => [(base, base + 1)]
  | k + 2, base =>
    let h := 2 ^ (k + 1)
    let column := (List.range h).map fun i => (base + i, base + h + i)
    column ++ benesSwitches (k + 1) base ++ benesSwitches (k + 1) (base + h) ++ column

/-- The Beneš `Gadgets.Network` on `2 ^ k` positions, inheriting permutation soundness from
`Epoch.Proofs.Gadgets.Route` for every `k`. -/
def benesNetwork (k : Nat) : Gadgets.Network (2 ^ k) :=
  (benesSwitches k 0).filterMap fun (a, b) =>
    if h : a < 2 ^ k ∧ b < 2 ^ k then some (⟨a, h.1⟩, ⟨b, h.2⟩) else none

/-- Cycle-walk half assignment for Beneš routing on `2 * h` positions, given `source[dst] = src`. -/
def benesHalves (h : Nat) (source : Array Nat) : Array Bool := Id.run do
  let n := 2 * h
  let mut place := Array.replicate n 0
  for (s, p) in source.zipIdx do place := place.set! s p
  let mut upper : Array (Option Bool) := Array.replicate n none
  for start in [0:n] do
    let mut a := start
    for _ in [0:n] do
      if (upper.getD a none).isNone then
        let pair := (a + h) % n
        upper := (upper.set! a (some false)).set! pair (some true)
        a := source.getD ((place.getD pair 0 + h) % n) 0
  return upper.map (·.getD false)

/-- Pure Beneš switch settings (`0`/`1`) putting `items[source[dst]]` at output position `dst`,
matching `benesNetwork k` and `Gadgets.route` switch-for-switch. -/
def benesSettings : Nat → Array Nat → List Bool
  | 0, _ => []
  | 1, source => [source.getD 0 0 == 1]
  | k + 2, source =>
    let h := 2 ^ (k + 1)
    let upper := benesHalves h source
    let through (half : Bool) := (Array.range h).map fun p =>
      (if upper.getD (source.getD p 0) false == half then source.getD p 0
        else source.getD (p + h) 0) % h
    ((List.range h).map fun i => upper.getD i false) ++ benesSettings (k + 1) (through false) ++
      benesSettings (k + 1) (through true) ++ (List.range h).map fun p =>
        upper.getD (source.getD p 0) false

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
(`128` `w64` words per call), with at most one trailing `chip16PrecompOut16` if the batch size
is odd. -/
def runBatch16 (_pubKey : Vector (Value 32) 8) (p16 : PrecompP16)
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
    let a ← call chip16PrecompOut16 (p16, last.1, last.2)
    let a ← ownNode a
    out := out.push a
  return out

/-- Verifies an independent batch of 32-byte `thash(P, ·)` calls against witnessed expected outputs
using `chip32x7Check` (`146.3` `w64` words/call, `0` caller return copies), falling back to
`chip32x3Check` and `chip32Out16` for any remainder. -/
def checkBatch32 (pubKey : Vector (Value 32) 8) (p32 : PrecompP32)
    (items : Array (Vector (Value 32) 8 × Value 64))
    (expected : Array (Vector (Value 32) 4)) : CircuitM Unit := do
  let sevens := items.size / 7
  for k in List.range sevens do
    let batch : Vector ((Vector (Value 32) 8 × Value 64) × Vector (Value 32) 4) 7 :=
      Vector.ofFn fun i : Fin 7 => (items[7 * k + i.val]!, expected[7 * k + i.val]!)
    call chip32x7Check (p32, batch)
  let remStart := 7 * sevens
  let rem := items.size - remStart
  let triples := rem / 3
  for k in List.range triples do
    let base := remStart + 3 * k
    let batch : Vector ((Vector (Value 32) 8 × Value 64) × Vector (Value 32) 4) 3 :=
      Vector.ofFn fun i : Fin 3 => (items[base + i.val]!, expected[base + i.val]!)
    call chip32x3Check (p32, batch)
  for r in List.range (rem % 3) do
    let idx := remStart + 3 * triples + r
    let it := items[idx]!
    let exp := expected[idx]!
    let a ← call chip32Out16 (pubKey, it.1, it.2)
    let a ← ownNode a
    for w in List.finRange 4 do
      assertEqual a[w] exp[w]

/-- Stores `m` 4-word outputs of a multi-call chip consecutively in the caller's own frame. -/
def ownNodeVec {m : Nat} (vs : Vector (Vector (Value 32) 4) m) :
    CircuitM (Vector (Vector (Value 32) 4) m) := do
  align true false
  Vector.ofFnM fun i : Fin m => Vector.ofFnM fun w : Fin 4 => own vs[i][w]

/-- Evaluates an independent batch of 32-byte `thash(P, ·)` calls in groups of 7 using
`chip32x7Out16` (`146.3` `w64` words/call), falling back to `chip32x3Out16` and `chip32Out16`
for any remainder. -/
def runBatch32 (pubKey : Vector (Value 32) 8) (p32 : PrecompP32)
    (items : Array (Vector (Value 32) 8 × Value 64)) :
    CircuitM (Array (Vector (Value 32) 4)) := do
  let mut out : Array (Vector (Value 32) 4) := Array.emptyWithCapacity items.size
  let sevens := items.size / 7
  for k in List.range sevens do
    let batch : Vector (Vector (Value 32) 8 × Value 64) 7 :=
      Vector.ofFn fun i : Fin 7 => items[7 * k + i.val]!
    let res ← call chip32x7Out16 (p32, batch)
    let res ← ownNodeVec res
    for i in List.finRange 7 do
      out := out.push res[i]
  let remStart := 7 * sevens
  let rem := items.size - remStart
  let triples := rem / 3
  for k in List.range triples do
    let base := remStart + 3 * k
    let res ← call chip32x3Out16
      (p32, items[base]!, items[base + 1]!, items[base + 2]!)
    let (a, b, c) ← ownNode3 res
    out := out.push a
    out := out.push b
    out := out.push c
  for r in List.range (rem % 3) do
    let it := items[remStart + 3 * triples + r]!
    let a ← call chip32Out16 (pubKey, it.1, it.2)
    let a ← ownNode a
    out := out.push a
  return out

/-- Evaluates an independent batch of 64-byte `thash(P, ·)` calls in groups of 5 using
`chip64x5Out16` (`204.8` `w64` words/call), handling trailing `< 5` items with `chip64Out16`. -/
def runBatch64 (pubKey : Vector (Value 32) 8) (p32 : PrecompP32)
    (items : Array (Vector (Value 32) 16 × Value 64)) :
    CircuitM (Array (Vector (Value 32) 4)) := do
  let mut out : Array (Vector (Value 32) 4) := Array.emptyWithCapacity items.size
  let fives := items.size / 5
  for k in List.range fives do
    let batch : Vector (Vector (Value 32) 16 × Value 64) 5 :=
      Vector.ofFn fun i : Fin 5 => items[5 * k + i.val]!
    let res ← call chip64x5Out16 (p32, batch)
    let res ← ownNodeVec res
    for i in List.finRange 5 do
      out := out.push res[i]
  for r in List.range (items.size % 5) do
    let it := items[5 * fives + r]!
    let a ← call chip64Out16 (pubKey, it.1, it.2)
    let a ← ownNode a
    out := out.push a
  return out

/-- 21-call `QuadFold64` (`64 -> 16 -> 4 -> 1`) verifying all 21 64-byte compressions against
witnessed fold nodes via `1 × chip64x11Check + 2 × chip64x5Check` (`4,096` words/layer, zero
return-value copies in `wotsVerifyLayer`). -/
def quadFold64 (p32 : PrecompP32) (layer : Value 2) (pos : Value 40)
    (ends : Vector (Vector (Value 32) 4) 64) : CircuitM (Vector (Value 32) 4) := do
  let mid16 ← Vector.ofFnM fun _ : Fin 16 => privateInputs 4 32
  let mid4  ← Vector.ofFnM fun _ : Fin 4  => privateInputs 4 32
  let root  ← privateInputs 4 32
  let mut checks : Array ((Vector (Value 32) 16 × Value 64) × Vector (Value 32) 4) :=
    Array.emptyWithCapacity 21
  for i in List.finRange 16 do
    let blk := pack4Nodes ends[4 * i.val] ends[4 * i.val + 1] ends[4 * i.val + 2] ends[4 * i.val + 3]
    checks := checks.push ((blk, tweakWotsFold layer pos i.val), mid16[i])
  for i in List.finRange 4 do
    let blk := pack4Nodes mid16[4 * i.val] mid16[4 * i.val + 1] mid16[4 * i.val + 2] mid16[4 * i.val + 3]
    checks := checks.push ((blk, tweakWotsFold layer pos (16 + i.val)), mid4[i])
  checks := checks.push ((pack4Nodes mid4[0] mid4[1] mid4[2] mid4[3], tweakWotsFold layer pos 20), root)
  let b11 : Vector ((Vector (Value 32) 16 × Value 64) × Vector (Value 32) 4) 11 :=
    Vector.ofFn fun i : Fin 11 => checks[i.val]!
  let b5a : Vector ((Vector (Value 32) 16 × Value 64) × Vector (Value 32) 4) 5 :=
    Vector.ofFn fun i : Fin 5 => checks[11 + i.val]!
  let b5b : Vector ((Vector (Value 32) 16 × Value 64) × Vector (Value 32) 4) 5 :=
    Vector.ofFn fun i : Fin 5 => checks[16 + i.val]!
  call chip64x11Check (p32, b11)
  call chip64x5Check (p32, b5a)
  call chip64x5Check (p32, b5b)
  return root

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
`(pubKey : 8×32b, p16 : PrecompP16, p32 : PrecompP32, digest : 4×32b, layer : 2b, pos : 40b)`. -/
abbrev WotsLayerInputs :=
  Vector (Value 32) 8 × PrecompP16 × PrecompP32 × Vector (Value 32) 4 × Value 2 × Value 40

/-- Pooled 89-call `WOTS_VerifyPK` program:
1. Extracts `(r0 : 57b, r1 : 35b, r2 : 24b, r3 : 12b)` from `digest` at zero AND gates.
2. Verifies the four CNS subsets `(p0 : 23, p1 : 14, p2 : 12, p3 : 9)` via `verifyCnsSlice`.
3. Witnesses 64 `(chainIdx, sigNode)` pairs in fixed-step bucket order `(23×0, 14×1, 12×2, 9×3, 6×4)`
   and executes the exact **89** compressions in 4 lockstep waves (`44 × chip16x2Out16 + 1 × chip16Out16`).
4. Routes all 64 `(endpoint, packedTag)` items (`5 × 32`-bit words) through Epoch's proved
   `Gadgets.route (benesNetwork 6)` switching-network chip.
5. Checks `routedIdx[c] == c` and running availability positions `pos1/pos2/pos3` against
   `routedPos[c]` for every `c ∈ 0..63`.
6. Folds the 64 canonical endpoints with 21-call `quadFold64` (`chip64x5Out16` + `chip64Out16`). -/
def wotsVerifyLayerProgram (inputs : WotsLayerInputs) : CircuitM (Vector (Value 32) 4) := do
  let (pubKey, p16, p32, digest, layer, pos) := inputs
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
    return mkRouteItem rawB0[i].2 (← own (packBenesTag rawB0[i].1 p0[i] 0b0000))
  let b1 ← Vector.ofFnM fun i : Fin 14 => do
    let endNode := if i.val < 13 then rW0[27 + i.val]! else rW1[27]!
    return mkRouteItem endNode (← own (packBenesTag rawB1[i].1 p1[i] 0b0001))
  let b2 ← Vector.ofFnM fun i : Fin 12 => do
    return mkRouteItem rW1[15 + i.val]! (← own (packBenesTag rawB2[i].1 p2[i] 0b0011))
  let b3 ← Vector.ofFnM fun i : Fin 9 => do
    let endNode := if i.val < 8 then rW2[6 + i.val]! else rW3[6]!
    return mkRouteItem endNode (← own (packBenesTag rawB3[i].1 p3[i] 0b0111))
  let b4 ← Vector.ofFnM fun i : Fin 6 => do
    return mkRouteItem rW3[i.val]! (← own (packBenesTag rawB4[i].1 (Value.constant 6 0) 0b1111))

  let bucketItems : Vector RouteItem 64 := Vector.ofFn fun i : Fin 64 =>
    if h0 : i.val < 23 then b0[i.val]
    else if h1 : i.val < 37 then b1[i.val - 23]
    else if h2 : i.val < 49 then b2[i.val - 37]
    else if h3 : i.val < 58 then b3[i.val - 49]
    else b4[i.val - 58]

  let routed ← Gadgets.route (benesNetwork 6) bucketItems

  -- Verify canonical order `routedIdx[c] = c` and exact CNS availability positions `pos1/pos2/pos3`.
  let mut pos1 : Value 6 := Value.constant 6 0
  let mut pos2 : Value 6 := Value.constant 6 0
  let mut pos3 : Value 6 := Value.constant 6 0
  let one1 := Value.constant 1 1
  for c in List.finRange 64 do
    let m := RouteItem.tag routed[c]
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

  let ends : Vector (Vector (Value 32) 4) 64 := Vector.ofFn fun c : Fin 64 => RouteItem.node routed[c]
  quadFold64 p32 layer pos ends

/-- Reusable chip template for one pooled 89-call `WOTS-MT` layer (`89` `chip16x2Out16` + `21`
`QuadFold64` = `110` compressions per layer). -/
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
  -- 2. Bucket-ordered `(chainIdx, sigNode)` pairs + inverse mapping `source[chainIdx] = bucketSlot`.
  let mut source := Array.replicate 64 0
  let mut slot := 0
  for digit in [0:5] do
    for c in [0:64] do
      if v.getD c 4 == digit then
        source := source.set! c slot
        let node := sigNodes.getD c (Vector.replicate 4 0)
        ps := ps ++ [c, node[0], node[1], node[2], node[3]]
        slot := slot + 1
  -- 3. 352 Beneš switch bits for `Gadgets.route (benesNetwork 6)` putting `source[c]` at `c`.
  let bits := benesSettings 6 source
  ps := ps ++ bits.map fun b => if b then 1 else 0
  return ps

end Gadgets.Blincs
