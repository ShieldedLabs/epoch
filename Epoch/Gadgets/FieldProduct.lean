import Epoch.Arithmetization.Builder
import Epoch.Arithmetization.TypedChip

/-!
# The Pallas field product chip

A relation chip: its inputs `a`, `b`, `q` and `r`, each 255 bits, satisfy it exactly when
`a * b = p * q + r` and `r < p`, for `p` the Pallas base field's prime. It has no output: a
caller supplies the quotient and the remainder, and the same remainder goes wherever the product
is used. `Proofs/Gadgets/FieldProduct.lean` proves it sound.

An integer equation of 510 bits is checked as congruences modulo small moduli whose least
common multiple exceeds both sides: `2^59`, and `2^j - 1` and `2^j + 1` for ten widths `j`. Each
congruence is a sum of words that must vanish:

- **The product costs no AND.** With digits `1 - 2 b_i` in place of `b_i`, the partial product
  `(1 - 2 b_i) * 2^i * a` is `a` moved up `i` bits with every bit XORed with `b_i`, an affine
  word, plus a constant. The summands are `k` such words, `p * q` as a few signed copies of `q`,
  and `r`.
- **The ANDs are the additions.** The bits of three summands in the same columns become two
  with the same sum, sum bits there and carry bits one column up, at one AND a bit
  (`Summands.compress`), until every column holds two, which are gathered into two words whose
  sum is checked against a constant with the carries read off their bits.
- **Modulo `2^j - 1`** a carry out of the top returns to bit 0, and **modulo `2^j + 1`** it
  returns negated, so whole words stay whole under shifts. **Modulo `2^60`** a shifted word loses
  its top, so the summands are pieces of different columns, added run by run of columns.
- **Which bits are added when is a plan** computed from the summands (`Summands.planLayer`). A
  step of a plan keeps the total whatever the plan names, so the plan decides the chip's size
  and never its meaning.

The residues of `a`, `b`, `q` and `r` modulo each `2^j - 1` and `2^j + 1` are inputs too, each
checked against its value: the value's chunks of `2j` bits sum to a `2j`-bit fold modulo
`2^(2j) - 1`, and the fold's halves sum to one residue and differ by the other.
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

/-- The Pallas base field's prime. -/
def prime : Nat := 2 ^ 254 + 45560315531419706090280762371685220353

/-! ## Signed digits -/

/-- Signed binary digits of `n`, as (shift, negative): `n` is the sum of `± 2 ^ shift`. A run of
ones becomes two digits. -/
def signedDigits : Nat → Nat → Nat → List (Nat × Bool) → List (Nat × Bool)
  | 0, _, _, out => out
  | fuel + 1, n, shift, out =>
    if n = 0 then out
    else if n % 2 = 1 then
      if n % 4 = 3 then signedDigits fuel ((n + 1) / 2) (shift + 1) ((shift, true) :: out)
      else signedDigits fuel ((n - 1) / 2) (shift + 1) ((shift, false) :: out)
    else signedDigits fuel (n / 2) (shift + 1) out

/-- The shorter signed-digit form of `c` modulo `m`: of `c`, or of `m - c` negated. -/
def shortDigits (c m : Nat) : List (Nat × Bool) :=
  let up := signedDigits 300 (c % m) 0 []
  let down := (signedDigits 300 (m - c % m) 0 []).map fun (s, d) => (s, !d)
  if c % m = 0 then [] else if down.length < up.length then down else up

/-- Bits `i` to `i + len - 1` of `v`, or `v` itself when that is all of it. -/
def part {w : Nat} (v : Vec w) (i len : Nat) : BuilderM (Vec len) :=
  if i = 0 ∧ len = w then pure ⟨v.expr⟩ else slice v i len

/-! ## Summands -/

/-- Where a carry out of the top column goes: nowhere, modulo `2^k`; to column 0, modulo
`2^k - 1`; or to column 0 negated, modulo `2^k + 1`. -/
inductive Wrap where
  | dropped
  | cyclic
  | negacyclic
  deriving DecidableEq

/-- Bits of one vector at columns `lo` to `hi - 1`, counted positive: the vector's bits from
`offset` up. Pieces cut from one piece share its `id`. -/
structure Piece where
  id     : Nat
  width  : Nat
  source : Vec width
  offset : Nat
  lo     : Nat
  hi     : Nat
  density : Nat := 2

/-- The first `len` bits of a piece. -/
def Piece.bits (p : Piece) (len : Nat) : BuilderM (Vec len) := part p.source p.offset len

/-- Summands whose total is to vanish modulo the modulus of `k` columns under `wrap`: pieces and
a constant. Every piece counts positive: a negative one is stored inverted, with the constant
adjusted. -/
structure Summands (k : Nat) where
  wrap   : Wrap
  pieces : List Piece := []
  fresh  : Nat := 0
  const  : Int := 0

namespace Summands

variable {k : Nat}

def modulus (s : Summands k) : Int :=
  match s.wrap with
  | .dropped => 2 ^ k
  | .cyclic => 2 ^ k - 1
  | .negacyclic => 2 ^ k + 1

/-- Whether weight `2 ^ position` counts negative: an odd number of negacyclic wraps. -/
def flips (s : Summands k) (position : Nat) : Bool :=
  s.wrap == .negacyclic && (position / k) % 2 == 1

/-- Add the vector `v` at column `lo`, as a new piece. -/
def push (s : Summands k) (lo : Nat) {w : Nat} (v : Vec w) (density : Nat := 2) : Summands k :=
  { s with pieces := s.pieces ++ [⟨s.fresh, w, v, 0, lo, lo + w, density⟩],
           fresh := s.fresh + 1 }

/-- `x` turned up `turn` columns: bit `i` moves to column `i + turn`, around the top. -/
def turnedUp (x : Vec k) (turn : Nat) : BuilderM (Vec k) :=
  if turn = 0 then pure x else rotateRight x (k - turn)

/-- `x` with the columns of `mask` inverted. -/
def inverted (x : Vec k) (mask : Nat) : BuilderM (Vec k) :=
  if mask = 0 then pure x else do xor x (← constant k mask)

/-- The columns that count negative when a word is added at `shift`, negated if `negative`:
those from `shift % k` up hold bits that have not wrapped, and those below hold bits one wrap on. -/
def negativeColumns (s : Summands k) (shift : Nat) (negative : Bool) : Nat :=
  (if negative != s.flips shift then 2 ^ k - 2 ^ (shift % k) else 0) +
    (if negative != s.flips (shift + k) then 2 ^ (shift % k) - 1 else 0)

/-- Add `± x * 2 ^ shift`, for a whole word under a wrap that returns the top's carries: `x`
turned up `shift` columns, with the columns that count negative inverted. The word stays one
piece. -/
def word (s : Summands k) (x : Vec k) (shift : Nat) (negative : Bool := false)
    (density : Nat := 2) : BuilderM (Summands k) := do
  let turned ← turnedUp x (shift % k)
  let stored ← inverted turned (s.negativeColumns shift negative)
  return { s.push 0 stored density with
    const := s.const - s.negativeColumns shift negative }

/-- Add `± x` at `column`: a negative one inverted, with the constant adjusted. -/
def signed (s : Summands k) {len : Nat} (x : Vec len) (column : Nat) (negative : Bool)
    (density : Nat := 2) : BuilderM (Summands k) :=
  if negative then do
    let stored ← xor x (← constant len (2 ^ len - 1))
    return { s.push column stored density with
      const := s.const - (2 ^ len - 1) * 2 ^ column }
  else pure (s.push column x density)

/-- The column that weight `2 ^ position` falls in. -/
def column (s : Summands k) (position : Nat) : Nat :=
  if s.wrap = .dropped then position else position % k

/-- Add `±` the bits of `x` from `offset` up, the first of them at weight `2 ^ position`: a piece
for each turn of the columns they reach and, under a dropped wrap, none past the top column. -/
def addFrom {w : Nat} (x : Vec w) (negative : Bool) (density : Nat := 2) :
    Nat → Summands k → Nat → Nat → BuilderM (Summands k)
  | 0, s, _, _ => pure s
  | fuel + 1, s, offset, position =>
    if w ≤ offset ∨ (s.wrap = .dropped ∧ k ≤ position) then pure s else do
      let len := min (w - offset) (k - s.column position)
      let s ← s.signed (← part x offset len) (s.column position) (negative != s.flips position)
        density
      addFrom x negative density fuel s (offset + len) (position + len)

/-- How many of `count` bits from weight `2 ^ position` up the sum keeps: those below the top
column of a dropped wrap, and all of them otherwise. -/
def kept (s : Summands k) (position count : Nat) : Nat :=
  match s.wrap with
  | .dropped => min count (k - position)
  | _ => count

/-- Add `± x * 2 ^ shift`. A whole word under a wrap that returns stays whole (`word`); any other
vector gives a piece for each turn of the columns it reaches, and under a dropped wrap only its
bits below the top column. -/
def add (s : Summands k) {w : Nat} (x : Vec w) (shift : Nat) (negative : Bool := false)
    (density : Nat := 2) : BuilderM (Summands k) :=
  if w = k ∧ s.wrap ≠ .dropped then s.word ⟨x.expr⟩ shift negative density
  else addFrom x negative density (w + 1) s 0 shift

/-- Add `c * x`, as the shorter signed-digit form of `c` modulo the modulus. -/
def scaled (s : Summands k) {w : Nat} (x : Vec w) (c : Int) : BuilderM (Summands k) :=
  (shortDigits (c % s.modulus).toNat s.modulus.toNat).foldlM
    (fun s (shift, negative) => s.add x shift negative) s

/-! ### Three to two

Three pieces' bits in the same columns become a sum piece there and a carry piece one column up,
with the same total: one AND a bit. Which bits of which pieces are added, and in what order, is a
plan computed from the pieces (`planLayer`). A step of a plan keeps the total whatever the plan
says, so the plan decides the chip's size and never its meaning. -/

/-- Take columns `start` to `stop - 1` of the first piece `id` that covers them: those bits as a
piece, and the pieces with that one's other bits left in its place. -/
def take (id start stop : Nat) : List Piece → Option (Piece × List Piece)
  | [] => none
  | p :: rest =>
    if p.id = id ∧ p.lo ≤ start ∧ start ≤ stop ∧ stop ≤ p.hi then
      some ({ p with offset := p.offset + (start - p.lo), lo := start, hi := stop },
        (if p.lo < start then [{ p with hi := start }] else []) ++
        (if stop < p.hi then [{ p with offset := p.offset + (stop - p.lo), lo := stop }] else []) ++
        rest)
    else (take id start stop rest).map fun (taken, rest) => (taken, p :: rest)

/-- Add the carries of three vectors' bits, given `x ⊕ y` and `y ⊕ z`, one column up from
`column`: those the sum keeps, at one AND each. -/
def carry (s : Summands k) {len : Nat} (xy yz y : Vec len) (column : Nat) :
    BuilderM (Summands k) :=
  let carries := s.kept (column + 1) len
  if carries = 0 then pure s else do
    let xy' ← part xy 0 carries
    let yz' ← part yz 0 carries
    let y' ← part y 0 carries
    let carried ← addCommitted carries (.andXor xy'.expr yz'.expr y'.expr)
    pushConstraint xy' yz' (← xor carried y')
    s.add carried (column + 1) false 1

/-- Add three vectors at `column` as two: their sum bits there, and their carries one up. -/
def compress (s : Summands k) {len : Nat} (x y z : Vec len) (column : Nat)
    (density : Nat := 6) : BuilderM (Summands k) := do
  let xy ← xor x y
  let yz ← xor y z
  (s.push column (← xor xy z) density).carry xy yz y column

/-- The bits of the third piece of a step in columns `start` to `stop - 1`, taken from the
pieces; zeros if the step names none. -/
def third (z : Option Nat) (start stop : Nat) (pieces : List Piece) :
    Option (BuilderM (Vec (stop - start)) × Nat × List Piece) :=
  match z with
  | none => some (constant (stop - start) 0, 0, pieces)
  | some z => (take z start stop pieces).map fun (pz, rest) =>
    (pz.bits (stop - start), pz.density, rest)

/-- The bits of pieces `x`, `y` and `z` in columns `start` to `stop - 1` become two pieces, a sum
and a carry. Naming bits the pieces do not have changes nothing. -/
def compressAt (s : Summands k) (x y : Nat) (z : Option Nat) (start stop : Nat) :
    BuilderM (Summands k) :=
  match take x start stop s.pieces with
  | none => pure s
  | some (px, rest) =>
    match take y start stop rest with
    | none => pure s
    | some (py, rest) =>
      match third z start stop rest with
      | none => pure s
      | some (zBits, zDensity, rest) => do
        compress { s with pieces := rest } (← px.bits (stop - start)) (← py.bits (stop - start))
          (← zBits) start (px.density + py.density + zDensity)

/-- `run` at columns from `start`, as a word. -/
def placed {len : Nat} (run : Vec len) (start : Nat) : BuilderM (Vec k) :=
  if start = 0 ∧ len = k then pure ⟨run.expr⟩ else place run start k

/-- Move the bits named, each as (piece, start, stop), from the pieces into `word`, which is zero
from column `cursor` up. Bits that are not above all those moved before, or that the pieces do
not have, stay. -/
def gather (s : Summands k) (word : Vec k) (cursor : Nat) :
    List (Nat × Nat × Nat) → BuilderM (Vec k × Summands k)
  | [] => pure (word, s)
  | (id, start, stop) :: more =>
    match (if cursor ≤ start ∧ start ≤ stop ∧ stop ≤ k then take id start stop s.pieces
      else none) with
    | none => gather s word cursor more
    | some (p, rest) => do
      let run ← placed (← p.bits (stop - start)) start
      gather { s with pieces := rest } (← xor word run) stop more

/-- The bits named, in columns that rise, become one piece: a word with each at its columns. -/
def mergeAt (s : Summands k) (bits : List (Nat × Nat × Nat)) : BuilderM (Summands k) := do
  let (word, s) ← gather s (← constant k 0) 0 bits
  return s.push 0 word

/-- A step of a plan. `compress`: columns `start` to `stop - 1` of pieces `x`, `y` and `z`, or of
two pieces, become a sum and a carry. `merge`: bits of pieces in different columns become one
piece. -/
inductive Step where
  | compress (x y : Nat) (z : Option Nat) (start stop : Nat)
  | merge (bits : List (Nat × Nat × Nat))

/-- Carry out a step. -/
def step (s : Summands k) : Step → BuilderM (Summands k)
  | .compress x y z start stop => s.compressAt x y z start stop
  | .merge bits => s.mergeAt bits

/-! ### Plans

Nothing below is part of the chip's meaning: any list of steps keeps the total. -/

/-- The runs of columns with the same stack of pieces, in order, each with its stack. -/
def segments (k : Nat) (pieces : List Piece) : List (Nat × Nat × List Piece) :=
  ((List.range k).foldl (fun runs column =>
    let stack := pieces.filter fun p => p.lo ≤ column && column < p.hi
    match runs with
    | (start, _, stack') :: more =>
      if stack.map (·.id) == stack'.map (·.id) then (start, column + 1, stack') :: more
      else (column, column + 1, stack) :: runs
    | [] => [(column, column + 1, stack)]) []).reverse

/-- The pieces `pick` chooses from each stack, as (pieces, start, stop), joined where runs of
columns meet and the choice is the same. -/
def chosen (pick : List Piece → Option (List Nat)) (segs : List (Nat × Nat × List Piece)) :
    List (List Nat × Nat × Nat) :=
  (segs.foldl (fun (runs : List (List Nat × Nat × Nat)) (start, stop, stack) =>
    match pick stack with
    | none => runs
    | some ids =>
      match runs with
      | (ids', start', stop') :: more =>
        if stop' == start && ids == ids' then (ids', start', stop) :: more
        else (ids, start, stop) :: runs
      | [] => [(ids, start, stop)]) []).reverse

/-- The bottom piece of every column. -/
def bottoms (segs : List (Nat × Nat × List Piece)) : List (Nat × Nat × Nat) :=
  (chosen (fun stack => stack.head?.map fun p => [p.id]) segs).filterMap fun
    | ([id], start, stop) => some (id, start, stop)
    | _ => none

/-- Steps adding the pieces chosen, three or two to a step. -/
def compressions (runs : List (List Nat × Nat × Nat)) : List Step :=
  runs.filterMap fun
    | ([x, y, z], start, stop) => some (.compress x y (some z) start stop)
    | ([x, y], start, stop) => some (.compress x y none start stop)
    | _ => none

/-- Three pieces in the order a step reads them best: the sparsest second, since a step's row
has it on every side, the next first, and the densest third, on one side only. -/
def ordered (x y z : Piece) : List Nat :=
  let sorted := [x, y, z].mergeSort fun a b => a.density ≤ b.density
  match sorted with
  | [a, b, c] => [b.id, a.id, c.id]
  | _ => [x.id, y.id, z.id]

/-- Whole words, three to a step. -/
def wholeSteps (k : Nat) : List Piece → List Step
  | x :: y :: z :: rest =>
    (match ordered x y z with
      | [a, b, c] => Step.compress a b (some c) 0 k
      | _ => Step.compress x.id y.id (some z.id) 0 k) :: wholeSteps k rest
  | _ => []

/-- A layer's plan; none once no column holds three bits. Pieces made since `mark` are stacked
first.

Under a wrap that returns, whole words are added three at a time and stay whole. The other
pieces are added run by run of columns, each three bits of a column's stack in one step for as
long as the same three pieces continue. When they are down to two a column and whole words
remain, they join them: a few columns of two are first added down to one, and then the bottom
piece of every column is merged into one word. Adding two bits of a column leaves one there and
a carry one column up, so a run of twos ends only where the column above it is empty: under a
wrap that returns, with a piece in every column, it would go round for ever, and the bottoms are
merged at once. -/
def planLayer (k : Nat) (wrap : Wrap) (mark : Nat) (pieces : List Piece) : List Step :=
  if (segments k pieces).all (fun (_, _, stack) => stack.length ≤ 2) then [] else
  let (wholes, others) := pieces.partition fun p => wrap != .dropped && p.lo == 0 && p.hi == k
  let whole := wholeSteps k wholes
  let (new, old) := others.partition (mark ≤ ·.id)
  let segs := segments k (new ++ old)
  let most := segs.foldl (fun m (_, _, stack) => max m (stack.length / 3)) 0
  let threes := (List.range most).flatMap fun t => compressions (chosen (fun stack =>
    match stack.drop (3 * t) with
    | x :: y :: z :: _ => some (ordered x y z)
    | _ => none) segs)
  if !threes.isEmpty || wholes.isEmpty then whole ++ threes else
  let twos := chosen (fun stack => match stack with
    | [x, y] => some (if x.density ≤ y.density then [y.id, x.id] else [x.id, y.id])
    | _ => none) segs
  let columns := twos.foldl (fun n (_, start, stop) => n + (stop - start)) 0
  let covered := wrap != .dropped && segs.all fun (_, _, stack) => !stack.isEmpty
  if columns = 0 || k < columns * columns || covered then
    whole ++ (if others.isEmpty then [] else [.merge (bottoms segs)])
  else whole ++ compressions twos

/-- Layers until a plan is empty. -/
def reduce : Nat → Nat → Summands k → BuilderM (Summands k)
  | 0, _, s => pure s
  | fuel + 1, mark, s =>
    let plan := planLayer k s.wrap mark s.pieces
    if plan.isEmpty then pure s else do reduce fuel s.fresh (← plan.foldlM step s)

/-! ### The final check -/

/-- Move the bottom piece of every column into one word. -/
def row (s : Summands k) : BuilderM (Vec k × Summands k) := do
  gather s (← constant k 0) 0 (bottoms (segments k s.pieces))

/-- No assignment satisfies the chip unless `ok`. The final check reads two rows of the pieces,
so without this its meaning would rest on the plans having left no more. -/
def refuseUnless (ok : Bool) : BuilderM Unit :=
  if ok then pure () else do
    let one ← constant 1 1
    pushConstraint one one (← constant 1 0)

/-- Rows saying `x + y` is `result` modulo `2^k - 1`: the carry into each column, read off its
three bits, is what the column below makes it, and the carry out of the top goes in at bit 0. -/
def endAroundRows (x y result : Vec k) : BuilderM Unit := do
  let xy ← xor x y
  let next ← rotateRight (← xor xy result) 1
  pushConstraint xy (← xor y result) (← xor x next)

/-- A word that two words can sum to modulo `2^k - 1` exactly when their sum is `target` modulo
it. A zero target is met by the sums 0, `2^k - 1` and `2 (2^k - 1)`, so the word is all zeros or
all ones, whichever bit 0 of the two words allows. -/
def cyclicResult (x y : Vec k) (target : Nat) : BuilderM (Vec k) :=
  if target ≠ 0 then constant k target else do
    let one ← constant 1 1
    let neither ← and (← xor (← slice x 0 1) one) (← xor (← slice y 0 1) one)
    broadcast (← xor neither one) k

/-- The word the cyclic final check holds `x + y` against: the target's, or a claimed one. A
claimed word stands for the whole sum, so the constant must come to nothing. -/
def resultWord (x y : Vec k) (target : Nat) (claimed : Option (Vec k)) : BuilderM (Vec k) :=
  match claimed with
  | some word => do
    refuseUnless (target == 0)
    pure word
  | none => cyclicResult x y target

/-- Rows saying `x + y` is `target` modulo `2^k + 1`. The carry out of the top goes in at bit 0
inverted, so `x + y` is the result less one, or the result plus `2^k`: the result is the target
plus one, and zero for the target `2^k`, which is -1. The target `2^k - 1` has no such result;
two `k`-bit words sum to it only as complements. -/
def negacyclicRows (x y : Vec k) (target : Nat) : BuilderM Unit := do
  let xy ← xor x y
  if target = 2 ^ k - 1 then
    let difference ← xor xy (← constant k (2 ^ k - 1))
    pushConstraint difference difference (← constant k 0)
  else
    let result ← constant k ((target + 1) % (2 ^ k + 1))
    let next ← xor (← rotateRight (← xor xy result) 1) (← constant k (2 ^ (k - 1)))
    pushConstraint xy (← xor y result) (← xor x next)

/-- Rows saying `x + y` is `target` modulo `2^k`: no carry goes in at bit 0, and the carry into
each column above is what the column below makes it. -/
def droppedRows (x y : Vec k) (target : Nat) : BuilderM Unit := do
  let xy ← xor x y
  let result ← constant k target
  let carries ← xor xy result
  let first ← slice carries 0 1
  pushConstraint first first (← constant 1 0)
  if 1 < k then
    pushConstraint (← slice xy 0 (k - 1)) (← slice (← xor y result) 0 (k - 1))
      (← xor (← slice x 0 (k - 1)) (← slice carries 1 (k - 1)))

/-- The final rows for the two words left, `x` and `y`, against the constant's target. -/
def finalRows (s : Summands k) (x y : Vec k) (claimed : Option (Vec k)) : BuilderM Unit :=
  let target := ((-s.const) % s.modulus).toNat
  match s.wrap with
  | .dropped => droppedRows x y target
  | .cyclic => do endAroundRows x y (← resultWord x y target claimed)
  | .negacyclic => negacyclicRows x y target

/-- Add `a` with every bit XORed with bit `i` of `b`, at `shift`: as a number, `a` if the bit is
0 and `a` inverted if it is 1, which is `(1 - 2 b_i) * a` plus `b_i * (2^w - 1)`. -/
def productDigit (s : Summands k) {wa : Nat} (a : Vec wa) {w : Nat} (b : Vec w) (i shift : Nat) :
    BuilderM (Summands k) := do
  s.add (← xor a (← broadcast (← slice b i 1) wa)) shift

/-- Add `± 2 ^ shift` times a residue of `k + 1` bits, given as its low `k` bits and its top
bit. -/
def addResidue (s : Summands k) (low : Vec k) (top : Vec 1) (shift : Nat)
    (negative : Bool := false) : BuilderM (Summands k) := do
  let s ← s.add low shift negative
  s.add top (shift + k) negative

/-- Check that the summands vanish modulo the modulus or, cyclic with `claimed`, that they sum to
it. The pieces are reduced to two a column, those gathered into two words, and the two checked
against the result with the carry into each column read off the three. -/
def check (s : Summands k) (claimed : Option (Vec k) := none) : BuilderM Unit := do
  let s ← reduce 64 0 s
  let (x, s) ← row s
  let (y, s) ← row s
  refuseUnless s.pieces.isEmpty
  finalRows s x y claimed

end Summands

/-! ## The congruences -/

/-- `a * b = p * q + r` modulo `2^k - 1`, for `k`-bit residues. Digit `i` of `b` adds
`(1 - 2 b_i) * 2^(i + k - 1) * a`, and the digits together `-a * b`. -/
def cyclicCheck (p : Nat) {k : Nat} (a b q r : Vec k) : BuilderM Unit := do
  let s ← (List.range k).foldlM (fun s i => s.productDigit a b i (i + k - 1))
    ({ wrap := .cyclic } : Summands k)
  let s ← (shortDigits p (2 ^ k - 1)).foldlM
    (fun s (shift, negative) => s.add q shift negative) s
  let s ← s.add r 0
  s.check

/-- `a * b = p * q + r` modulo `2^k + 1`, for residues of `k + 1` bits. With `a = a' - aTop` and
`b = b' - bTop`, for the low `k` bits and the top bit of each,
`-a * b = -a' * b' + aTop * b' + bTop * a' - aTop * bTop`: the first by the digits of `b'`, which
add `-a' * b' - a' - b'`; the next two as `aTop * b' = 2^(k-1) * (b' ⊕ aTop) - 2^(k-1) * b' - aTop`,
a product digit of the one bit; the top bits' own terms as single bits. -/
def negacyclicCheck (p : Nat) {k : Nat} (a b q r : Vec (k + 1)) : BuilderM Unit := do
  let a' ← slice a 0 k
  let b' ← slice b 0 k
  let q' ← slice q 0 k
  let r' ← slice r 0 k
  let aTop ← slice a k 1
  let bTop ← slice b k 1
  let qTop ← slice q k 1
  let rTop ← slice r k 1
  let s ← (List.range k).foldlM (fun s i => s.productDigit a' b i (2 * k - 1 + i))
    ({ wrap := .negacyclic } : Summands k)
  let s ← s.add a' 0
  let s ← s.add b' 0
  let s ← s.productDigit b' aTop 0 (k - 1)
  let s ← s.add b' (k - 1) true
  let s ← s.add aTop 0 true
  let s ← s.productDigit a' bTop 0 (k - 1)
  let s ← s.add a' (k - 1) true
  let s ← s.add bTop 0 true
  let s ← s.add (← and aTop bTop) 0 true
  let s ← (shortDigits p (2 ^ k + 1)).foldlM
    (fun s (shift, negative) => s.addResidue q' qTop shift negative) s
  let s ← s.addResidue r' rTop 0
  s.check

/-- `a * b = p * q + r` modulo `2^(k-1)`, for the low `k` bits of each, as
`-2 a b + 2 p q + 2 r = 0` modulo `2^k`: digit `i` of `b` adds `(a ⊕ b_i) * 2^i`, and the digits
together `-2 a b - a - b`. -/
def lowCheck (p : Nat) {k : Nat} (a b q r : Vec k) : BuilderM Unit := do
  let s ← (List.range k).foldlM (fun s i => s.productDigit a b i i)
    ({ wrap := .dropped } : Summands k)
  let s ← s.add a 0
  let s ← s.add b 0
  let s ← (shortDigits p (2 ^ k)).foldlM
    (fun s (shift, negative) => s.add q (shift + 1) negative) s
  let s ← s.add r 1
  s.check

/-! ## Residues -/

/-- A 255-bit value in limbs of 64, 64, 64 and 63 bits. -/
structure Limbs where
  limb0 : Vec 64
  limb1 : Vec 64
  limb2 : Vec 64
  limb3 : Vec 63

/-- The four limbs of a value as inputs, `name0` to `name3`. -/
def limbs (name : String) : BuilderM Limbs := do
  return ⟨← input (name ++ "0") 64, ← input (name ++ "1") 64, ← input (name ++ "2") 64,
    ← input (name ++ "3") 63⟩

/-- The bits of a limb, at bits `offset` to `offset + w - 1` of its value, that lie in the
chunk of `width` bits from `start`, placed in the chunk; none if they do not meet. -/
def limbInChunk {w : Nat} (limb : Vec w) (offset start width : Nat) :
    BuilderM (Option (Vec width)) := do
  let lo := max offset start
  let hi := min (offset + w) (start + width)
  if lo < hi then
    let bits ← part limb (lo - offset) (hi - lo)
    if hi - lo = width then return some ⟨bits.expr⟩
    else return some (← place bits (lo - start) width)
  else return none

/-- Two words with no column in common as one, where either may be missing. -/
def merged {w : Nat} : Option (Vec w) → Option (Vec w) → BuilderM (Option (Vec w))
  | none, y => pure y
  | some x, none => pure (some x)
  | some x, some y => do return some (← xor x y)

/-- Bits `start` to `start + width - 1` of `x`, zero past its top, as one word. -/
def chunk (x : Limbs) (start width : Nat) : BuilderM (Vec width) := do
  let word ← merged (← limbInChunk x.limb0 0 start width) (← limbInChunk x.limb1 64 start width)
  let word ← merged word (← limbInChunk x.limb2 128 start width)
  let word ← merged word (← limbInChunk x.limb3 192 start width)
  match word with
  | none => constant width 0
  | some word => pure word

/-- A value's supplied residues for width `j`: its fold modulo `2^(2j) - 1`, and that modulo
`2^j - 1` and modulo `2^j + 1`. -/
structure Residues (j : Nat) where
  fold       : Vec (2 * j)
  cyclic     : Vec j
  negacyclic : Vec (j + 1)

/-- A value's residues for width `j` as inputs. -/
def residueInputs (name : String) (j : Nat) : BuilderM (Residues j) := do
  return ⟨← input (name ++ "_fold") (2 * j), ← input (name ++ "_cyclic") j,
    ← input (name ++ "_negacyclic") (j + 1)⟩

/-- Add chunk `i` of `x`: its bits from `i * width` up. -/
def Summands.addChunk {width : Nat} (s : Summands width) (x : Limbs) (i : Nat) :
    BuilderM (Summands width) := do
  s.add (← chunk x (i * width) width) 0

/-- `fold` is `x` modulo `2^width - 1`: the chunks of `x`, of `width` bits each, sum to it. -/
def checkFold {width : Nat} (x : Limbs) (fold : Vec width) : BuilderM Unit := do
  let s ← (List.range ((255 + width - 1) / width)).foldlM (fun s i => s.addChunk x i)
    ({ wrap := .cyclic } : Summands width)
  s.check (some fold)

/-- `cyclic` is `low + 2^j * high` modulo `2^j - 1`: the two halves sum to it. -/
def checkCyclicResidue {j : Nat} (low high cyclic : Vec j) : BuilderM Unit := do
  let s : Summands j := { wrap := .cyclic }
  let s ← s.add low 0
  let s ← s.add high 0
  s.check (some cyclic)

/-- `negacyclic` is `low + 2^j * high` modulo `2^j + 1`: the low half less the high half. -/
def checkNegacyclicResidue {j : Nat} (low high : Vec j) (negacyclic : Vec (j + 1)) :
    BuilderM Unit := do
  let s : Summands j := { wrap := .negacyclic }
  let s ← s.add low 0
  let s ← s.add high j
  let s ← s.addResidue (← slice negacyclic 0 j) (← slice negacyclic j 1) 0 true
  s.check

/-- `x`'s residues are its residues: its chunks of `2j` bits sum to the fold modulo
`2^(2j) - 1`, the fold's halves sum to the cyclic residue modulo `2^j - 1`, and the low half
less the high half is the negacyclic residue modulo `2^j + 1`. -/
def checkResidues {j : Nat} (x : Limbs) (residues : Residues j) : BuilderM Unit := do
  checkFold x residues.fold
  let low ← slice residues.fold 0 j
  let high ← slice residues.fold j j
  checkCyclicResidue low high residues.cyclic
  checkNegacyclicResidue low high residues.negacyclic

/-! ## The chip -/

/-- Bit `i` of `r`, for `i < 128`. -/
def lowBit (r : Limbs) (i : Nat) : BuilderM (Vec 1) :=
  if i < 64 then slice r.limb0 i 1 else slice r.limb1 (i - 64) 1

/-- Whether the low `i + 1` bits of `r` are below those of `bound`, given whether its low `i`
bits are, for `i < 128`: bit `i` decides it unless the two agree there. -/
def belowStep (r : Limbs) (bound : Nat) (one less : Vec 1) (i : Nat) : BuilderM (Vec 1) := do
  let bit ← lowBit r i
  if bound.testBit i then xor (← and bit (← xor less one)) one
  else and (← xor bit one) less

/-- `r < p`, for `p = 2^254 + t` with `t < 2^126`: if bit 254 is set, bits 126 to 253 are zero
and the low 126 bits are below `t`, by a scan from bit 0 of whether the bits so far are below
`t`'s. -/
def canonical (p : Nat) (r : Limbs) : BuilderM Unit := do
  let top ← slice r.limb3 62 1
  assertAndZero (← broadcast top 2) (← slice r.limb1 62 2)
  assertAndZero (← broadcast top 64) r.limb2
  assertAndZero (← broadcast top 62) (← slice r.limb3 0 62)
  let one ← constant 1 1
  let less ← (List.range 126).foldlM (belowStep r (p - 2 ^ 254) one) (← constant 1 0)
  assertAndZero top (← xor less one)

/-- The widths `j` of the pairs of moduli `2^j - 1` and `2^j + 1`. With `2^59` their least
common multiple exceeds `2^510 + 2^255`; they are not coprime, 3 dividing `2^j - 1` for an even
`j` and `2^j + 1` for an odd one. -/
def pairWidths : List Nat := [16, 17, 19, 22, 23, 25, 26, 27, 29, 31]

/-- The four values' residues for one width. -/
structure PairResidues where
  width : Nat
  a     : Residues width
  b     : Residues width
  q     : Residues width
  r     : Residues width

/-- One width's checks: the four values' residues are theirs, and the residues satisfy the two
congruences. -/
def checkPair (p : Nat) (a b q r : Limbs) (pair : PairResidues) : BuilderM Unit := do
  checkResidues a pair.a
  checkResidues b pair.b
  checkResidues q pair.q
  checkResidues r pair.r
  cyclicCheck p pair.a.cyclic pair.b.cyclic pair.q.cyclic pair.r.cyclic
  negacyclicCheck p pair.a.negacyclic pair.b.negacyclic pair.q.negacyclic pair.r.negacyclic

/-- `a * b = p * q + r` and `r < p`, given the four values' residues for every width: `r`
canonical; the congruence modulo `2^59`; and each width's checks. -/
def checkProduct (p : Nat) (a b q r : Limbs) (pairs : List PairResidues) : BuilderM Unit := do
  canonical p r
  lowCheck p (← slice a.limb0 0 60) (← slice b.limb0 0 60) (← slice q.limb0 0 60)
    (← slice r.limb0 0 60)
  pairs.foldlM (fun _ pair => checkPair p a b q r pair) ()

/-- One width's residues of the four values, as inputs: `a16_fold` onward for width 16. -/
def pairInputs (j : Nat) : BuilderM PairResidues := do
  let name := fun (value : String) => value ++ toString j
  return ⟨j, ← residueInputs (name "a") j, ← residueInputs (name "b") j,
    ← residueInputs (name "q") j, ← residueInputs (name "r") j⟩

/-- The chip's inputs: `a`, `b`, `q` and `r`, in limbs, then each width's residues of the
four. -/
structure Inputs where
  a     : Limbs
  b     : Limbs
  q     : Limbs
  r     : Limbs
  pairs : List PairResidues

/-- The declaration of the chip's inputs. -/
def inputs : BuilderM Inputs := do
  let a ← limbs "a"
  let b ← limbs "b"
  let q ← limbs "q"
  let r ← limbs "r"
  let pairs ← pairWidths.mapM pairInputs
  return ⟨a, b, q, r, pairs⟩

/-- The product's checks, of the inputs. -/
def checks (p : Nat) (x : Inputs) : BuilderM Unit := checkProduct p x.a x.b x.q x.r x.pairs

/-- The chip's program: the inputs, then the product's checks. -/
def program (p : Nat) : BuilderM Unit := inputs >>= checks p

/-- The product chip for the modulus `p`. It is irreducible, so that elaboration never evaluates
it; `productChip_eq` unfolds it. -/
@[irreducible] def productChip (p : Nat) : Chip := build inputs (checks p)

theorem productChip_eq (p : Nat) : productChip p = build inputs (checks p) := by
  unfold productChip; rfl

/-- What the declaration of the inputs alone builds: the chip's inputs, and no more. -/
def declaredChip : Chip := (inputs.run {}).2.finish

/-- The committed vector of limb `limb` of the input `name`. -/
def limbId (p : Nat) (name : String) (limb : Nat) : Nat :=
  (productChip p).input (name ++ toString limb)

/-- Four limbs of each of `a`, `b`, `q` and `r`, with `id` finding each by name. -/
def limbSegments (id : String → Nat) : List Segment :=
  ["a", "b", "q", "r"].flatMap fun name =>
    [⟨64, 3, #v[id (name ++ toString 0), id (name ++ toString 1), id (name ++ toString 2)]⟩,
      ⟨63, 1, #v[id (name ++ toString 3)]⟩]

/-- The chip's first inputs: four limbs of each of `a`, `b`, `q` and `r`, found by name. They
are the chip's first committed vectors. -/
def limbInputSegments (p : Nat) : List Segment := limbSegments (productChip p).input

/-- The chip's other inputs: for each width, the fold and two residues of each of the four. -/
def residueInputSegments : List Segment :=
  pairWidths.zipIdx.flatMap fun (j, pair) => (List.range 4).flatMap fun value =>
    let first := 16 + 12 * pair + 3 * value
    [⟨2 * j, 1, #v[first]⟩, ⟨j, 1, #v[first + 1]⟩, ⟨j + 1, 1, #v[first + 2]⟩]

/-- The chip's inputs, in order: the limbs, then the residues. -/
def inputSegments (p : Nat) : List Segment := limbInputSegments p ++ residueInputSegments

/-- What soundness rests on, of what the declaration of the inputs alone builds: the kernel runs
the declaration, of 136 inputs, and not the checks. -/
theorem declaredSoundChecks :
    (⟨limbSegments declaredChip.input ++ residueInputSegments, []⟩ : Interface).InputsOf
        declaredChip ∧ declaredChip.Sound = true ∧
      declaredChip.committedWidths.all (· ≤ 64) = true := by decide +kernel

/-- What soundness rests on, of the chip: from the declaration's (`build_sound`). -/
theorem soundChecks (p : Nat) :
    (⟨inputSegments p, []⟩ : Interface).InputsOf (productChip p) ∧
      (productChip p).Sound = true ∧ (productChip p).committedWidths.all (· ≤ 64) = true := by
  have hinput : (productChip p).input = declaredChip.input := by
    rw [productChip_eq]; exact build_input inputs (checks p)
  have hsegments : inputSegments p = limbSegments declaredChip.input ++ residueInputSegments := by
    unfold inputSegments limbInputSegments
    rw [hinput]
  rw [hsegments, productChip_eq]
  exact build_sound declaredSoundChecks

/-- The product chip for the modulus `p`, with its interface. -/
def product (name : String) (p : Nat) : TypedChip where
  name := name
  chip := productChip p
  interface := ⟨inputSegments p, []⟩
  sound := soundChecks p

/-- The field product chip: the product for the base field's prime. -/
def fieldProduct : TypedChip := product "pallas field product" prime

end Gadgets.FieldProduct
