import Epoch.Arithmetization.Layout
import Epoch.R1CS

/-!
# Lowering to the R1CS

A circuit as a `ChipSystem` of `Epoch/R1CS.lean`, and one invocation of a `Chip` as an
`R1CS.Chip`, at the placement and size of `Epoch/Arithmetization/Layout.lean`:

- Columns are packed 64 to a word: column `c` is bit `c % 64` of word `c / 64`.
- Rows are packed 64 to a gate: row `r` is lane `r % 64` of gate `r / 64`. Bit `i` of an AND
  constraint is row `row + i`.
- Each bit of an expression is an affine form over the columns: a list of columns to XOR and a
  constant bit.

`RowsFit` says the constraints' rows come in order, without overlapping, and fit the chip. Rows
need this because two constraints on one row would
overwrite the lane and drop one of them from the chip. Columns need no such check: lowering's
soundness concludes that the constraints hold on the assignment `decode` reads from the words,
and overlapping or out-of-range columns only restrict which assignment that is, while what a
chip's proofs derive holds for every assignment satisfying its constraints.
-/

namespace Arithmetization

open R1CS

/-! ## Affine forms -/

/-- A GF(2)-affine form over an invocation's columns: the XOR of `cols` and `const`. -/
structure Form where
  cols  : List Nat
  const : Bool
  deriving DecidableEq, Repr

/-- The sum of two lists of columns, with each column that is in both dropped. Columns are
kept sorted when both lists are. -/
def addColumns : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x = y then addColumns xs ys
    else if x < y then x :: addColumns xs (y :: ys)
    else y :: addColumns (x :: xs) ys

def Form.add (f g : Form) : Form := ⟨addColumns f.cols g.cols, f.const ^^ g.const⟩

def Form.zero : Form := ⟨[], false⟩

/-- The sum of the forms of `f` below `n` at the set bits of `mask`: `maskedParity` with forms. -/
def maskedForm (f : Nat → Form) (mask : Nat) : Nat → Form
  | 0 => Form.zero
  | n + 1 => if mask.testBit n then (maskedForm f mask n).add (f n) else maskedForm f mask n

/-- An expression's forms bit by bit, given the first column of each committed vector and the
forms of the expressions before it: `Op.eval` with forms for bits. -/
def Op.form (col : Nat → Nat) (prior : Nat → Nat → Form) (width : Nat) : Op → Nat → Form
  | .committed id      => fun i => ⟨[col id + i], false⟩
  | .constant value    => fun i => ⟨[], value.testBit i⟩
  | .xor a b           => fun i => (prior a i).add (prior b i)
  | .rotateRight x n   => fun i => prior x ((i + n) % width)
  | .shiftLeft x n     => fun i => if n ≤ i then prior x (i - n) else Form.zero
  | .broadcast x       => fun _ => prior x 0
  | .slice x low       => fun i => prior x (i + low)
  | .place x low width => fun i => if low ≤ i ∧ i < low + width then prior x (i - low) else Form.zero
  | .linear x masks    => fun i => maskedForm (prior x) (masks.getD i 0) 64

/-- The forms of the expression at each position of a list given in reverse: `valueRev` with
forms. -/
def formRev (col : Nat → Nat) : List Expression → Nat → Nat → Form
  | [] => fun _ _ => Form.zero
  | e :: rest => fun j =>
    if j = rest.length then e.op.form col (formRev col rest) e.width else formRev col rest j

/-- The form of bit `i` of expression `j` from `table` if it is there, and from `formRev`
otherwise; well-formed chips never need the latter. -/
def lookupForm (col : Nat → Nat) (es : List Expression) (table : Array (Array Form))
    (j i : Nat) : Form :=
  match table[j]?.bind fun fs => fs[i]? with
  | some f => f
  | none => formRev col es j i

/-- The forms of every expression of a list given in reverse, below its width, each computed
once from the forms before it. -/
def formTableRev (col : Nat → Nat) : List Expression → Array (Array Form)
  | [] => #[]
  | e :: rest =>
    let t := formTableRev col rest
    t.push (Array.ofFn fun i : Fin e.width => e.op.form col (lookupForm col rest t) e.width i.val)

/-! ## The chip -/

/-- The bit at column `c` of an invocation's words, or `false` past them. -/
def columnBit {numWords : Nat} (words : Fin numWords → Word) (c : Nat) : Bool :=
  if h : c / 64 < numWords then (words ⟨c / 64, h⟩).getLsbD (c % 64) else false

/-- The bit references of a form's columns. A column past the words is left out; a laid-out
chip has none. -/
def Form.refs (numWords : Nat) (f : Form) : Array (LocalBitRef numWords) :=
  (f.cols.filterMap fun c =>
    if h : c / 64 < numWords then some ⟨⟨c / 64, h⟩, ⟨c % 64, Nat.mod_lt _ (by decide)⟩⟩
    else none).toArray

/-- The operand whose lane `k` is form `lane k`. Its lanes are computed once, into an array. -/
def operandOfForms (numWords : Nat) (lane : Lane → Form) : LocalOperand numWords :=
  let refs := Array.ofFn fun k : Lane => (lane k).refs numWords
  { lanes := fun k => refs[k.val]'(by simp [refs])
    const := pack64 fun k => (lane k).const }

/-- The first column of committed vector `id` of `chip`. -/
def Chip.column (chip : Chip) (id : Nat) : Nat := chip.columns.getD id 0

/-- The forms of every expression of `chip`, below its width. -/
def Chip.formTable (chip : Chip) : Array (Array Form) :=
  formTableRev chip.column chip.expressions.reverse

/-- The constraint that holds each row of placed constraints, row by row: each constraint once for
every row of its width. Constraints placed one after another from row 0 (`placeConstraints`)
have the constraint of row `r` at position `r`. -/
def rowOwners (placed : List PlacedConstraint) : Array PlacedConstraint :=
  (placed.flatMap fun c => List.replicate c.width c).toArray

/-- The form on side `side` of row `r`, or zero on a padding row: `owners` holds each row's
constraint, and `lookup` gives the form of a bit of an expression. -/
def rowForm (lookup : Nat → Nat → Form) (owners : Array PlacedConstraint)
    (side : AndConstraint → Nat) (r : Nat) : Form :=
  (owners[r]?.map fun c => lookup (side c.toAndConstraint) (r - c.row)).getD Form.zero

/-- A port reading bits `low` to `low + length - 1` of committed vector `id` at lanes
`lane` onward. -/
structure PortSpec where
  id     : Nat
  low    : Nat
  lane   : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- The operands on side `side` of `count` gates: lane `k` of gate `g` is the form of row
`64 * g + k`. The lowered chip looks gates up in this array, so evaluation finds each row's
constraint once, not once per invocation. -/
def gateOperands (lookup : Nat → Nat → Form) (owners : Array PlacedConstraint)
    (side : AndConstraint → Nat) (numWords count : Nat) : Array (LocalOperand numWords) :=
  Array.ofFn fun g : Fin count =>
    operandOfForms numWords fun k => rowForm lookup owners side (64 * g.val + k.val)

/-- One invocation of `chip` as an R1CS chip named `name`, with ports `ports`, at the size its
layout gives it. The form table, the reversed expressions and each row's constraint are computed
once, before any gate. -/
def Chip.lower (chip : Chip) (name : String) (ports : List PortSpec) : R1CS.Chip :=
  let col := chip.column
  let table := chip.formTable
  let reversed := chip.expressions.reverse
  let lookup := lookupForm col reversed table
  let owners := rowOwners chip.placedConstraints
  let numWords := 2 ^ (chip.columnBits - 6)
  let gates := 2 ^ (chip.rowBits - 6)
  let aOperands := gateOperands lookup owners (·.a) numWords gates
  let bOperands := gateOperands lookup owners (·.b) numWords gates
  let cOperands := gateOperands lookup owners (·.c) numWords gates
  { name    := name
    wordLog := chip.columnBits - 6
    gateLog := chip.rowBits - 6
    numIO   := ports.length
    a := fun g => aOperands[g.val]'(by simp [aOperands, gates, gateOperands])
    b := fun g => bOperands[g.val]'(by simp [bOperands, gates, gateOperands])
    c := fun g => cOperands[g.val]'(by simp [cOperands, gates, gateOperands])
    io := fun p =>
      let port := ports[p.val]'(by simp)
      operandOfForms numWords fun k =>
        if port.lane ≤ k.val ∧ k.val < port.lane + port.length then
          ⟨[col port.id + port.low + (k.val - port.lane)], false⟩
        else Form.zero }

/-! ### Placing the columns once

`Chip.column` places every committed vector at each use, and the forms use it for every bit.
Compiled code runs the two definitions below in their place, with the columns placed once
(`Chip.formTable_eq_formTableOnce`, `Chip.lower_eq_lowerOnce`). -/

/-- The first column of each committed vector, from an array. -/
theorem Chip.column_eq_getD (chip : Chip) :
    (fun id => chip.columns.toArray.getD id 0) = chip.column := by
  funext id
  simp [Chip.column]

theorem Chip.column_eq_getD_at (chip : Chip) (id : Nat) :
    chip.columns.toArray.getD id 0 = chip.column id := by
  simp [Chip.column]

/-- `Chip.formTable`, with the columns placed once. -/
def Chip.formTableOnce (chip : Chip) : Array (Array Form) :=
  let columns := chip.columns.toArray
  formTableRev (fun id => columns.getD id 0) chip.expressions.reverse

@[csimp] theorem Chip.formTable_eq_formTableOnce : @Chip.formTable = @Chip.formTableOnce := by
  funext chip
  simp only [Chip.formTableOnce, Chip.formTable, Chip.column_eq_getD]

/-- `Chip.lower`, with the columns placed once. -/
def Chip.lowerOnce (chip : Chip) (name : String) (ports : List PortSpec) : R1CS.Chip :=
  let columns := chip.columns.toArray
  let col := fun id => columns.getD id 0
  let table := chip.formTable
  let reversed := chip.expressions.reverse
  let lookup := lookupForm col reversed table
  let owners := rowOwners chip.placedConstraints
  let numWords := 2 ^ (chip.columnBits - 6)
  let gates := 2 ^ (chip.rowBits - 6)
  let aOperands := gateOperands lookup owners (·.a) numWords gates
  let bOperands := gateOperands lookup owners (·.b) numWords gates
  let cOperands := gateOperands lookup owners (·.c) numWords gates
  { name    := name
    wordLog := chip.columnBits - 6
    gateLog := chip.rowBits - 6
    numIO   := ports.length
    a := fun g => aOperands[g.val]'(by simp [aOperands, gates, gateOperands])
    b := fun g => bOperands[g.val]'(by simp [bOperands, gates, gateOperands])
    c := fun g => cOperands[g.val]'(by simp [cOperands, gates, gateOperands])
    io := fun p =>
      let port := ports[p.val]'(by simp)
      operandOfForms numWords fun k =>
        if port.lane ≤ k.val ∧ k.val < port.lane + port.length then
          ⟨[col port.id + port.low + (k.val - port.lane)], false⟩
        else Form.zero }

@[csimp] theorem Chip.lower_eq_lowerOnce : @Chip.lower = @Chip.lowerOnce := by
  funext chip name ports
  simp only [Chip.lowerOnce, Chip.lower, Chip.column_eq_getD_at]

/-- The committed vectors of `chip` that an invocation's words hold. -/
def Chip.decode (chip : Chip) {numWords : Nat} (words : Fin numWords → Word) :
    Nat → Bits :=
  fun id i => columnBit words (chip.column id + i)

/-! ## Circuits

A circuit's regions become the system's regions, one for one, and each copy constraint one
I/O check: its committed placements are ports, and its public placements and constant are its
public operand. A region's chip gets a port for each distinct placement of one of its vectors, in
order of first use. Then, for each public value narrower than 64 bits, a check with no ports
pins the bits of its word above its width to zero, so that a public input has one encoding. -/

/-- The position of `port` in `ports`, appending it if it is not there. -/
def portIndex (ports : List PortSpec) (port : PortSpec) : List PortSpec × Nat :=
  match ports.findIdx? (· == port) with
  | some i => (ports, i)
  | none => (ports ++ [port], ports.length)

/-- An I/O check before its references are checked: its ports as (region, invocation, port),
its public bits as (lane, public word, bit), and its constant. -/
structure RawCheck where
  ports       : List (Nat × Nat × Nat)
  publicBits  : List (Nat × Nat × Nat)
  constant    : Nat

/-- The public bits a copy constraint places: bit `sourceLow + t` of the public value at lane
`destinationLow + t`. -/
def CopyConstraint.publicBits (c : CopyConstraint) : List (Nat × Nat × Nat) :=
  c.publics.flatMap fun p =>
    (List.range p.length).map fun t => (p.destinationLow + t, p.source, p.sourceLow + t)

/-- The port of a committed placement. -/
def Placement.port (p : Placement InvocationVector) : PortSpec :=
  ⟨p.source.committed, p.sourceLow, p.destinationLow, p.length⟩

/-- Gives placement `p` its port, adding the port to its region's if it is new, and its
reference (region, invocation, port) to `refs`, last first. -/
def portStep (acc : Array (List PortSpec) × List (Nat × Nat × Nat))
    (p : Placement InvocationVector) :
    Array (List PortSpec) × List (Nat × Nat × Nat) :=
  let (list, index) := portIndex acc.1[p.source.region]! p.port
  (acc.1.set! p.source.region list, (p.source.region, p.source.invocation, index) :: acc.2)

/-- Adds the check of copy constraint `c` to `checks`, last first, giving its placements ports. -/
def checkStep (acc : Array (List PortSpec) × List RawCheck) (c : CopyConstraint) :
    Array (List PortSpec) × List RawCheck :=
  let (ports, refs) := c.committed.foldl portStep (acc.1, [])
  (ports, ⟨refs.reverse, c.publicBits, c.constant⟩ :: acc.2)

/-- The ports of each of `regionCount` regions, and the checks of `constraints`, in order. -/
def assignPorts (regionCount : Nat) (constraints : List CopyConstraint) :
    Array (List PortSpec) × List RawCheck :=
  let (ports, checks) := constraints.foldl checkStep (Array.replicate regionCount [], [])
  (ports, checks.reverse)

/-- The checks that pin the bits of each public word above its value's width to zero. -/
def pinChecks (publicWidths : List Nat) : List RawCheck :=
  publicWidths.zipIdx.filterMap fun (width, word) =>
    if width < 64 then
      some ⟨[], (List.range (64 - width)).map fun t => (width + t, word, width + t), 0⟩
    else none

/-- Port reference (region, invocation, port), checked against `regions`. -/
def portRef? (regions : Array R1CS.Region) : Nat × Nat × Nat → Option (ChipIORef regions)
  | (r, inv, p) =>
    if hr : r < regions.size then
      if hi : inv < regions[r].invocations then
        if hp : p < regions[r].chip.numIO then some ⟨⟨r, hr⟩, ⟨inv, hi⟩, ⟨p, hp⟩⟩ else none
      else none
    else none

/-- Public bit (lane, public word, bit), checked against `pubWords` public words. -/
def publicRef? (pubWords : Nat) : Nat × Nat × Nat → Option (Nat × LocalBitRef pubWords)
  | (lane, word, bit) =>
    if h : word < pubWords ∧ bit < 64 then some (lane, ⟨⟨word, h.1⟩, ⟨bit, h.2⟩⟩) else none

/-- The public operand with bits `bits` at their lanes, and constant `constant`. Its lanes are
computed once, into an array. -/
def publicOperand {pubWords : Nat} (bits : List (Nat × LocalBitRef pubWords)) (constant : Nat) :
    LocalOperand pubWords :=
  let lanes := Array.ofFn fun k : Lane =>
    (bits.filterMap fun (lane, ref) => if lane = k.val then some ref else none).toArray
  { lanes := fun k => lanes[k.val]'(by simp [lanes]), const := BitVec.ofNat 64 constant }

/-- The check `c` with its references checked against `pubWords` public words and `regions`. -/
def RawCheck.toIOCheck? (pubWords : Nat) (regions : Array R1CS.Region) (c : RawCheck) :
    Option (IOCheck pubWords regions) := do
  let ports ← c.ports.mapM (portRef? regions)
  let bits ← c.publicBits.mapM (publicRef? pubWords)
  some { chipPorts := ports.toArray, pub := publicOperand bits c.constant }

instance (reg : R1CS.Region) : Decidable reg.Aligned := inferInstanceAs (Decidable (_ ∧ _))
instance (reg : R1CS.Region) (wordLog : Nat) : Decidable (reg.FitsWitness wordLog) :=
  inferInstanceAs (Decidable (_ ≤ _))
instance (a b c d : Nat) : Decidable (DisjointIntervals a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- `shape`, `regions` and `ioChecks` meet a chip system's conditions. -/
def ChipSystem.Valid (shape : Shape) (regions : Array R1CS.Region)
    (ioChecks : Array (IOCheck shape.publicWords regions)) : Prop :=
  (∀ reg ∈ regions.toList, reg.Aligned) ∧
    (∀ reg ∈ regions.toList, reg.FitsWitness shape.wordLog) ∧
    (∀ reg ∈ regions.toList, reg.gateEnd ≤ shape.numGates) ∧
    regions.toList.Pairwise (fun r₁ r₂ =>
      DisjointIntervals r₁.wordBase r₁.wordEnd r₂.wordBase r₂.wordEnd) ∧
    regions.toList.Pairwise (fun r₁ r₂ =>
      DisjointIntervals r₁.gateBase r₁.gateEnd r₂.gateBase r₂.gateEnd) ∧
    ioChecks.size ≤ shape.numCopies

instance (shape : Shape) (regions : Array R1CS.Region)
    (ioChecks : Array (IOCheck shape.publicWords regions)) :
    Decidable (ChipSystem.Valid shape regions ioChecks) := by
  unfold ChipSystem.Valid; infer_instance

/-- The chip system of `shape`, `regions` and `ioChecks`, which meet its conditions. -/
abbrev ChipSystem.ofValid (shape : Shape) (regions : Array R1CS.Region)
    (ioChecks : Array (IOCheck shape.publicWords regions))
    (h : ChipSystem.Valid shape regions ioChecks) : ChipSystem :=
  { toShape := shape, regions, ioChecks, regionsAligned := h.1, regionsFit := h.2.1,
    gatesFit := h.2.2.1, wordsDisjoint := h.2.2.2.1, gatesDisjoint := h.2.2.2.2.1,
    ioChecksFit := h.2.2.2.2.2 }

/-- The chip system of `shape`, `regions` and `ioChecks`, if they meet its conditions. -/
def checkedSystem (shape : Shape) (regions : Array R1CS.Region)
    (ioChecks : Array (IOCheck shape.publicWords regions)) : Option ChipSystem :=
  if h : ChipSystem.Valid shape regions ioChecks then some (ChipSystem.ofValid _ _ _ h) else none

/-- The layout of circuit `S`. -/
def Circuit.layout (S : Circuit) : CircuitLayout := CircuitLayout.new S.regions.toList

/-- The ports of each region of `S`. -/
def Circuit.ports (S : Circuit) : Array (List PortSpec) :=
  (assignPorts S.regions.size S.copyConstraints).1

/-- The checks of `S`: one per copy constraint, then the pins. -/
def Circuit.rawChecks (S : Circuit) : List RawCheck :=
  (assignPorts S.regions.size S.copyConstraints).2 ++ pinChecks S.publicWidths.toList

/-- The regions of `S`'s chip system: each chip lowered with its ports, at its layout. -/
def Circuit.chipRegions (S : Circuit) : Array R1CS.Region :=
  let ports := S.ports
  let layout := S.layout
  S.regions.mapIdx fun i r =>
    { chip := r.chip.lower r.name ports[i]!, invocations := r.invocations,
      wordBase := layout.columnOffsets.getD i 0 / 64,
      gateBase := layout.rowOffsets.getD i 0 / 64 }

/-- The sizes of `S`'s chip system. -/
abbrev Circuit.shape (S : Circuit) : Shape :=
  ⟨S.publicWidths.size, S.layout.columnBits - 6, S.layout.rowBits - 6, ceilLog2 S.rawChecks.length⟩

/-- The chip system of circuit `S`, or `none` if it does not meet a chip system's conditions,
a chip's rows do not fit it, a private input lives in no call input, or it has an error
(`Circuit.errors`). -/
def Circuit.lower (S : Circuit) : Option ChipSystem :=
  if S.privatesHomed ∧ S.errors.isEmpty ∧ S.regions.all (·.chip.RowsFit) then
    let regions := S.chipRegions
    match S.rawChecks.mapM (·.toIOCheck? S.publicWidths.size regions) with
    | some ioChecks => checkedSystem S.shape regions ioChecks.toArray
    | none => none
  else none

/-! ## What a witness holds -/

/-- The bits of invocation vector `v` that witness `W` of `C` holds, read with the layout of
`S`'s chip; zero if `C` has no such invocation. -/
def vectorBits (S : Circuit) (C : ChipSystem) (W : Witness C.wordLog) (v : InvocationVector) :
    Bits :=
  if h : v.region < C.regions.size then
    if hi : v.invocation < C.regions[v.region].invocations then
      (S.regions[v.region]!).chip.decode (C.regions[v.region].sliceWitness W ⟨v.invocation, hi⟩
        (C.regionsFit _ (Array.getElem_mem_toList h)))
        v.committed
    else fun _ => false
  else fun _ => false

/-- The bits of public value `id`, or zero if there is no such public word. -/
def publicBits (C : ChipSystem) (pub : PublicInput C.publicWords) (id : Nat) : Bits :=
  if h : id < C.publicWords then fun i => (pub ⟨id, h⟩).getLsbD i else fun _ => false

/-- The low `w` bits of public word `j`: the `w`-bit value it holds. Zero if there is no such
word. -/
def publicWord (w : Nat) (C : ChipSystem) (pub : PublicInput C.publicWords) (j : Nat) :
    BitVec w :=
  if h : j < C.publicWords then (pub ⟨j, h⟩).setWidth w else 0

/-- The public input holding `w`-bit words `xs`, one per public word, zero-extended; any later
public words are zero. -/
def encodeWords {w n : Nat} (C : ChipSystem) (xs : Vector (BitVec w) n) :
    PublicInput C.publicWords :=
  fun j => if h : j.val < n then xs[j.val].setWidth 64 else 0

/-- The first `n` public words of `pub`, as `w`-bit words. -/
def decodeWords (w n : Nat) (C : ChipSystem) (pub : PublicInput C.publicWords) :
    Vector (BitVec w) n :=
  Vector.ofFn fun j => publicWord w C pub j

end Arithmetization
