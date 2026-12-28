import Epoch.Arithmetization.Log
import Epoch.R1CS.Chips

/-!
# Compiling a log to the chip R1CS

A log becomes a `ChipSystem` of `Epoch/R1CS/Chips.lean`, in steps that are each a function of
the log:

- **Frames.** The program is frame 0, and each call has the frame the log gives it; the frames in
  the order the log reaches them are 0, 1, 2, … (`Entry.framesAll`, for a framed log).
- **Copy constraints.** Each stored value, assertion and call input is a term that must be zero,
  read in the frame of the program that wrote it (`Entry.copiesAll`). Two that follow one
  another, of one frame, and together fit 64 bits are joined into one (`joinCopies`).
- **Chips.** Each distinct chip among the frames is one region, and a frame is the next
  invocation of its chip's region.
- **Layout.** A chip's committed vectors are columns: its inputs, then each vector in the order
  the program committed it, a vector of 64 bits or more at the next multiple of 64 and a
  narrower one at the next free column, as the reference's builder places them, 64 columns to a
  word. Its rows are placed likewise, 64 to a gate. A row reads only its own frame.
- **Checks.** A copy constraint is cut into checks of 64 bits. Each run of bits it reads from one
  vector is a port of that vector's chip.
- **Public words.** A circuit's public words are its own first committed vectors, as a chip's
  inputs are its first: committed vector `j` of the circuit's frame is public word `j`, by one
  check each, which reads the vector as a copy constraint does.

A variable the log never committed and a bit above a vector's width read as zero.

This is the executable compiler. `compile` checks the placement of the regions and returns
`none` if it fails; it never does (`Circuit.compile_eq_compiled`).
-/

namespace Arithmetization

open R1CS

/-- The least `k` with `n ≤ 2 ^ k`. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The first multiple of `w` at or after `cursor`; the cursor itself when `w` is 0. -/
def nextMultiple (cursor w : Nat) : Nat := if w = 0 then cursor else (cursor + w - 1) / w * w

/-- The alignment of a block of `width` bits: a block of a word or more starts a word, and a
narrower one follows the block before it. A program asks for more with `Entry.align`. -/
def blockAlignment (width : Nat) : Nat := if 64 ≤ width then 64 else 1

/-! ## Frames and copy constraints -/

/-- A chip as the compiler sees it: its name, its inputs' widths and its log. -/
structure ChipBody where
  /-- The chip's name. -/
  name   : String
  /-- The widths of the chip's inputs, its committed vectors `0` onward. -/
  inputs : List Nat
  /-- The chip's log. -/
  body   : List Entry
  deriving Inhabited

/-- `x` and `y` are the same chip. -/
def ChipBody.same (x y : ChipBody) : Bool :=
  x.name == y.name && x.inputs == y.inputs && Entry.sameAll x.body y.body

mutual
/-- The frame and chip of each call of `e`, in a program at frame `base`, in the order the log
reaches them. -/
def Entry.frames (base : Nat) : Entry → List (Nat × ChipBody)
  | .call name inputs _ body frame _ =>
    (base + frame, ⟨name, inputs, body⟩) :: Entry.framesAll (base + frame) body
  | _ => []

/-- `Entry.frames`, over a list. -/
def Entry.framesAll (base : Nat) : List Entry → List (Nat × ChipBody)
  | [] => []
  | e :: es => e.frames base ++ Entry.framesAll base es
end

/-- A copy constraint: `term`, read in the program at frame `base`, is zero on its low `width`
bits. -/
structure Copy where
  /-- The frame of the program that wrote the constraint. -/
  base  : Nat
  /-- The term that must be zero. -/
  term  : Term
  /-- The number of bits on which it must be zero. -/
  width : Nat

/-- The copy constraint holds in `env`. -/
def Copy.Holds (env : Env) (c : Copy) : Prop :=
  ∀ i < c.width, c.term.eval (env.shift c.base) i = false

/-- `value` XOR the low `width` bits of committed vector `id` of frame `frame`: zero when they
are equal. -/
def equated (value : Term) (frame id width : Nat) : Term :=
  { value with terms := ⟨.vec frame id, 0, 0, width⟩ :: value.terms }

/-- The first column after inputs of widths `widths`, bound to `args`, laid out from column
`cursor` as `ChipBody.columns` lays a chip's inputs out. -/
def inputsEnd : Nat → List Nat → List Term → Nat
  | cursor, width :: widths, _ :: args =>
    inputsEnd (nextMultiple cursor (blockAlignment width) + width) widths args
  | cursor, _, _ => cursor

/-- The inputs of the chip called at frame `frame`, from vector `first` on, each XOR its
argument, side by side in a value of `total` bits: input `j` at the column `ChipBody.columns`
gives it, when laid out from column `cursor`. It is zero when each input is its argument. An
argument that is the input itself adds nothing. -/
def packedInputs (frame total : Nat) : Nat → Nat → List Nat → List Term → Value total
  | first, cursor, width :: widths, arg :: args =>
    let column := nextMultiple cursor (blockAlignment width)
    let rest := packedInputs frame total (first + 1) (column + width) widths args
    if isOwnInput arg frame first width then rest
    else ((⟨equated arg frame first width, rfl⟩ : Value arg.width).place 0 width column total).xor
      rest
  | _, _, _, _ => Value.constant total 0

/-- The checks of a copy constraint of `width` bits: bits `low` to `high - 1` for each 64. -/
def chunks (width : Nat) : List (Nat × Nat) :=
  (List.range ((width + 63) / 64)).map fun j => (64 * j, min width (64 * j + 64))

/-- The copy constraints that the inputs of the chip called at frame `frame` are `args`: one for
each word of the callee's input columns that some argument binds, so that each is one check, as
the reference prover's builder binds a call's arguments. -/
def inputCopies (base frame : Nat) (widths : List Nat) (args : List Term) : List Copy :=
  let total := inputsEnd 0 widths args
  let packed := packedInputs frame total 0 0 widths args
  (chunks total).filterMap fun (low, high) =>
    let word := packed.slice low (high - low)
    if word.term.terms = [] ∧ word.term.constant = 0 then none
    else some ⟨base, word.term, high - low⟩

mutual
/-- The copy constraints of entry `e`, in a program at frame `base`. -/
def Entry.copies (base : Nat) : Entry → List Copy
  | .store id width value => [⟨base, equated value 0 id width, width⟩]
  | .assertZero value => [⟨base, value, value.width⟩]
  | .call _ inputs _ body frame args =>
    inputCopies base frame inputs args ++ Entry.copiesAll (base + frame) body
  | _ => []

/-- `Entry.copies`, over a list. -/
def Entry.copiesAll (base : Nat) : List Entry → List Copy
  | [] => []
  | e :: es => e.copies base ++ Entry.copiesAll base es
end

/-- Copy constraints `c` and `d`, of one frame, as one: `c` on the low `c.width` bits, and `d`
above them. It holds exactly when both do (`Copy.holds_join`). -/
def Copy.join (c d : Copy) : Copy :=
  let width := c.width + d.width
  ⟨c.base, (((⟨c.term, rfl⟩ : Value c.term.width).place 0 c.width 0 width).xor
    ((⟨d.term, rfl⟩ : Value d.term.width).place 0 d.width c.width width)).term, width⟩

/-- `copies`, with each copy constraint joined to the one after it when both are of one frame and
together fit one check, in the order given. Two copies of 32 bits side by side are one check of
64, not two half-empty ones. -/
def joinCopies : List Copy → List Copy
  | [] => []
  | c :: rest =>
    match joinCopies rest with
    | d :: ds => if c.base = d.base ∧ c.width + d.width ≤ 64 then c.join d :: ds else c :: d :: ds
    | [] => [c]

/-! ## One chip -/

/-- A row's affine form over a chip's columns: the columns XORed, and a constant bit. -/
structure RowForm where
  /-- The columns XORed into the form. -/
  cols  : List Nat := []
  /-- The constant XORed into the form. -/
  const : Bool := false

instance : Inhabited RowForm := ⟨{}⟩

/-- Where a chip's vectors and rows go. -/
structure ChipLayout where
  /-- The first column and the width of each committed vector, by id. -/
  columns : Array (Nat × Nat) := #[]
  /-- The number of columns in use. -/
  usedColumns : Nat := 0
  /-- The forms of each row, on sides `a`, `b` and `c`. -/
  rows : Array (RowForm × RowForm × RowForm) := #[]
  deriving Inhabited

/-- Gives committed vector `id`, of `width` bits, the next columns. -/
def ChipLayout.addVector (l : ChipLayout) (id width : Nat) : ChipLayout :=
  let column := nextMultiple l.usedColumns (blockAlignment width)
  let columns := if id < l.columns.size then l.columns
    else l.columns ++ Array.replicate (id + 1 - l.columns.size) (0, 0)
  { l with columns := columns.setIfInBounds id (column, width), usedColumns := column + width }

/-- The column of bit `bit` of committed vector `id`, if the vector has that bit. -/
def ChipLayout.column? (l : ChipLayout) (id bit : Nat) : Option Nat :=
  match l.columns[id]? with
  | some (column, width) => if bit < width then some (column + bit) else none
  | none => none

/-- `cols` with each two equal neighbours dropped. -/
def cancelAdjacent : List Nat → List Nat
  | a :: b :: rest => if a = b then cancelAdjacent rest else a :: cancelAdjacent (b :: rest)
  | cols => cols

/-- `cols` sorted, with each column that occurs twice dropped twice: a set under XOR. -/
def cancelPairs (cols : List Nat) : List Nat := cancelAdjacent (cols.mergeSort (· ≤ ·))

/-- The form of bit `row` of `t`, reading only the chip's own frame. -/
def ChipLayout.form (l : ChipLayout) (t : Term) (row : Nat) : RowForm :=
  let cols := t.terms.filterMap fun p =>
    if p.destinationLow ≤ row ∧ row < p.destinationLow + p.length then
      match p.source with
      | .vec 0 id => l.column? id (p.sourceLow + (row - p.destinationLow))
      | _ => none
    else none
  ⟨cancelPairs cols, t.constant.testBit row⟩

/-- `rows`, then the rows `a ∧ b = c`, `width` of them, at the next multiple of their
alignment. -/
def ChipLayout.addRows (l : ChipLayout) (rows : Array (RowForm × RowForm × RowForm))
    (a b c : Term) (width : Nat) : Array (RowForm × RowForm × RowForm) :=
  let first := nextMultiple rows.size (blockAlignment width)
  rows ++ Array.replicate (first - rows.size) default ++ Array.ofFn fun i : Fin width =>
    (l.form a i.val, l.form b i.val, l.form c i.val)

/-- The layout after entry `e`'s vector, if it commits one. -/
def ChipLayout.columnStep (l : ChipLayout) : Entry → ChipLayout
  | .commit id width _ => l.addVector id width
  | .store id width _ => l.addVector id width
  | .align true _ => { l with usedColumns := nextMultiple l.usedColumns 64 }
  | _ => l

/-- The columns of a chip: its inputs', then those of its log's vectors, in order. -/
def ChipBody.columns (chip : ChipBody) : ChipLayout :=
  chip.body.foldl ChipLayout.columnStep
    (chip.inputs.zipIdx.foldl (fun l (width, id) => l.addVector id width) {})

/-- `rows`, then entry `e`'s rows, if it has any. -/
def ChipLayout.rowStep (l : ChipLayout) (rows : Array (RowForm × RowForm × RowForm)) :
    Entry → Array (RowForm × RowForm × RowForm)
  | .row a b c width => l.addRows rows a b c width
  | .align _ true => rows ++ Array.replicate (nextMultiple rows.size 64 - rows.size) default
  | _ => rows

/-- The layout of a chip: its columns, then its log's rows, in order, over those columns. -/
def ChipBody.layout (chip : ChipBody) : ChipLayout :=
  { chip.columns with rows := chip.body.foldl chip.columns.rowStep #[] }

/-- log2 of the words of one invocation: at least two words. The reference prover commits a
witness in pairs of words and places each call at a pair of its own, so it refuses a chip
whose calls are one word apart. -/
def ChipLayout.wordLog (l : ChipLayout) : Nat := max 1 (ceilLog2 ((l.usedColumns + 63) / 64))

/-- log2 of the gates of one invocation: at least one gate. -/
def ChipLayout.gateLog (l : ChipLayout) : Nat := ceilLog2 ((l.rows.size + 63) / 64)

/-- The bit reference of column `c`, if it lies in `numWords` words. -/
def columnRef? (numWords c : Nat) : Option (LocalBitRef numWords) :=
  if h : c / 64 < numWords then some ⟨⟨c / 64, h⟩, ⟨c % 64, Nat.mod_lt _ (by decide)⟩⟩ else none

/-- The operand whose lane `k` is form `lane k`. -/
def operandOfForms (numWords : Nat) (lane : Lane → RowForm) : LocalOperand numWords :=
  let refs := Array.ofFn fun k : Lane => ((lane k).cols.filterMap (columnRef? numWords)).toArray
  { lanes := fun k => refs[k.val]'(by simp [refs])
    const := pack64 fun k => (lane k).const }

/-- A port reading `length` columns from `column` on, at lanes `lane` onward. -/
structure PortSpec where
  /-- The first column the port reads. -/
  column : Nat
  /-- The first lane of the port's word that the columns go to. -/
  lane   : Nat
  /-- The number of columns the port reads. -/
  length : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One invocation of a chip as an R1CS chip, with ports `ports`. -/
def ChipLayout.lower (l : ChipLayout) (name : String) (ports : List PortSpec) : R1CS.Chip :=
  let numWords := 2 ^ l.wordLog
  let side := fun (pick : RowForm × RowForm × RowForm → RowForm) =>
    Array.ofFn fun g : Fin (2 ^ l.gateLog) =>
      operandOfForms numWords fun k => pick (l.rows.getD (64 * g.val + k.val) default)
  let a := side (·.1)
  let b := side (·.2.1)
  let c := side (·.2.2)
  let io := ports.toArray.map fun port => operandOfForms numWords fun k =>
    if port.lane ≤ k.val ∧ k.val < port.lane + port.length then
      ⟨[port.column + (k.val - port.lane)], false⟩
    else default
  { name, wordLog := l.wordLog, gateLog := l.gateLog, numIO := io.size
    a := fun g => a[g.val]'(by simp [a, side])
    b := fun g => b[g.val]'(by simp [b, side])
    c := fun g => c[g.val]'(by simp [c, side])
    io := fun p => io[p.val] }

/-! ## Regions, invocations and ports -/

/-- `chips`, with `chip` added if it is not among them. -/
def addChip (chips : List ChipBody) (chip : ChipBody) : List ChipBody :=
  if chips.any (·.same chip) then chips else chips ++ [chip]

/-- `xs`, with `x` added if it is not among them. -/
def addNew {α : Type} [DecidableEq α] (xs : List α) (x : α) : List α :=
  if x ∈ xs then xs else xs ++ [x]

/-- What the compiler knows of a log's frames: the chip of each, the distinct chips and their
layouts, and each frame's region and invocation. -/
structure Tables where
  /-- Each frame's chip: the program's own at 0, then each call's. -/
  frames     : Array ChipBody
  /-- The distinct chips: one region each. -/
  chips      : Array ChipBody
  /-- Each chip's layout. -/
  layouts    : Array ChipLayout
  /-- Each frame's region: its chip's place among the distinct chips. -/
  region     : Array Nat
  /-- Each frame's invocation: the number of earlier frames of its region. -/
  invocation : Array Nat

/-- The tables of the frames `frames`. -/
def Tables.of (frames : List ChipBody) : Tables :=
  let chips := frames.foldl addChip []
  let region := frames.map fun chip => chips.findIdx (·.same chip)
  { frames := frames.toArray, chips := chips.toArray, layouts := (chips.map (·.layout)).toArray
    region := region.toArray
    invocation := (List.range region.length).map (fun k =>
      (region.take k).count (region.getD k 0)) |>.toArray }

/-- The number of invocations of region `r`. -/
def Tables.count (T : Tables) (r : Nat) : Nat := T.region.toList.count r

/-- The first column and the width of committed vector `id` of frame `frame`, if the frame is one
of the log's and its chip has the vector. -/
def Tables.vector? (T : Tables) (frame id : Nat) : Option (Nat × Nat) :=
  match T.region[frame]? with
  | some r =>
    match T.layouts[r]? with
    | some l => l.columns[id]?
    | none => none
  | none => none

/-- What placement `p` of a term read at frame `base` contributes to the check of bits `low` to
`high - 1`, if it reads a committed vector there: the frame, and the port of its bits. -/
def Tables.port? (T : Tables) (base low high : Nat) (p : Placement Var) :
    Option (Nat × PortSpec) :=
  let start := max p.destinationLow low
  let stop := min (p.destinationLow + p.length) high
  let sourceLow := p.sourceLow + (start - p.destinationLow)
  if start < stop then
    match T.vector? (base + p.source.frame) p.source.id with
    | some (column, width) =>
      if sourceLow < width then
        some (base + p.source.frame,
          ⟨column + sourceLow, start - low, min (stop - start) (width - sourceLow)⟩)
      else none
    | none => none
  else none

/-- What the check of public word `j` reads of the circuit's own frame, as a copy constraint:
committed vector `j`, whole. The check XORs the public word into it (`Tables.publicCheck`). -/
def publicCopy (j : Nat) : Copy := ⟨0, .whole 64 (.vec 0 j), 64⟩

/-- The ports the copy constraints `copies` read, each with its frame, after those the checks
of `publicWords` public words read. -/
def Tables.requests (T : Tables) (publicWords : Nat) (copies : List Copy) :
    List (Nat × PortSpec) :=
  ((List.range publicWords).map publicCopy ++ copies).flatMap fun c =>
    (chunks c.width).flatMap fun (low, high) => c.term.terms.filterMap (T.port? c.base low high)

/-- The ports of each region: those read from its frames, once each. -/
def Tables.ports (T : Tables) (publicWords : Nat) (copies : List Copy) :
    Array (List PortSpec) :=
  let requests := T.requests publicWords copies
  Array.ofFn fun r : Fin T.chips.size =>
    (requests.filterMap fun (frame, port) =>
      if T.region.getD frame 0 = r.val then some port else none).foldl addNew []

/-- A check before its references are checked: its ports as (region, invocation, port), the
public word it reads if it reads one, and its constant. -/
structure RawCheck where
  /-- The ports, as (region, invocation, port). -/
  ports      : List (Nat × Nat × Nat) := []
  /-- The public word XORed into the check, if there is one. -/
  publicWord : Option Nat := none
  /-- The constant XORed into the check. -/
  constant   : Nat := 0

/-- The check of bits `low` to `high - 1` of copy constraint `c`, with `ports` each region's
ports. -/
def Tables.check (T : Tables) (ports : Array (List PortSpec)) (c : Copy) (low high : Nat) :
    RawCheck :=
  { ports := (c.term.terms.filterMap (T.port? c.base low high)).map fun (frame, port) =>
      (T.region.getD frame 0, T.invocation.getD frame 0,
        (ports.getD (T.region.getD frame 0) []).idxOf port)
    constant := (c.term.constant % 2 ^ high) / 2 ^ low }

/-- The check that committed vector `j` of the circuit's own frame is public word `j`. -/
def Tables.publicCheck (T : Tables) (ports : Array (List PortSpec)) (j : Nat) : RawCheck :=
  { T.check ports (publicCopy j) 0 64 with publicWord := some j }

/-- The checks of `publicWords` public words, then those of the copy constraints `copies`. -/
def Tables.checks (T : Tables) (ports : Array (List PortSpec)) (publicWords : Nat)
    (copies : List Copy) : List RawCheck :=
  (List.range publicWords).map (T.publicCheck ports) ++
    copies.flatMap fun c => (chunks c.width).map fun (low, high) => T.check ports c low high

/-! ## The system -/

/-- Places spans of `(log2 of alignment, length)`, largest alignment first and otherwise in the
order given, each at the next multiple of its alignment. Returns each span's offset, in the
order given, and log2 of the total. -/
def placeSpans (spans : List (Nat × Nat)) : List Nat × Nat :=
  let order := (List.range spans.length).mergeSort fun i j =>
    (spans.getD j (0, 0)).1 ≤ (spans.getD i (0, 0)).1
  let (offsets, cursor) := order.foldl (fun (offsets, cursor) i =>
    let (alignment, length) := spans.getD i (0, 0)
    let offset := nextMultiple cursor (2 ^ alignment)
    (offsets.set i offset, offset + length)) (List.replicate spans.length 0, 0)
  (offsets, max (ceilLog2 cursor) ((spans.map (·.1)).foldl max 0))

/-- Port reference (region, invocation, port), checked against `regions`. -/
def portRef? (regions : Array R1CS.Region) : Nat × Nat × Nat → Option (ChipIORef regions)
  | (r, inv, p) =>
    if hr : r < regions.size then
      if hi : inv < regions[r].invocations then
        if hp : p < regions[r].chip.numIO then some ⟨⟨r, hr⟩, ⟨inv, hi⟩, ⟨p, hp⟩⟩ else none
      else none
    else none

/-- The public operand of public word `word`, if there is one and it is among `pubWords`, and
constant `constant`. -/
def publicOperand (pubWords : Nat) (word : Option Nat) (constant : Nat) :
    LocalOperand pubWords :=
  match word with
  | some j =>
    if h : j < pubWords then { LocalOperand.ofWord ⟨j, h⟩ with const := BitVec.ofNat 64 constant }
    else { LocalOperand.zero with const := BitVec.ofNat 64 constant }
  | none => { LocalOperand.zero with const := BitVec.ofNat 64 constant }

/-- The check `c` over `pubWords` public words and `regions`. A reference to a port or a public
word that is not there is left out. -/
def RawCheck.toIOCheck (pubWords : Nat) (regions : Array R1CS.Region) (c : RawCheck) :
    IOCheck pubWords regions :=
  { chipPorts := (c.ports.filterMap (portRef? regions)).toArray
    pub := publicOperand pubWords c.publicWord c.constant }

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
def ChipSystem.ofValid (shape : Shape) (regions : Array R1CS.Region)
    (ioChecks : Array (IOCheck shape.publicWords regions))
    (h : ChipSystem.Valid shape regions ioChecks) : ChipSystem :=
  { toShape := shape, regions, ioChecks,
    regionsAligned := let ⟨aligned, _⟩ := h; aligned,
    regionsFit := let ⟨_, fit, _⟩ := h; fit,
    gatesFit := let ⟨_, _, gatesFit, _⟩ := h; gatesFit,
    wordsDisjoint := let ⟨_, _, _, wordsDisjoint, _⟩ := h; wordsDisjoint,
    gatesDisjoint := let ⟨_, _, _, _, gatesDisjoint, _⟩ := h; gatesDisjoint,
    ioChecksFit := let ⟨_, _, _, _, _, ioChecksFit⟩ := h; ioChecksFit }

/-- The chip system of `shape`, `regions` and `ioChecks`, if they meet its conditions. -/
def checkedSystem (shape : Shape) (regions : Array R1CS.Region)
    (ioChecks : Array (IOCheck shape.publicWords regions)) : Option ChipSystem :=
  if h : ChipSystem.Valid shape regions ioChecks then
    some (ChipSystem.ofValid shape regions ioChecks h)
  else none

/-- A circuit: a program's log, and the number of its public words, which are the program's
inputs as a chip's inputs are its own: its committed vectors `0` onward, of 64 bits each. A
circuit constrains what it reads of them: a bit of a public word that nothing reads is
unconstrained. -/
structure Circuit where
  /-- The number of public words. -/
  publicWords  : Nat
  /-- The program's log. -/
  log          : List Entry
  /-- The frames the circuit takes: its own and those of the chips it calls. -/
  frames       : Nat
  /-- The log's calls take the frames after the circuit's own. -/
  framed       : Entry.FramedAll log 1 frames
  /-- The log's vectors are numbered in order, from the public words. -/
  numbered     : ∃ hi, Entry.NumberedAll log publicWords hi

/-- The public words of a circuit of `n`: its own committed vectors `0` onward. -/
def publicValues (n : Nat) : Vector (Value 64) n := Wires.ofVectors 0 0

/-- The counters a circuit's program starts from: its public words committed, and no chip
called. -/
def Circuit.start (publicWords : Nat) : Counters := { committed := publicWords, frames := 1 }

/-- The circuit of `program`, which is given its `publicWords` public words. -/
def Circuit.of {α : Type} (publicWords : Nat)
    (program : Vector (Value 64) publicWords → CircuitM α) : Circuit :=
  ⟨publicWords, ((program (publicValues _)).run (Circuit.start publicWords)).2.2,
    ((program (publicValues _)).run (Circuit.start publicWords)).2.1.frames,
    (program (publicValues _)).framed (Circuit.start publicWords),
    _, (program (publicValues _)).numbered (Circuit.start publicWords)⟩

/-- The chip of the circuit's own frame: its inputs are the public words. -/
def Circuit.root (circuit : Circuit) : ChipBody :=
  ⟨"circuit", List.replicate circuit.publicWords 64, circuit.log⟩

/-- The chip of each of the circuit's frames: its own, then each call's. -/
def Circuit.frameChips (circuit : Circuit) : List ChipBody :=
  circuit.root :: (Entry.framesAll 0 circuit.log).map (·.2)

/-- The circuit's tables. -/
def Circuit.tables (circuit : Circuit) : Tables := Tables.of circuit.frameChips

/-- The circuit's copy constraints: its log's, joined where two fit one check. -/
def Circuit.copies (circuit : Circuit) : List Copy := joinCopies (Entry.copiesAll 0 circuit.log)

/-- The spans `placeSpans` places the regions of tables `T` by, each chip's of log2 size `key`:
its `wordLog` in the witness, its `gateLog` in the gates. -/
def Tables.spans (T : Tables) (key : ChipLayout → Nat) : List (Nat × Nat) :=
  T.layouts.toList.zipIdx.map fun (l, i) => (key l, T.count i * 2 ^ key l)

/-- The regions of tables `T` with ports `ports`: one for each distinct chip, placed in the
witness and the gates. -/
def Tables.regions (T : Tables) (ports : Array (List PortSpec)) : Array R1CS.Region :=
  let wordOffsets := (placeSpans (T.spans (·.wordLog))).1
  let gateOffsets := (placeSpans (T.spans (·.gateLog))).1
  T.layouts.mapIdx fun i l =>
    { chip := l.lower (T.chips.getD i default).name (ports.getD i [])
      invocations := T.count i
      wordBase := wordOffsets.getD i 0, gateBase := gateOffsets.getD i 0 }

/-- The shape of tables `T` with `publicWords` public words and `checks` checks: log2 of its
words, gates and checks. -/
def Tables.shape (T : Tables) (publicWords checks : Nat) : Shape :=
  ⟨publicWords, (placeSpans (T.spans (·.wordLog))).2, (placeSpans (T.spans (·.gateLog))).2,
    ceilLog2 checks⟩

/-- Each region's ports. -/
def Circuit.ports (circuit : Circuit) : Array (List PortSpec) :=
  circuit.tables.ports circuit.publicWords circuit.copies

/-- The circuit's checks: those of its public words, then those of its copy constraints. -/
def Circuit.checks (circuit : Circuit) : List RawCheck :=
  circuit.tables.checks circuit.ports circuit.publicWords circuit.copies

/-- The circuit's regions. -/
def Circuit.regions (circuit : Circuit) : Array R1CS.Region :=
  circuit.tables.regions circuit.ports

/-- The circuit's shape. -/
def Circuit.shape (circuit : Circuit) : Shape :=
  circuit.tables.shape circuit.publicWords circuit.checks.length

/-- Checks `checks` as I/O checks over `pubWords` public words and `regions`. -/
def ioChecksOf (pubWords : Nat) (regions : Array R1CS.Region) (checks : List RawCheck) :
    Array (IOCheck pubWords regions) :=
  (checks.map (·.toIOCheck pubWords regions)).toArray

/-- Compiles a circuit: its chip system, if the placement of its regions is valid. Each step is
computed once: the tables, the copy constraints, the ports, the checks, the regions and the
shape, which are `Circuit.tables`, `Circuit.copies`, `Circuit.ports`, `Circuit.checks`,
`Circuit.regions` and `Circuit.shape`. -/
def Circuit.compile (circuit : Circuit) : Option ChipSystem :=
  let T := circuit.tables
  let copies := circuit.copies
  let ports := T.ports circuit.publicWords copies
  let checks := T.checks ports circuit.publicWords copies
  let regions := T.regions ports
  let shape := T.shape circuit.publicWords checks.length
  checkedSystem shape regions (ioChecksOf shape.publicWords regions checks)

/-- `compile`, as the steps' definitions. -/
theorem Circuit.compile_eq (circuit : Circuit) :
    circuit.compile = checkedSystem circuit.shape circuit.regions
      (ioChecksOf circuit.shape.publicWords circuit.regions circuit.checks) := rfl

end Arithmetization
