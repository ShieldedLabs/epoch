import Epoch.Arithmetization.Lowering
import Epoch.Check.Witness
import Epoch.Check.Bytes

/-!
# A circuit as a witness program

The encoding the witness generator of `witness/` (Rust) reads: each region's chip (its committed
vectors' widths and first columns, its expressions and witness sources, its invocations and where
they are placed), the widths of the private inputs, and every call of the program's log in order,
with each input vector's term. `Check.WitnessExport` and the other export programs write it.

The formats are 32-bit little-endian words, 64-bit for constants, masks and witness words, and
256-bit for private values and hint moduli. Tags follow the constructors' order in
`Epoch/Arithmetization/IR.lean` and `Epoch/Arithmetization/Log.lean`.
-/

open Arithmetization

namespace Check.WitnessProgram

open Check.Bytes

/-! ## Chips -/

def putOp (b : ByteArray) : Op → ByteArray
  | .committed id => putU32 (putU32 b 0) id
  | .constant value => putU64 (putU32 b 1) (value % 2 ^ 64)
  | .xor x y => putU32 (putU32 (putU32 b 2) x) y
  | .rotateRight x n => putU32 (putU32 (putU32 b 3) x) n
  | .shiftLeft x n => putU32 (putU32 (putU32 b 4) x) n
  | .broadcast x => putU32 (putU32 b 5) x
  | .slice x low => putU32 (putU32 (putU32 b 6) x) low
  | .place x low width => putU32 (putU32 (putU32 (putU32 b 7) x) low) width
  | .linear x masks =>
    masks.foldl (fun b m => putU64 b (m % 2 ^ 64)) (putU32 (putU32 (putU32 b 8) x) masks.length)

/-- A number below `2 ^ 256`, as four 64-bit words. -/
def putU256 (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range 4).foldl (fun b k => putU64 b (n / 2 ^ (64 * k) % 2 ^ 64)) b

/-- A hint's operation: its tag in `HintOp`'s order, then its modulus or width. -/
def putHintOp (b : ByteArray) : HintOp → ByteArray
  | .productRemainder p => putU256 (putU32 b 0) p
  | .productQuotient p => putU256 (putU32 b 1) p
  | .quotient p => putU256 (putU32 b 2) p
  | .fold j => putU256 (putU32 b 3) j
  | .cyclic j => putU256 (putU32 b 4) j
  | .negacyclic j => putU256 (putU32 b 5) j
  | .sumProductsRemainder p => putU256 (putU32 b 6) p
  | .sumProductsQuotient p => putU256 (putU32 b 7) p
  | .scalarSplit a c => putU256 (putU256 (putU32 b 8) a) c
  | .multiplyPointX => putU32 b 9
  | .multiplyPointY => putU32 b 10

/-- A hint's arguments: each a count of limbs, then each limb's position and width. -/
def putArguments (b : ByteArray) (args : List (List (Nat × Nat))) : ByteArray :=
  args.foldl (fun b limbs => limbs.foldl (fun b (x, w) => putU32 (putU32 b x) w)
    (putU32 b limbs.length)) (putU32 b args.length)

def putSource (b : ByteArray) : WitnessSource → ByteArray
  | .input => putU32 b 0
  | .and x y => putU32 (putU32 (putU32 b 1) x) y
  | .sum x y mask =>
    putU32 (putU32 (putU32 (putU32 (putU32 b 2) x) y) (if mask.isSome then 1 else 0)) (mask.getD 0)
  | .sumWithCarry x y c => putU32 (putU32 (putU32 (putU32 b 3) x) y) c
  | .carryOut x y c w => putU32 (putU32 (putU32 (putU32 (putU32 b 4) x) y) c) w
  | .expression x => putU32 (putU32 b 5) x
  | .andXor x y z => putU32 (putU32 (putU32 (putU32 b 6) x) y) z
  | .hint op args low => putU32 (putArguments (putHintOp (putU32 b 7) op) args) low

/-- A region: its name, invocations and placement (first word, log2 of an invocation's words),
then its chip. -/
def putRegion (b : ByteArray) (region : Region) (placed : R1CS.Region) : ByteArray := Id.run do
  let chip := region.chip
  let mut b := putString b region.name
  for v in [region.invocations, placed.wordBase, placed.chip.wordLog] do b := putU32 b v
  b := putU32s b chip.committedWidths.toArray
  b := putU32s b chip.columns.toArray
  b := putU32 b chip.expressions.length
  for e in chip.expressions do b := putOp (putU32 b e.width) e.op
  b := putU32 b chip.witnessSources.length
  for src in chip.witnessSources do b := putSource b src
  return b

/-! ## The log -/

def putVar (b : ByteArray) : Var → ByteArray
  | .call k id => putU32 (putU32 (putU32 b 0) k) id
  | .privateInput id => putU32 (putU32 (putU32 b 1) id) 0
  | .publicValue id => putU32 (putU32 (putU32 b 2) id) 0

/-- A term: its width, its placements (variable, source bit, destination bit, length) and its
constant. -/
def putTerm (b : ByteArray) (t : Term) : ByteArray :=
  let b := putU32 (putU32 b t.width) t.terms.length
  let b := t.terms.foldl (fun b p =>
    putU32 (putU32 (putU32 (putVar b p.source) p.sourceLow) p.destinationLow) p.length) b
  putU64 b (t.constant % 2 ^ 64)

/-- The calls of `entries`, composites flattened, in order: call `k`, with each input vector and
its term in the order of the chip's interface. -/
partial def calls : List Entry → Array (Nat × List (Nat × Term))
  | [] => #[]
  | .call T k inputs :: rest =>
    #[(k, ((Segment.flatten T.interface.inputs).map (·.1)).zip inputs.terms)] ++ calls rest
  | .composite _ entries :: rest => calls entries ++ calls rest
  | _ :: rest => calls rest

/-- The private inputs of `entries`: each one's id, width and the hint that computes it, if one
does. -/
partial def privateEntries : List Entry → List (Nat × Nat × Option HintSource)
  | [] => []
  | .privateInput id width source :: rest => (id, width, source) :: privateEntries rest
  | .composite _ entries :: rest => privateEntries entries ++ privateEntries rest
  | _ :: rest => privateEntries rest

/-- A private input: its width, then 0, or 1 and its hint (operation, arguments as lists of limb
terms, low bit). -/
def putPrivate (b : ByteArray) (width : Nat) : Option HintSource → ByteArray
  | none => putU32 (putU32 b width) 0
  | some h =>
    let b := putHintOp (putU32 (putU32 b width) 1) h.op
    let b := h.arguments.foldl (fun b limbs => limbs.foldl putTerm (putU32 b limbs.length))
      (putU32 b h.arguments.length)
    putU32 b h.low

/-- `assemble program publics` with the program run once, which `assemble` runs twice and an
export would run again for its log and its calls' homes: the circuit (as `assemble` gives it,
the program being a function), the homes, the log and the counters. -/
def assembleLog {α : Type} (program : CircuitM α) (publics : α → List Term) :
    Circuit × Homes × List Entry × Counters :=
  let r := program {}
  let once : CircuitM α := fun _ => r
  let (b, homes) := assembled once publics
  let c := b.finish
  ({ c with errors := logErrors once publics ++
      ((if c.errors.isEmpty && !c.PlacementsFit then
          ["a copy constraint reads past a vector's width"] else []) ++ c.errors) },
    homes, r.2.2, r.2.1)

/-- The witness program of the log `log`, whose calls are placed as `homes` say, assembled as
`S` and lowered as `C`. -/
def programBytes (log : List Entry) (homes : Homes) (S : Circuit) (C : R1CS.ChipSystem) :
    ByteArray := Id.run do
  let mut b := putU32 (putU32 "EWP2".toUTF8 C.wordLog) S.regions.size
  for (region, r) in S.regions.zipIdx do
    match C.regions[r]? with
    | some placed => b := putRegion b region placed
    | none => pure ()
  let entries := privateEntries log
  let count := entries.foldl (fun n (id, _) => max n (id + 1)) 0
  let table := entries.foldl (fun a (id, w, h) => a.set! id (w, h))
    (Array.replicate count ((0 : Nat), (none : Option HintSource)))
  b := putU32 b table.size
  for (w, h) in table do b := putPrivate b w h
  let calls := calls log
  b := putU32 b calls.size
  for (k, inputs) in calls do
    let (region, invocation) := homes[k]?.getD (0, 0)
    b := putU32 (putU32 (putU32 (putU32 b k) region) invocation) inputs.length
    for (id, term) in inputs do b := putTerm (putU32 b id) term
  return b

/-- The private values `values`, each as four 64-bit words, after their count. -/
def privatesBytes (values : Array Nat) : ByteArray :=
  values.foldl (fun b v => putU256 b v) (putU32 .empty values.size)

end Check.WitnessProgram
