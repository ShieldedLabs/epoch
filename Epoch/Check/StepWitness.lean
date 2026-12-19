import Epoch.Gadgets.DoubleAddStep
import Epoch.Check.Witness
import Epoch.Check.Bytes
import Epoch.Check.WitnessProgram
import Epoch.Check.Circuit
import Epoch.Check.FieldHints

/-!
# Export the double-and-add template as a witness program (study experiment)

`lake exe export-step DIR STEPS` writes a circuit of `STEPS` chained calls of
`Gadgets.DoubleAddStep.doubleAndAddOnce` (the step as a chip template), from points made by
chord additions, as `export-witness` writes the hash circuit: `DIR/program.bin`,
`DIR/privates.bin`, and with `check` Lean's witness `DIR/witness.bin`, after deciding with
`System.check` that it satisfies the lowered system.

The step's frame computes its own hints (`WitnessSource.hint`), so nothing here is specific to
it: the private inputs are the three points, the chord leaf's hints, and each field product
call's quotient and residues, computed from the call's inputs.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.DoubleAddStep

namespace Check.StepWitness

open Check.Bytes Check.Witness Check.FieldHints Check.WitnessProgram

/-! ## The circuit -/

/-- The tangent the steps are given: the generic case does not read it. -/
def tangentConstant : Nat := 12345

/-- `steps` chained steps from `a + b` with entry `a + c`, three private points: as the study's
harness, the points come out of calls (chord additions), which a step's arguments need. -/
def stepCircuit (steps : Nat) : CircuitM PointValue := do
  let a : PointValue := ⟨← privateFieldValue, ← privateFieldValue⟩
  let b : PointValue := ⟨← privateFieldValue, ← privateFieldValue⟩
  let c : PointValue := ⟨← privateFieldValue, ← privateFieldValue⟩
  let point ← chordAdd a b
  let entry ← chordAdd a c
  let mut p := point
  let tangent := FieldValue.constant tangentConstant
  for _ in [0:steps] do p ← doubleAndAddOnce p entry tangent
  return p

/-! ## The curve and the leaves' hints -/

def subtract (a b : Nat) : Nat := (a + prime - b % prime) % prime

def inverse (a : Nat) : Nat := Id.run do
  let mut result := 1
  let mut power := a % prime
  for i in [:255] do
    if (prime - 2).testBit i then result := result * power % prime
    power := power * power % prime
  return result

/-- The curve's generator, `(-1, 2)`, and the chord through two points with different `x`. -/
def generator : Nat × Nat := (prime - 1, 2)

def chord (a b : Nat × Nat) : Nat × Nat :=
  let s := subtract b.2 a.2 * inverse (subtract b.1 a.1) % prime
  let x := subtract (subtract (s * s) a.1) b.1
  (x, subtract (s * subtract a.1 x) a.2)

def double (a : Nat × Nat) : Nat × Nat :=
  let s := 3 * a.1 * a.1 % prime * inverse (2 * a.2) % prime
  let x := subtract (subtract (s * s) a.1) a.1
  (x, subtract (s * subtract a.1 x) a.2)

/-- The private inputs of a field product call for `a * b` (as `Check.Chord.productHints`). -/
def productHints (a b : Nat) : List Nat :=
  limbsOf (a * b / prime) ++ residuesOf [a, b, a * b / prime, a * b % prime]

/-- The chord addition's private inputs after its two points (as `Check.Chord.privateInputs`),
for two points with different `x`. -/
def chordHints (left right : Nat × Nat) : List Nat :=
  let (x, y) := left
  let (u, v) := right
  let run := subtract u x
  let slope := subtract v y * inverse run % prime
  let quotient := slope * slope / prime
  let square := slope * slope % prime
  let step := subtract x (subtract (subtract square x) u)
  [slope, quotient, square, slope * run % prime, slope * step % prime].flatMap limbsOf
    ++ residuesOf [slope, quotient, square] ++ productHints slope run ++ productHints slope step

/-- The calls of `entries` with their chips, composites flattened, in order. -/
partial def typedCalls : List Entry → List ((T : TypedChip) × Values T.interface.inputs)
  | [] => []
  | .call T _ inputs :: rest => ⟨T, inputs⟩ :: typedCalls rest
  | .composite _ entries :: rest => typedCalls entries ++ typedCalls rest
  | _ :: rest => typedCalls rest

/-- `values` with each field product call's private inputs, its quotient's limbs and the
residues, computed from the call's inputs `a` and `b` as the product chip's hints compute them:
the vectors those read are the program's, with `values` as its private inputs. -/
def withProductHints {α : Type} (program : CircuitM α) (values : Array Nat) : Array Nat :=
    Id.run do
  let privates := fun id => (values.getD id 0).testBit
  let calls := (computeCallsAll privates (fun _ _ => false) (#[], {}) (program {}).2.2).1
  let env := callsEnv privates (fun _ _ => false) calls
  let number := fun (bits : Bits) => (List.range 64).foldl
    (fun n i => if bits i then n + 2 ^ i else n) 0
  let mut values := values
  for ⟨T, inputs⟩ in typedCalls (program {}).2.2 do
    unless T.name == "pallas field product" do continue
    let terms := inputs.terms
    let limb := fun (k : Nat) => number ((terms.getD k default).eval env)
    let a := (List.range 4).foldl (fun n k => n + limb k * 2 ^ (64 * k)) 0
    let b := (List.range 4).foldl (fun n k => n + limb (4 + k) * 2 ^ (64 * k)) 0
    let ids := terms.filterMap fun t => match t.terms with
      | [p] => match p.source with
        | .privateInput id => if t.constant == 0 then some id else none
        | _ => none
      | _ => none
    -- Only the calls whose private inputs nothing has supplied: the frames'.
    if ids.all (values.getD · 0 == 0) then
      for (id, value) in ids.zip (productHints a b) do values := values.set! id value
  return values

/-! ## The export -/

def run (dir : System.FilePath) (steps : Nat) (check : Bool) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let a := generator
  let b := double generator
  let c := double b
  let given := ([a.1, a.2, b.1, b.2, c.1, c.2].flatMap limbsOf ++ chordHints a b ++
    chordHints a c).toArray
  let counted := ((stepCircuit steps) {}).2.1.privateInputs
  let values := withProductHints (stepCircuit steps)
    (given ++ Array.replicate (counted - given.size) 0)
  progress s!"privates: {values.size}, frame inputs {stepTemplate.frame.inputs.length} \
    ({← since start} ms)"
  let (S, homes, log, _) := assembleLog (stepCircuit steps) fun _ => []
  let some C := S.lower | IO.eprintln s!"the circuit does not lower: {S.errors}"; return 1
  progress s!"lowered: {C.regions.size} regions, {C.ioChecks.size} checks \
    ({S.copyConstraints.length} copy constraints), word_log {C.wordLog} ({← since start} ms)"
  for r in S.regions do
    progress s!"  region {r.name}: invocations {r.invocations}, inputs {r.chip.inputs.length}"
  IO.FS.createDirAll dir
  let program := programBytes log homes S C
  IO.FS.writeBinFile (dir / "program.bin") program
  IO.FS.writeBinFile (dir / "privates.bin") (values.foldl (fun b v =>
    (List.range 4).foldl (fun b k => putU64 b (v / 2 ^ (64 * k) % 2 ^ 64)) b)
      (putU32 .empty values.size))
  progress s!"program: {program.size} bytes ({← since start} ms)"
  if check then
    let a := assignment (stepCircuit steps) (fun _ => [])
      (fun id => (values.getD id 0).testBit) fun _ _ => false
    let words := witnessWords S C a
    progress s!"witness: {words.size} words ({← since start} ms)"
    IO.FS.writeBinFile (dir / "witness.bin") (words.foldl (fun b w => putU64 b w.toNat) .empty)
    let publics := assembledPublicWords C a
    let W : R1CS.Witness C.wordLog := fun i => BitVec.ofNat 64 (words[i.val]!).toNat
    unless C.toSystem.check (Check.publicInput C publics) W do
      IO.eprintln "the witness does not satisfy the system"; return 1
    progress s!"the system accepts the witness ({← since start} ms)"
  return 0

end Check.StepWitness

def main (args : List String) : IO UInt32 :=
  match args with
  | [dir, steps] => Check.StepWitness.run dir steps.toNat! false
  | [dir, steps, "check"] => Check.StepWitness.run dir steps.toNat! true
  | _ => do IO.eprintln "usage: export-step DIR STEPS [check]"; return 2
