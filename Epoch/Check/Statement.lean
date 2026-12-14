import Lean.Data.Json
import Epoch.Arithmetization.Lowering
import Epoch.Proofs.R1CS

/-!
# Check a chip system against Rust

The parts of a check that tie a Lean-built chip system to the one Rust exports, for any
statement: `checkSystem` compares the two field by field, and `checkWitness` decides, with
`System.check`, that a witness Rust generated satisfies it.

Every JSON object must have exactly the expected fields, so a field Rust adds cannot pass
unchecked. This program, Lean's compiler and its JSON parser are trusted: they run outside the
kernel.
-/

open Lean Arithmetization R1CS

namespace Check

abbrev Out := ExceptT String (StateM (Array String))

def fail (msg : String) : Out Unit := modify (·.push msg)

def field (j : Json) (k : String) : Out Json := liftExcept (j.getObjVal? k)
def arr (j : Json) (k : String) : Out (Array Json) := do liftExcept ((← field j k).getArr?)
def nat (j : Json) (k : String) : Out Nat := do liftExcept ((← field j k).getNat?)
where liftExcept {α} (e : Except String α) : Out α := match e with
  | .ok a => pure a | .error m => throw m

/-- `j` is an object with exactly the fields `keys`. -/
def object (what : String) (j : Json) (keys : List String) : Out Unit := do
  let obj ← nat.liftExcept j.getObj?
  let present := obj.foldl (fun acc k _ => k :: acc) []
  for k in present do
    unless keys.contains k do throw s!"{what}: unexpected field {k}"
  for k in keys do
    unless present.contains k do throw s!"{what}: missing field {k}"

/-- An operand as its lanes' (word, bit) lists and its constant. -/
def parseOperand (j : Json) : Out (List (List (Nat × Nat)) × Nat) := do
  object "operand" j ["lanes", "const"]
  let lanes ← arr j "lanes"
  let ls ← lanes.toList.mapM fun l => do
    let refs ← nat.liftExcept l.getArr?
    refs.toList.mapM fun r => do
      object "bit reference" r ["word", "bit"]
      pure (← nat r "word", ← nat r "bit")
  pure (ls, ← nat j "const")

def leanOperand {n : Nat} (op : LocalOperand n) : List (List (Nat × Nat)) × Nat :=
  ((List.finRange 64).map fun k => (op.lanes k).toList.map fun r => (r.word.val, r.bit.val),
   op.const.toNat)

/-- Compare `n` JSON operands with `get`, lengths first. -/
def compareOperands (what : String) (js : Array Json) (n : Nat)
    (get : Fin n → List (List (Nat × Nat)) × Nat) : Out Unit := do
  if js.size != n then fail s!"{what}: {js.size} operands, expected {n}"; return
  for i in List.finRange n do
    if (← parseOperand js[i.val]!) != get i then fail s!"{what} {i.val}"

/-- `json`, as `ChipSystem::to_json` writes it, is `C`: the shape, every region and its chip
(every gate operand and port), and every I/O check, with every array's length checked before
its elements. -/
def checkSystem (C : ChipSystem) (json : Json) : Out Unit := do
  object "system" json ["publicWords", "wordLog", "gateLog", "copyLog", "regions", "ioChecks"]
  for (k, v) in [("publicWords", C.publicWords), ("wordLog", C.wordLog), ("gateLog", C.gateLog),
      ("copyLog", C.copyLog)] do
    if (← nat json k) != v then fail k
  let regions ← arr json "regions"
  if regions.size != C.regions.size then fail "number of regions"; return
  for (reg, rj) in C.regions.toList.zip regions.toList do
    object "region" rj ["chip", "invocations", "wordBase", "gateBase"]
    for (k, v) in [("invocations", reg.invocations), ("wordBase", reg.wordBase),
        ("gateBase", reg.gateBase)] do
      if (← nat rj k) != v then fail s!"region {k}"
    let cj ← field rj "chip"
    object "chip" cj ["name", "wordLog", "gateLog", "numIO", "a", "b", "c", "io"]
    if (← nat.liftExcept (← field cj "name").getStr?) != reg.chip.name then fail "chip name"
    for (k, v) in [("wordLog", reg.chip.wordLog), ("gateLog", reg.chip.gateLog),
        ("numIO", reg.chip.numIO)] do
      if (← nat cj k) != v then fail s!"chip {k}"
    compareOperands "port" (← arr cj "io") reg.chip.numIO fun p => leanOperand (reg.chip.io p)
    compareOperands "a" (← arr cj "a") (2 ^ reg.chip.gateLog) fun g => leanOperand (reg.chip.a g)
    compareOperands "b" (← arr cj "b") (2 ^ reg.chip.gateLog) fun g => leanOperand (reg.chip.b g)
    compareOperands "c" (← arr cj "c") (2 ^ reg.chip.gateLog) fun g => leanOperand (reg.chip.c g)
  let checks ← arr json "ioChecks"
  if checks.size != C.ioChecks.size then fail "number of I/O checks"; return
  for (ch, cj, i) in
      (C.ioChecks.toList.zip checks.toList).zipIdx.map (fun ((a, b), i) => (a, b, i)) do
    object "I/O check" cj ["chipPorts", "pub"]
    let ports ← arr cj "chipPorts"
    let rp ← ports.toList.mapM fun p => do
      object "port reference" p ["region", "inv", "port"]
      pure (← nat p "region", ← nat p "inv", ← nat p "port")
    if rp != ch.chipPorts.toList.map (fun p => (p.region.val, p.inv.val, p.port.val)) then
      fail s!"check {i} ports"
    if (← parseOperand (← field cj "pub")) != leanOperand ch.pub then fail s!"check {i} public"

/-- The witness `witness` satisfies `C` on public words `words`, as `System.check` decides. -/
def checkWitness (C : ChipSystem) (words : List Nat) (witness : Array Nat) : Out Unit := do
  if witness.size != 2 ^ C.wordLog then throw s!"the witness has 2 ^ {C.wordLog} words"
  let pub : PublicInput C.publicWords := fun j => BitVec.ofNat 64 (words.getD j.val 0)
  let W : R1CS.Witness C.wordLog := fun i => BitVec.ofNat 64 witness[i.val]!
  unless C.toSystem.check pub W do fail "Rust's witness does not satisfy the system"

/-- Run `checks`, print the mismatches, and return the exit code. -/
def report (checks : Out Unit) : IO UInt32 := do
  let (result, errs) := checks.run.run #[]
  if let .error e := result then IO.eprintln s!"error: {e}"; return 1
  IO.println s!"mismatches: {errs.size} {errs.toList.take 10}"
  return (if errs.isEmpty then 0 else 1)

end Check
