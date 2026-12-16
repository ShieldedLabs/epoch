import Std.Data.HashMap
import Epoch.Arithmetization.Encoding
import Epoch.Check.Circuit
import Epoch.Circuits.Transaction
import Epoch.Tests.TransactionVectors
import Epoch.Arithmetization.Description

/-!
# A check of the transaction circuit

For 2, 4, 8 and 16 Actions: lower the circuit, check that it has a nested description
(`Arithmetization.describe`), compute the witness the reduction's witness generation gives for a
test vector (`assembledWitness`, computed as `assembledWords`, which `assembledWords_eq` proves
equal), from the private inputs its witness gives and with its public inputs as the public values
calls read, check that the public input it computes (`assembledPublicWords`) is the encoding of the
vector's public input, and check with `System.check` that the witness satisfies the system on
that public input, and on no public input with one word changed (`checkRejectsChangedPublic`).
The vectors of 2 and 4
Actions are the specification's test vectors (`Epoch/Tests/TransactionVectors.lean`); those of 8
and 16 repeat the Actions of the vector of 2, with the value balance multiplied to match, and
the check first decides that they satisfy the specification's relation.

This program and Lean's compiler are trusted: they run outside the kernel. Soundness holds for
every witness.
-/

open Arithmetization Transaction Transaction.TransactionVectors
open R1CS (ChipSystem System)
open Circuits.Transaction (digestWords)

namespace Check

/-- The private input `v` is, if it is one, whole. -/
def privateIdOf {w : Nat} (v : Value w) : Out Nat :=
  match v.term.terms with
  | [⟨.privateInput id, 0, 0, _⟩] => pure id
  | _ => throw "a handle is not a private input"

/-- The public value `v` is, if it is one, whole. -/
def publicIdOf {w : Nat} (v : Value w) : Out Nat :=
  match v.term.terms with
  | [⟨.publicValue id, 0, 0, _⟩] => pure id
  | _ => throw "a handle is not a public input"

/-- The vector of 2 Actions, its Actions repeated `k` times. -/
def repeated (k : Nat) : PublicInput (2 * k) × Witness (2 * k) :=
  let x := twoActionsPublic
  let w := twoActionsWitness
  ({ x with
      valueBalance := BitVec.ofInt 64 (k * x.valueBalance.toInt)
      nullifiers := Vector.ofFn fun i => x.nullifiers[i.val % 2]'(Nat.mod_lt _ (by decide))
      newCommitments :=
        Vector.ofFn fun i => x.newCommitments[i.val % 2]'(Nat.mod_lt _ (by decide)) },
   { w with actions := Vector.ofFn fun i => w.actions[i.val % 2]'(Nat.mod_lt _ (by decide)) })

/-- Check the circuit with `N` Actions on public input `x` and witness `w`. -/
def transaction (N : Nat) (x : PublicInput N) (w : Witness N) : Out Unit := do
  unless decide (RelationWithoutSpendAuthority N x w) do
    fail "the vector does not satisfy the specification's relation"
  let some C := (Circuits.Transaction.circuit N).lower
    | let c := Circuits.Transaction.circuit N
      throw s!"the circuit does not lower to a chip system: {c.errors}"
  if let .error e := describe (Circuits.Transaction.program N) Circuits.Transaction.publics then
    fail s!"the circuit has no nested description: {e}"
  let h := Circuits.Transaction.handles N
  let p := Circuits.Transaction.publicInputs
  let mut privates : Array (Nat × Nat) := #[]
  let mut publics : Array (Nat × Nat) := #[]
  let word {w' : Nat} (x : BitVec w') : Nat := x.toNat
  for k in List.finRange 8 do
    publics := publics.push (← publicIdOf p.sighash[k], word (digestWords x.sighash)[k])
    publics := publics.push (← publicIdOf p.anchor[k], word (digestWords x.anchor)[k])
    privates := privates.push (← privateIdOf h.ak[k], word (digestWords w.ak)[k])
    privates := privates.push (← privateIdOf h.nk[k], word (digestWords w.nk)[k])
  publics := publics.push (← publicIdOf p.valueBalance, word x.valueBalance)
  publics := publics.push (← publicIdOf p.enableSpends, if x.enableSpends then 1 else 0)
  publics := publics.push (← publicIdOf p.enableOutputs, if x.enableOutputs then 1 else 0)
  for i in List.finRange N do
    let a := h.actions[i].inputs
    let aw := w.actions[i]
    let d := Blake3.wordsOfBytes aw.diversifier.toList
    for k in List.finRange 3 do
      privates := privates.push (← privateIdOf a.diversifier[k], word (d.getD k.val 0))
    privates := privates.push (← privateIdOf a.valueOld, word aw.valueOld)
    privates := privates.push (← privateIdOf a.valueNew, word aw.valueNew)
    for k in List.finRange 8 do
      privates := privates.push (← privateIdOf a.rhoOld[k], word (digestWords aw.rhoOld)[k])
      privates := privates.push (← privateIdOf a.rcmOld[k], word (digestWords aw.rcmOld)[k])
      privates := privates.push (← privateIdOf a.apkNew[k], word (digestWords aw.apkNew)[k])
      privates := privates.push (← privateIdOf a.rcmNew[k], word (digestWords aw.rcmNew)[k])
    for l in List.finRange 32 do
      for k in List.finRange 8 do
        privates := privates.push
          (← privateIdOf a.path[l].1[k], word (digestWords aw.siblings[l])[k])
      privates := privates.push
        (← privateIdOf a.path[l].2, if aw.position.getLsbD l.val then 1 else 0)
  let privateMap : Std.HashMap Nat Nat := .ofList privates.toList
  let publicMap : Std.HashMap Nat Nat := .ofList publics.toList
  let privateInputBits : Nat → Bits := fun id => (privateMap.getD id 0).testBit
  let publicValueBits : Nat → Bits := fun id => (publicMap.getD id 0).testBit
  let program := Circuits.Transaction.program N
  let terms := Circuits.Transaction.publics
  let a := assembledAssignment program terms privateInputBits publicValueBits
  let words := assembledWords program terms C a
  let values := assembledPublicWords C a
  let pub : R1CS.PublicInput C.publicWords := Circuits.Transaction.encodePublic C x
  if (List.finRange C.publicWords).any fun j => publicInput C values j != pub j then
    fail "the computed public input is not the encoding of the vector's public input"
  checkWitness C pub words
  checkRejectsChangedPublic C pub words

end Check

/-- Checks the transaction circuit for the number of Actions its one argument gives, 2, 4, 8 or 16;
exits non-zero on any failure, and with 2 on bad usage. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: check-transaction <2 | 4 | 8 | 16>"
  let [arg] := args | do IO.eprintln usage; return 2
  match arg with
  | "2" => Check.report (Check.transaction 2 twoActionsPublic twoActionsWitness)
  | "4" => Check.report (Check.transaction 4 fourActionsPublic fourActionsWitness)
  | "8" => let (x, w) := Check.repeated 4; Check.report (Check.transaction 8 x w)
  | "16" => let (x, w) := Check.repeated 8; Check.report (Check.transaction 16 x w)
  | _ => do IO.eprintln usage; return 2
