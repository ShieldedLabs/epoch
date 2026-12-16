import Epoch.Arithmetization.Lowering
import Epoch.Proofs.R1CS

/-!
# Checks of a lowered circuit

What a check of any circuit needs: a monad that collects failures; `checkWitness`, which
decides with `System.check` that a generated witness satisfies a chip system on a public input;
and `checkRejectsChangedPublic`, which decides that the same witness does not satisfy it on any
public input with one word changed.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization R1CS

namespace Check

/-- A check: it stops with an error, or collects failures and goes on. -/
abbrev Out := ExceptT String (StateM (Array String))

/-- Records the failure `msg` and goes on checking. -/
def fail (msg : String) : Out Unit := modify (·.push msg)

/-- The public input of `C` holding the words `words`; any later words are zero. -/
def publicInput (C : ChipSystem) (words : Array Word) : PublicInput C.publicWords :=
  fun j => words[j.val]?.getD 0

/-- The witness `words` satisfies `C` on the public input `pub`, as `System.check` decides. -/
def checkWitness (C : ChipSystem) (pub : PublicInput C.publicWords) (words : Array Word) :
    Out Unit := do
  if words.size != 2 ^ C.wordLog then throw s!"the witness has {words.size} words"
  let W : Witness C.wordLog := fun i => words[i.val]!
  unless C.toSystem.check pub W do fail "the witness does not satisfy the system"

/-- With the satisfying witness `words`, changing any one public word of `pub`, in its lowest or
its highest bit, makes `C` reject it, as `System.check` decides. So every public word is bound to
the witness, and its high bits are pinned: the soundness theorem's public input is not one the
system would accept with other values. -/
def checkRejectsChangedPublic (C : ChipSystem) (pub : PublicInput C.publicWords)
    (words : Array Word) : Out Unit := do
  let W : Witness C.wordLog := fun i => words[i.val]!
  for j in List.finRange C.publicWords do
    for bit in [0, 63] do
      let changed : PublicInput C.publicWords :=
        fun k => if k = j then pub k ^^^ BitVec.ofNat 64 (2 ^ bit) else pub k
      if C.toSystem.check changed W then
        fail s!"the system accepts public word {j.val} with bit {bit} changed"

/-- Run `checks`, print the failures, and return the exit code. -/
def report (checks : Out Unit) : IO UInt32 := do
  let (result, errs) := checks.run.run #[]
  if let .error e := result then IO.eprintln s!"error: {e}"; return 1
  IO.println s!"failures: {errs.size} {errs.toList.take 10}"
  return (if errs.isEmpty then 0 else 1)

end Check
