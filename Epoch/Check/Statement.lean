import Epoch.Arithmetization.Witness
import Epoch.Proofs.R1CS

/-!
# Checks of a lowered statement

What a check of any statement needs: a monad that collects failures, and `checkWitness`, which
decides with `System.check` that a generated witness satisfies a chip system on a public input.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization R1CS

namespace Check

abbrev Out := ExceptT String (StateM (Array String))

def fail (msg : String) : Out Unit := modify (·.push msg)

/-- The public input of `C` holding the words `words`, zero-extended; any later words are
zero. -/
def publicInput (C : ChipSystem) (words : Array UInt64) : PublicInput C.publicWords :=
  fun j => BitVec.ofNat 64 (words[j.val]?.getD 0).toNat

/-- The witness `words` satisfies `C` on the public input `pub`, as `System.check` decides. -/
def checkWitness (C : ChipSystem) (pub : PublicInput C.publicWords) (words : Array UInt64) :
    Out Unit := do
  if words.size != 2 ^ C.wordLog then throw s!"the witness has {words.size} words"
  let W : Witness C.wordLog := fun i => BitVec.ofNat 64 (words[i.val]!).toNat
  unless C.toSystem.check pub W do fail "the generated witness does not satisfy the system"

/-- Run `checks`, print the failures, and return the exit code. -/
def report (checks : Out Unit) : IO UInt32 := do
  let (result, errs) := checks.run.run #[]
  if let .error e := result then IO.eprintln s!"error: {e}"; return 1
  IO.println s!"failures: {errs.size} {errs.toList.take 10}"
  return (if errs.isEmpty then 0 else 1)

end Check
