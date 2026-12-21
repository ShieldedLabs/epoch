import Epoch.Arithmetization.Lowering
import Epoch.Proofs.R1CS

/-!
# Checks of a lowered circuit

What a check of any circuit needs: a monad that collects failures, `lowered`, which lowers a
circuit or says why it does not lower, and `checkWitness`, which decides with `System.check` that a
generated witness satisfies a chip system on a public input.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization R1CS

namespace Check

abbrev Out := ExceptT String (StateM (Array String))

def fail (msg : String) : Out Unit := modify (·.push msg)

/-- The chip system `S` lowers to, or an error with the reasons it does not lower. -/
def lowered (S : Circuit) : Out ChipSystem := do
  let some C := S.lower
    | let reasons := S.errors ++
        (if S.privatesHomed then [] else ["a private input lives in no call input"])
      throw s!"the circuit does not lower to a chip system: {reasons}"
  return C

/-- The public input of `C` holding the words `words`; any later words are zero. -/
def publicInput (C : ChipSystem) (words : Array Word) : PublicInput C.publicWords :=
  fun j => words[j.val]?.getD 0

/-- The witness `words` satisfies `C` on the public input `pub`, as `System.check` decides. -/
def checkWitness (C : ChipSystem) (pub : PublicInput C.publicWords) (words : Array Word) :
    Out Unit := do
  if words.size != 2 ^ C.wordLog then throw s!"the witness has {words.size} words"
  let W : Witness C.wordLog := fun i => words[i.val]!
  unless C.toSystem.check pub W do fail "the witness does not satisfy the system"

/-- Run `checks`, print the failures, and return the exit code. -/
def report (checks : Out Unit) : IO UInt32 := do
  let (result, errs) := checks.run.run #[]
  if let .error e := result then IO.eprintln s!"error: {e}"; return 1
  IO.println s!"failures: {errs.size} {errs.toList.take 10}"
  return (if errs.isEmpty then 0 else 1)

end Check
