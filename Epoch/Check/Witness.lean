import Epoch.Arithmetization.Encoding

/-!
# A program's witness, computed in Lean

`assembledAssignment` and `assembledWords` with the costs that make them unusable on a circuit of
hundreds of calls removed: what the export programs use as the reference witness.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization R1CS

namespace Check.Witness

/-! ## The witness, computed faster

`assembledAssignment` finds the term of a call's input by a search of the call's inputs at every
bit it reads, and `Chip.computeTable` reads 64 bits of every committed vector through it; for
the table step chip that is quadratic in its inputs, and a hash of 50 steps takes over half an
hour. These are the same computation with each call's inputs in a map, built once. -/

/-- `inputBits`, with the inputs in a map: the first term of each input vector. -/
def inputBitsMap (env : Env) (segments : List Segment) (inputs : Values segments) :
    Nat → Bits :=
  let terms : Std.HashMap Nat Term := ((Segment.flatten segments).zip inputs.terms).foldl
    (fun m (p, t) => if m.contains p.1 then m else m.insert p.1 t) {}
  fun id => match terms[id]? with
    | some t => t.eval env
    | none => fun _ => false

/-- The computed vectors of each call so far, by chip name and input words. -/
abbrev CallCache := Std.HashMap (String × List Nat) (Array Memo × (Nat → Bits))

/-- The key of a call of `T` with inputs `bits`: its name and the low 64 bits of each input. -/
def callKey (T : TypedChip) (bits : Nat → Bits) : String × List Nat :=
  (T.name, (Segment.flatten T.interface.inputs).map fun p => (toWord 64 (bits p.1)).toNat)

mutual
/-- `Entry.computeCalls`, with `inputBitsMap`, and a call with the inputs of an earlier call of
the same chip taking that call's vectors. -/
partial def computeCalls (privates publicValues : Nat → Bits)
    (acc : Array (Array Memo × (Nat → Bits)) × CallCache) :
    Entry → Array (Array Memo × (Nat → Bits)) × CallCache
  | .call T _ inputs =>
    let given := inputBitsMap (callsEnv privates publicValues acc.1) T.interface.inputs inputs
    let key := callKey T given
    match acc.2[key]? with
    | some vectors => (acc.1.push vectors, acc.2)
    | none =>
      let vectors := (T.chip.computeTable given, T.chip.compute given)
      (acc.1.push vectors, acc.2.insert key vectors)
  | .composite _ entries => computeCallsAll privates publicValues acc entries
  | _ => acc

/-- `Entry.computeCallsAll`, with `computeCalls`. -/
partial def computeCallsAll (privates publicValues : Nat → Bits)
    (acc : Array (Array Memo × (Nat → Bits)) × CallCache) : List Entry →
    Array (Array Memo × (Nat → Bits)) × CallCache
  | [] => acc
  | e :: es => computeCallsAll privates publicValues (computeCalls privates publicValues acc e) es
end

/-- `assembledAssignment`, with `computeCallsAll`. -/
def assignment {α : Type} (program : CircuitM α) (publics : α → List Term)
    (privates publicValues : Nat → Bits) : Assignment :=
  let calls := (computeCallsAll privates publicValues (#[], {}) (program {}).2.2).1
  assignmentOfMaps (assembled program publics).1 (assembled program publics).2
    (callsEnv privates publicValues calls) (publics (program {}).1)

/-- The words of the witness of `C`, lowered from `S`, holding assignment `a`: each invocation
vector's bits at its columns, vector by vector. -/
def witnessWords (S : Circuit) (C : ChipSystem) (a : Assignment) : Array UInt64 := Id.run do
  let mut words : Array UInt64 := Array.replicate (2 ^ C.wordLog) 0
  for (reg, r) in C.regions.zipIdx do
    let chip := (S.regions[r]!).chip
    let columns := chip.columns.toArray
    let widths := chip.committedWidths.toArray
    for inv in [:reg.invocations] do
      let base := reg.wordBase + inv * reg.chip.numWords
      for id in [:widths.size] do
        let bits := a.vec ⟨r, inv, id⟩
        for i in [:widths[id]!] do
          if bits i then
            let q := columns[id]! + i
            let u := base + q / 64
            words := words.set! u (words[u]! ||| ((1 : UInt64) <<< (q % 64).toUInt64))
  return words


end Check.Witness
