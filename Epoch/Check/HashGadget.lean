import Epoch.Gadgets.Blake3
import Epoch.Check.Circuit
import Epoch.Arithmetization.Encoding
import Epoch.Tests.Blake3Vectors

/-!
# Check the hash gadget against BLAKE3

`lake exe check-hash-gadget` checks the keyed hash gadget, run as a circuit, against the
specification's `keyedHash` on BLAKE3's test inputs and key (`Epoch/Tests/Blake3Vectors.lean`, which
checks the specification against the published digests), at the lengths around a block's end: 0, 1,
63, 64 and 65 bytes. One circuit hashes each, as constants, and makes the digests public; its
witness (`assembledWords`) is checked to satisfy the lowered system, and no public input with one
word changed (`checkRejectsChangedPublic`), and the digests are read from its public values. `hash_spec` proves the same for every message; this checks the gadget's code as
it runs, including the empty message. It exits non-zero on any failure. It is a compiled program,
run in CI, rather than a test the build evaluates, so that a change to the circuit builder does not
evaluate it again.

This program and Lean's compiler are trusted: they run outside the kernel.
-/

open Arithmetization

namespace Check.HashGadget

open Blake3 Blake3.Vectors

/-- The message lengths checked, in bytes: those around a block's end. -/
def lengths : List Nat := [0, 1, 63, 64, 65]

/-- Words as constants. -/
def constants (words : List Word) : List (Value 32) :=
  words.map fun w => Value.constant 32 w.toNat

/-- The circuit: each length's hash, under the test key. -/
def hashes : CircuitM (List (Vector (Value 32) 8)) :=
  let key := (keyWords Vectors.key).map fun w => Value.constant 32 w.toNat
  lengths.attach.mapM fun ⟨len, h⟩ =>
    Gadgets.Blake3.hash key (constants (wordsOfBytes (input len))) len .none
      (by simp [lengths] at h; omega)

/-- The digests' words, made public in order. -/
def digestWords (digests : List (Vector (Value 32) 8)) : List Term :=
  digests.flatMap fun d => d.toList.map (·.term)

/-- Check that the circuit's witness satisfies the lowered system, and that the digests it makes
public are the specification's. -/
def check : Out Unit := do
  let some C := (assemble hashes digestWords).lower | throw "the circuit does not lower"
  let a := assembledAssignment hashes digestWords (fun _ _ => false) fun _ _ => false
  let publics := assembledPublicWords C a
  let words := assembledWords hashes digestWords C a
  checkWitness C (publicInput C publics) words
  checkRejectsChangedPublic C (publicInput C publics) words
  let digests := (List.range lengths.length).map fun i =>
    digest (Vector.ofFn fun k : Fin 8 => (publics[8 * i + k.val]!).setWidth 32)
  unless digests == lengths.map fun len => keyedHash Vectors.key (input len) do
    fail "the public digests are not the specification's"

end Check.HashGadget

/-- Checks the hash gadget; exits non-zero on any failure. -/
def main : IO UInt32 := Check.report Check.HashGadget.check
