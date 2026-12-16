import Epoch.Gadgets.Blake3
import Epoch.Check.Circuit
import Epoch.Arithmetization.Encoding
import Epoch.Tests.Blake3Vectors

/-!
# The hash gadget against BLAKE3

The keyed hash gadget, run as a circuit, against the specification's `keyedHash` on BLAKE3's
test inputs and key (`Epoch/Tests/Blake3Vectors.lean`, which checks the specification against the
published digests), at the lengths around a block's end: 0, 1, 63, 64 and 65 bytes. One circuit
hashes each, as constants, and makes the digests public; its witness (`assembledWords`) is checked
to satisfy the lowered system, and the digests are read from its public values. `hash_spec`
proves the same for every message; this checks the gadget's code as it runs, including the empty
message. Tests run by compiled evaluation.
-/

namespace Arithmetization.Tests

open Blake3 Blake3.Vectors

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

/-- The digests the circuit's witness makes public, if it satisfies the lowered system. -/
def gadgetDigests : Except String (List (Vector Byte 32)) := do
  let some C := (assemble hashes digestWords).lower | throw "the circuit does not lower"
  let a := assembledAssignment hashes digestWords fun _ _ => false
  let words := assembledWords hashes digestWords C a
  let publics := assembledPublicWords C a
  let W : R1CS.Witness C.wordLog := fun i => words[i.val]!
  unless C.toSystem.check (Check.publicInput C publics) W do
    throw "the witness does not satisfy the system"
  return (List.range lengths.length).map fun i =>
    digest (Vector.ofFn fun k : Fin 8 => (publics[8 * i + k.val]!).setWidth 32)

#guard match gadgetDigests with
  | .ok digests => digests == lengths.map fun len => keyedHash Vectors.key (input len)
  | .error _ => false

end Arithmetization.Tests
