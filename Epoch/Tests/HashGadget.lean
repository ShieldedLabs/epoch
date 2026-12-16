import Epoch.Gadgets.Blake3
import Epoch.Check.Circuit
import Epoch.Tests.Blake3Vectors

/-!
# The hash gadget against BLAKE3

The keyed hash gadget, run as a circuit, against the specification's `keyedHash` on BLAKE3's
test inputs and key (`Epoch/Tests/Blake3Vectors.lean`, which checks the specification against the
published digests), at the lengths around a block's end: 0, 1, 63, 64 and 65 bytes. One circuit
hashes each, as constants, and makes the digests public; Lean generates its witness, checks that
it satisfies the lowered system, and reads the digests from the public values. `hash_spec` proves
the same for every message; this checks the gadget's code as it runs, including the empty
message. Tests run by compiled evaluation.
-/

namespace Arithmetization.Tests

open Blake3 Blake3.Vectors

def lengths : List Nat := [0, 1, 63, 64, 65]

/-- Words as constants. -/
def constants (words : List Word) : List (Value 32) :=
  words.map fun w => Value.constant 32 w.toNat

/-- The circuit: each length's hash, under the test key, made public. -/
def hashes : CircuitM Unit := do
  let key := (keyWords Vectors.key).map fun w => Value.constant 32 w.toNat
  for h : len in lengths do
    let digest ← Gadgets.Blake3.hash key (constants (wordsOfBytes (input len))) len .none
      (by simp [lengths] at h; omega)
    let _ ← publicOutput digest

/-- The digests the circuit's generated witness makes public, if it satisfies the lowered
system. -/
def gadgetDigests : Except String (List (Vector Byte 32)) := do
  let built := (hashes.run {}).2
  let some C := built.finish.lower | throw "the circuit does not lower"
  let (words, publics) ← Witness.generate built C fun _ => none
  let W : R1CS.Witness C.wordLog := fun i => BitVec.ofNat 64 (words[i.val]!).toNat
  unless C.toSystem.check (Check.publicInput C publics) W do
    throw "the witness does not satisfy the system"
  return (List.range lengths.length).map fun i =>
    digest (Vector.ofFn fun k : Fin 8 => BitVec.ofNat 32 (publics[8 * i + k.val]!).toNat)

#guard match gadgetDigests with
  | .ok digests => digests == lengths.map fun len => keyedHash Vectors.key (input len)
  | .error _ => false

end Arithmetization.Tests
