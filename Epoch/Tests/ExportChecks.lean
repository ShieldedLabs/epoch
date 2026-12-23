import Epoch.Check.Export

/-!
# The exporter's refusals

The reference's witness steps cannot say everything a log can, and the exporter refuses what
they cannot (`Check.Export.proverFile`, `Check.Export.packetErrors`). Each refusal is provoked
here by a tiny circuit, and a circuit next to it, written as the builder's own gadgets write it,
is taken. A refusal of one bit of an argument is reported once for each of its 32 bits.

It is a test of the exporter, run by compiled evaluation, not a proof.
-/

namespace Check.Export.Tests

open Arithmetization R1CS

/-- What the exporter's prover file cannot say of `circuit`, or that it does not compile. -/
def errorsOf (circuit : Circuit) : Array String :=
  match circuit.compile with
  | some C => (proverFile circuit C C.publicWords).2
  | none => #["the circuit does not compile"]

/-- A chip that returns the AND of its input with itself. -/
def andSelf : Template (Value 32) (Value 32) := Template.of "andSelf" fun x => and x x

/-- A chip that returns two values. -/
def pair : Template (Value 32) (Value 32 × Value 32) := Template.of "pair" fun x => do
  let y ← and x x
  let z ← and y x
  return (y, z)

/-- A chip that returns what the chip it calls returns, read in that chip's frame. -/
def passOn : Template (Value 32) (Value 32) := Template.of "passOn" fun x => call andSelf x

/-- `passOn`, with the value stored in its own frame. -/
def passOwn : Template (Value 32) (Value 32) := Template.of "passOwn" fun x => do
  let y ← call andSelf x
  own y

/-- The circuit of `body` on a private input, with one public word. -/
def tiny (body : Value 32 → CircuitM Unit) : Circuit := Circuit.of 1 fun _ => do
  let x ← privateInput 32
  body x

/-- Each of the 32 bits of input 0 of a call of `andSelf` from the circuit refused with
`what`. -/
def eachBit (what : String) : Array String :=
  Array.replicate 32 s!"circuit: call of andSelf, input 0: {what}"

-- A call's argument reads an earlier call's value.
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← call andSelf y) == #[]

-- An earlier call's bit with a constant: bit 0 of the argument alone has one.
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← call andSelf (y.xor (Value.constant 32 1))) ==
  #["circuit: call of andSelf, input 0: an earlier call's bit with a constant: store the call's \
    value (`own`) first"]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let y ← own (y.xor (Value.constant 32 1))
  let _ ← call andSelf y) == #[]

-- A frame that is not an earlier call: the frame of the call `passOn` makes.
#guard errorsOf (tiny fun x => do
  let y ← call passOn x
  let _ ← call andSelf y) ==
  eachBit "it reads frame 2, which is not an earlier call of this chip: the chip called must \
    return the value from its own frame (`own`)"
#guard errorsOf (tiny fun x => do
  let y ← call passOwn x
  let _ ← call andSelf y) == #[]

-- An argument that mixes the frames of two calls.
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let z ← call andSelf x
  let _ ← call andSelf (y.xor z)) ==
  eachBit "it mixes frames: store each call's value (`own`) first"
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let z ← call andSelf x
  let y ← own y
  let z ← own z
  let _ ← call andSelf (y.xor z)) == #[]

-- A committed vector whose source reads a call's frame; the builder's gadgets store it first.
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← commit 32 (.and y.term x.term)) == #["circuit: an AND reads another frame"]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← and y x) == #[]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← commit 32 (.sum y.term x.term none)) == #["circuit: a sum reads another frame"]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← wrappingAdd y x) == #[]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← commit 32 (.value y.term)) == #["circuit: a value reads another frame"]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← materialize y) == #[]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let _ ← commit 32 (.mux (y.slice 0 1).term x.term x.term)) ==
  #["circuit: a choice reads another frame"]
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  let y ← own y
  let _ ← commit 32 (.mux (y.slice 0 1).term x.term x.term)) == #[]

-- A row that reads a call's frame, where it would read zero and constrain nothing.
#guard errorsOf (tiny fun x => do
  let y ← call andSelf x
  pushRow y y y) == #["circuit: a row reads another frame"]

-- A call's private input, in the called chip's columns (`callWhere`).
#guard errorsOf (tiny fun _ => do
  let _ ← callWhere andSelf id) == #[]

-- Two calls of one chip that return different values, and two that return the same.
#guard errorsOf (tiny fun x => do
  let y ← call pair x
  let z ← call pair x
  let _ ← own y.1
  let _ ← own z.2) ==
  #["calls of pair return different values to their callers: their generator returns one, \
    from the first bit"]
#guard errorsOf (tiny fun x => do
  let y ← call pair x
  let z ← call pair x
  let _ ← own y.1
  let _ ← own z.1) == #[]

/-- A chip that takes 200 words and has no rows. -/
def sink : Template (Vector (Value 64) 200) Unit := Template.of "sink" fun _ => pure ()

/-- A circuit with 400 copy checks and two packets: its public words, passed to `sink`. -/
def wide : Circuit := Circuit.of 200 fun pub => call sink pub

-- Too few packets for their prover, which their witness generator and kernels take.
#guard (wide.compile.map fun C => packetErrors C true) ==
  some #["2^9 copy checks and 2^1 packets: their prover takes no more checks than packets"]
#guard (wide.compile.map fun C => packetErrors C false) == some #[]
#guard errorsOf wide == #[]

/-- A circuit of `n` public words and nothing else of its own, passed to a chip of the same size. -/
def bare (n : Nat) : Circuit := Circuit.of n fun pub =>
  call (Template.of "drain" fun _ => pure () : Template (Vector (Value 64) n) Unit) pub

/-- Whether the exporter refuses `circuit` for its key, written for the prover or its kernels. -/
def keyRefused (circuit : Circuit) (forProver : Bool) : Option Bool :=
  circuit.compile.map fun C =>
    (filesOf circuit C forProver).errors.any (·.startsWith "the key is not one")

-- The root's frame is full, so that a word of padding takes it over the next region.
#guard keyRefused (bare 4) true == some true
#guard keyRefused (bare 4) false == some false
#guard keyRefused (bare 3) true == some false
-- What a file is refused for is every kind of error, that of a chip's log and of the packets.
#guard (wide.compile.map fun C => (filesOf wide C true).errors.size) == some 1

end Check.Export.Tests
