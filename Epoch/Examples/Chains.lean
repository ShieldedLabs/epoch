import Epoch.Gadgets.Tweak
import Epoch.Gadgets.Route
import Epoch.Gadgets.Public
import Epoch.Arithmetization.Exported
import Epoch.Spec.Chains

/-!
# A one-time signature's chains as a circuit

The verification of one one-time signature of the signature scheme (`specs/signature`,
section 7, step 3), with 4 chains in place of 64 and a key of 32 bytes: the digest of a public
message and a private counter gives four digits of two bits, which must sum to 6; chain `i` is
walked from the signature's value, at the position its digit gives, to position 3; and the
hash of the four chain ends is the public key. The leaf the signature is under is private, and
is part of the key of every hash.

The digits are secret, so which steps are walked is not known when the circuit is built, but
their number is: 12 less the digits' sum. The circuit has that many steps, each of a chain and
a position that are private inputs, and a switching network to say which value each step is
of. Every value has a tag, its chain and its position. The signature's values and the steps'
results, in the circuit's order, are routed; what comes out must be, tag and value, the steps'
inputs and then each chain's end at position 3. A chain's end is then the result of a step at
position 2 of that chain, or the signature's value if its digit is 3; that step's input is
the result of a step at position 1, or the signature's value if its digit is 2; and so on. A
step's position is at most 2, by a row, so its result's position is one more and no walk comes
back to where it was.

What the example adds to the others: hash keys that depend on secrets, digits read out of a
digest, a sum of narrow values, and routing by private inputs.
-/

namespace Examples.Chains

open Arithmetization Gadgets Gadgets.Blake3

/-- The number of steps walked: each chain has 3, less its digit. -/
abbrev steps : Nat := 3 * chains - digitSum

/-- A value of 16 bytes with its tag, as an item to route: the tag's word, then the value's. -/
abbrev Item := Vector (Value 32) 5

/-- The word of a tag: the chain in its low byte and the position in the next. -/
def tagWord (chain position : Value 2) : Value 32 :=
  (chain.place 0 2 0 32).xor (position.place 0 2 8 32)

/-- The item of `value` at tag `tag`. -/
def item (tag : Value 32) (value : Vector (Value 32) 4) : Item :=
  #v[tag, value[0], value[1], value[2], value[3]]

/-- The value of an item. -/
def Item.value (x : Item) : Vector (Value 32) 4 := #v[x[1], x[2], x[3], x[4]]

/-- The position after `position`, where that is at most 2: bit 0 flipped, and bit 1 flipped
if bit 0 was set. -/
def nextPosition (position : Value 2) : Value 2 :=
  ((position.place 0 1 0 2).xor (Value.constant 2 1)).xor
    ((position.place 0 1 1 2).xor (position.place 1 1 1 2))

/-- The four 32-bit halves of two public words. -/
def halfWords (low high : Value 64) : Vector (Value 32) 4 :=
  #v[low.slice 0 32, low.slice 32 32, high.slice 0 32, high.slice 32 32]

/-- What the program returns: the private values a signature is. -/
structure Handles where
  /-- The leaf the signature is under. -/
  leaf : Value 16
  /-- The counter hashed with the message. -/
  counter : Value 32
  /-- Each chain's value. -/
  values : Vector (Vector (Value 32) 4) chains

/-- The digit sum chip: the sum of the four digits, of two bits each, of a word's low byte. The
word is the chip's input, since a row reads only its own chip's vectors. -/
def digitSumChip : Template (Value 32) (Value 8) :=
  Template.of "digit sum" fun word => do
    let sum ← wrappingAdd (word.place 0 2 0 8) (word.place 2 2 0 8)
    let sum ← wrappingAdd sum (word.place 4 2 0 8)
    wrappingAdd sum (word.place 6 2 0 8)

/-- A step: its chain and position, private inputs with the position at most 2, the value it
is of, a private input, and the item it makes. -/
def step (seed : Vector (Value 32) 4) (leaf : Value 16) : CircuitM (Item × Item) := do
  let chain ← privateInput 2
  let position ← privateInput 2
  assertAndZero (position.slice 0 1) (position.slice 1 1)
  let (value, next) ← chainStep seed
    (Address.words ⟨4, 0, Value.constant 32 0, leaf, chain.place 0 2 0 16,
      position.place 0 2 0 32⟩)
  return (item (tagWord chain position) value, item (tagWord chain (nextPosition position)) next)

/-- The circuit program, given its eight public words: the seed in two, the message in two and
the key in four. -/
def program (publics : Vector (Value 64) 8) : CircuitM Handles := do
  let seed := halfWords publics[0] publics[1]
  let message := halfWords publics[2] publics[3]
  let leaf ← privateInput 16
  let counter ← privateInput 32
  let address (type : Nat) : Vector (Value 32) 4 :=
    Address.words ⟨type, 0, Value.constant 32 0, leaf, Value.constant 16 0, Value.constant 32 0⟩
  -- The digits, and their sum.
  let digest ← tweakHash seed (address 3) (blockOf (message.toList ++ [counter])) 20
  let digit (i : Nat) : Value 2 := digest[0].slice (2 * i) 2
  let sum ← call digitSumChip digest[0]
  assertEqual sum (Value.constant 8 digitSum)
  -- The signature's values, each at its chain and its digit, and the steps.
  let values ← Vector.ofFnM fun _ : Fin chains => privateInputs 4 32
  let given : Vector Item chains := Vector.ofFn fun i =>
    item (tagWord (Value.constant 2 i.val) (digit i.val)) values[i]
  let walked ← Vector.ofFnM fun _ : Fin steps => step seed leaf
  -- What is made, routed, is what the steps are of, then each chain's end.
  let routed ← route (Network.triangle (chains + steps)) (given ++ walked.map (·.2))
  let _ ← Vector.ofFnM fun s : Fin steps => Vector.ofFnM fun k : Fin 5 =>
    assertEqual routed[s.val][k] walked[s].1[k]
  let _ ← Vector.ofFnM fun i : Fin chains =>
    assertEqual routed[steps + i.val][0] (tagWord (Value.constant 2 i.val) (Value.constant 2 3))
  let ends : Vector (Vector (Value 32) 4) chains := Vector.ofFn fun i =>
    Item.value routed[steps + i.val]
  let key ← tweakHash seed (address 5) (blockOf (ends.toList.flatMap (·.toList))) 64
  assertPublicWords key #v[publics[4], publics[5], publics[6], publics[7]]
  return { leaf, counter, values }

/-- The circuit: 8 public words of 64 bits. -/
def circuit : Circuit := Circuit.of 8 program

/-- The program's handles. It is irreducible, so that no proof evaluates the program;
`handles_eq` unfolds it. -/
@[irreducible] def handles : Handles := ((program (publicValues 8)).run (Circuit.start 8)).1

theorem handles_eq : handles = ((program (publicValues 8)).run (Circuit.start 8)).1 := by
  unfold handles; rfl

/-- The private witness an environment holds: the values of the program's handles. -/
def extract (env : Env) : Signature :=
  { leaf := wordOf env handles.leaf
    counter := wordOf env handles.counter
    values := Vector.ofFn fun i => wordsOf env handles.values[i] }

/-! ## An honest prover's private inputs -/

/-- The steps of chain `chain` from `value` at `position`, `count` of them: each step's chain,
its position and the value it is of. -/
def chainSteps (seed : Vector Blake3.Word 4) (leaf : BitVec 16) (chain : Nat) :
    Nat → Nat → Vector Blake3.Word 4 → List (Nat × Nat × Vector Blake3.Word 4)
  | _, 0, _ => []
  | position, count + 1, value =>
    (chain, position, value) ::
      chainSteps seed leaf chain (position + 1) count (stepValue seed leaf chain position value)

/-- The steps walked, in the order an honest prover takes them: chain by chain, each from its
digit's position up. -/
def walk (x : Statement) (w : Signature) : List (Nat × Nat × Vector Blake3.Word 4) :=
  (List.finRange chains).flatMap fun i =>
    chainSteps x.seed w.leaf i.val (digits x w)[i].toNat (3 - (digits x w)[i].toNat) w.values[i]

/-- The word of the tag of chain `c` at position `p`. -/
def tagOf (c p : BitVec 2) : BitVec 32 := c.setWidth 32 ^^^ (p.setWidth 32 <<< 8)

/-- The words of the item of `value` at chain `chain` and position `position`. -/
def itemW (chain position : Nat) (value : Vector Blake3.Word 4) : Vector Blake3.Word 5 :=
  #v[tagOf (BitVec.ofNat 2 chain) (BitVec.ofNat 2 position), value[0], value[1], value[2],
    value[3]]

/-- The words of the item a step is of. -/
def stepIn (s : Nat × Nat × Vector Blake3.Word 4) : Vector Blake3.Word 5 := itemW s.1 s.2.1 s.2.2

/-- The words of the item a step makes. -/
def stepOut (seed : Vector Blake3.Word 4) (leaf : BitVec 16)
    (s : Nat × Nat × Vector Blake3.Word 4) : Vector Blake3.Word 5 :=
  itemW s.1 (s.2.1 + 1) (stepValue seed leaf s.1 s.2.1 s.2.2)

/-- What is made, as words: the signature's values, each at its chain and its digit, and then
what the steps make. -/
def made (x : Statement) (w : Signature) : List (Vector Blake3.Word 5) :=
  (List.finRange chains).map (fun i => itemW i.val (digits x w)[i].toNat w.values[i]) ++
    (walk x w).map (stepOut x.seed w.leaf)

/-- What is wanted, as words: what the steps are of, and then each chain's end. -/
def wanted (x : Statement) (w : Signature) : List (Vector Blake3.Word 5) :=
  (walk x w).map stepIn ++ (List.finRange chains).map fun i =>
    itemW i.val 3 (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i])

/-- What is made, as a vector. -/
def madeV (x : Statement) (w : Signature) (h : (walk x w).length = steps) :
    Vector (Vector Blake3.Word 5) (chains + steps) :=
  ⟨(made x w).toArray, by simp [made, h]⟩

/-- What is wanted, as a vector. -/
def wantedV (x : Statement) (w : Signature) (h : (walk x w).length = steps) :
    Vector (Vector Blake3.Word 5) (chains + steps) :=
  ⟨(wanted x w).toArray, by simp [wanted, h, Nat.add_comm]⟩

/-- The switches' settings: those with which the triangle makes what is wanted of what is
made. With digits that do not sum as they must, the steps are not as many as the circuit has,
and there are none. -/
def settings (x : Statement) (w : Signature) : List Bool :=
  if h : (walk x w).length = steps then
    Network.triangleSettings (madeV x w h) (wantedV x w h)
  else []

/-- The private inputs of a signature on a statement, as numbers, in the order the program
takes them: the leaf, the counter, the signature's values, each step's chain, position and
value, and each switch's setting. -/
def inputNumbers (x : Statement) (w : Signature) : List Nat :=
  [w.leaf.toNat, w.counter.toNat] ++ w.values.toList.flatMap (·.toList.map (·.toNat)) ++
    (walk x w).flatMap (fun (chain, position, value) =>
      [chain, position] ++ value.toList.map (·.toNat)) ++
    (settings x w).map (·.toNat)

/-- The private inputs of a signature on a statement. -/
def privateInputs (x : Statement) (w : Signature) : List Bits :=
  (inputNumbers x w).map fun value i => value.testBit i

end Examples.Chains
