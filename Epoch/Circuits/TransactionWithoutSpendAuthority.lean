import Epoch.Gadgets.Balance
import Epoch.Gadgets.Merkle
import Epoch.Gadgets.Public
import Epoch.Spec.TransactionWithoutSpendAuthority

/-!
# The transaction as a circuit, WITHOUT SPEND AUTHORITY

**This circuit does not check that anyone authorized the spends.** No row and no assertion reads
the public words of `sighash`, and there is no signature among the private inputs. A proof of it
must not be used alone to authorize a spend.

It is the statement of `Epoch.Spec.TransactionWithoutSpendAuthority`, for `N` Actions. An Action
is one chip (`action`): its private inputs, its hashes, its Merkle path, its zero-value rule and
its step of the value balance. The root derives `ivk`, calls the chip once an Action, with the
balance's sums passed from each call to the next, and checks each Action's nullifier and new
commitment against the public words.

The public words are the specification's public input string, 64 bits to a word: `sighash` and
`anchor`, 4 words each, the value balance, the flags, then each Action's nullifier and new
commitment, 4 words each.
-/

namespace TransactionWithoutSpendAuthority

open Arithmetization Gadgets Gadgets.Blake3

/-! ## One Action -/

/-- What an Action takes: `ivk`, `nk`, the anchor, the word of flags, and the sums of the spent
values and of the new values before it. -/
abbrev ActionInputs :=
  DigestValue × DigestValue × DigestValue × Value 64 × (Value 128 × Value 128)

/-- The private inputs of the note an Action spends, in the order of `ActionWitness`: `d`,
`v^old`, `ρ^old`, `rcm^old`, and each layer's sibling and position bit. -/
abbrev SpentInputs :=
  Value 88 × Value 64 × DigestValue × DigestValue × Vector (DigestValue × Value 1) 32

namespace Spent

/-! The parts of `SpentInputs` by name, and of the words they hold (`SpentWords`), which are a
tuple of the same shape. -/

variable {α β γ δ ε : Type}

/-- `ρ^old`. -/
abbrev rho : α × β × γ × δ × ε → γ
  | (_, _, rho, _, _) => rho

/-- `rcm^old`. -/
abbrev rcm : α × β × γ × δ × ε → δ
  | (_, _, _, rcm, _) => rcm

/-- Each layer's sibling and position bit. -/
abbrev path : α × β × γ × δ × ε → ε
  | (_, _, _, _, path) => path

end Spent

/-- The private inputs of the note an Action makes: `apk^new`, `v^new` and `rcm^new`. -/
abbrev NewInputs := DigestValue × Value 64 × DigestValue

/-- An Action's private inputs. -/
abbrev ActionPrivate := SpentInputs × NewInputs

/-- What an Action returns: its private inputs, its nullifier and new commitment, and the sums
with its values added. -/
abbrev ActionOutputs :=
  ActionPrivate × (DigestValue × DigestValue) × (Value 128 × Value 128)

/-- A bit that is set if and only if `value` is not zero: the carry out of `value + (2^64 - 1)`. -/
def isNonZero (value : Value 64) : CircuitM (Value 1) := do
  let sum ← wrappingAdd (value.place 0 64 0 65) (Value.constant 65 (2 ^ 64 - 1))
  return sum.slice 64 1

/-- Asserts that `value` is zero or `x` and `y` are the same. `x` may be a call's result: the
reference's witness generator takes no store of a call's value combined with the program's own,
so it is stored alone first. -/
def assertZeroOrEqual (value : Value 64) (x y : DigestValue) : CircuitM Unit := do
  let nonZero ← isNonZero value
  let _ ← Vector.ofFnM fun i : Fin 8 => do
    let x ← own x[i]
    assertAndZero (nonZero.broadcast 32) (x.xor y[i])
  return ()

/-- The note an Action spends: its private inputs, and its commitment, derived from them and
`ivk`, which is in the tree of the anchor unless its value is zero. -/
def spentNote (ivk anchor : DigestValue) : CircuitM (SpentInputs × DigestValue) := do
  let diversifier ← privateInput 88
  let value ← privateInput 64
  let rho ← privateInputs 8 32
  let rcm ← privateInputs 8 32
  let apk ← payingKey ivk diversifier
  let commitment ← noteCommitment apk value rho rcm
  let (path, root) ← notePath 32 commitment
  assertZeroOrEqual value root anchor
  return ((diversifier, value, rho, rcm, path), commitment)

/-- The note an Action makes: its private inputs, and its commitment, derived from them and its
`ρ`, the Action's nullifier. -/
def newNote (rho : DigestValue) : CircuitM (NewInputs × DigestValue) := do
  let apk ← privateInputs 8 32
  let value ← privateInput 64
  let rcm ← privateInputs 8 32
  let commitment ← noteCommitment apk value rho rcm
  return ((apk, value, rcm), commitment)

/-- One Action: the note it spends, its nullifier, and the note it makes. Each value is zero
unless its kind is enabled, and is added to its sum. -/
def action : ActionInputs → CircuitM ActionOutputs
  | (ivk, nk, anchor, flags, sums) => do
    let (spent, commitmentOld) ← spentNote ivk anchor
    let nf ← nullifier nk commitmentOld
    let (new, commitmentNew) ← newNote nf
    let sums ← addValues (spent.2.1, new.2.1, sums.1, sums.2, flags)
    return ((spent, new), (nf, commitmentNew), sums)

/-- An Action as a chip. -/
def actionChip : Template ActionInputs ActionOutputs := Template.of "action" action

/-! ## The transaction -/

/-- The four public words from `first`. -/
def publicDigest {n : Nat} (publics : Vector (Value 64) n) (first : Nat) (h : first + 4 ≤ n) :
    Vector (Value 64) 4 :=
  Vector.ofFn fun j => publics[first + j.val]

/-- The public word of the value balance. -/
def balanceWord {N : Nat} (publics : Vector (Value 64) (publicWordCount N)) : Value 64 :=
  publics[8]'(by unfold publicWordCount; omega)

/-- The public word of flags: bit 0 enables spends of non-zero value, and bit 1 outputs. -/
def flagsWord {N : Nat} (publics : Vector (Value 64) (publicWordCount N)) : Value 64 :=
  publics[9]'(by unfold publicWordCount; omega)

/-- The eight 32-bit words of four 64-bit words. -/
def splitWords (words : Vector (Value 64) 4) : DigestValue :=
  Vector.ofFn fun k => words[k.val / 2].slice (32 * (k.val % 2)) 32

/-- Action `i` of `N`: a call of the chip, whose nullifier and new commitment are the public
words'. Returns the Action's private inputs, and the sums with its values added. -/
def actionStep {N : Nat} (publics : Vector (Value 64) (publicWordCount N))
    (ivk nk : DigestValue) (i : Fin N) (sums : Value 128 × Value 128) :
    CircuitM (ActionPrivate × (Value 128 × Value 128)) := do
  let (inputs, (nf, commitment), sums) ← call actionChip
    (ivk, nk, splitWords (publicDigest publics 4 (by unfold publicWordCount; omega)),
      flagsWord publics, sums)
  assertPublicWords nf (publicDigest publics (10 + 8 * i.val) (by unfold publicWordCount; omega))
  assertPublicWords commitment
    (publicDigest publics (14 + 8 * i.val) (by unfold publicWordCount; omega))
  return (inputs, sums)

/-- The number of assertions `0 = 0` added to the circuit of `N` Actions. The reference prover
refuses a circuit of fewer than 4,096 copy checks. An Action is 829 of them, and the rest of
the circuit 26, which this does not count: it pads the circuits of 2 and 4 Actions to 4,122, and
adds nothing to those of 8 and 16. -/
def paddingCount (N : Nat) : Nat := 4096 - 829 * N

/-- `count` assertions that zero is zero, a copy check each: they constrain nothing. -/
def pad (count : Nat) : CircuitM Unit := do
  let _ ← Vector.ofFnM fun _ : Fin count => assertZero (Value.constant 64 0)
  return ()

/-- What the program returns: `ak`, `nk` and each Action's private inputs. -/
structure Handles (N : Nat) where
  /-- `ak`'s words. -/
  ak : DigestValue
  /-- `nk`'s words. -/
  nk : DigestValue
  /-- Each Action's private inputs. -/
  actions : Vector ActionPrivate N

/-- The circuit program for `N` Actions, given its public words. The word of flags is zero above
its two flags; `ivk` is derived from the private `ak` and `nk`; and the sums the Actions end with
are equal, which is the value balance (`Gadgets.startSums`). **Nothing reads `sighash`, public
words 0 to 3.** -/
def program (N : Nat) (publics : Vector (Value 64) (publicWordCount N)) :
    CircuitM (Handles N) := do
  assertFlags (flagsWord publics)
  let ak ← privateInputs 8 32
  let nk ← privateInputs 8 32
  let ivk ← incomingViewingKey ak nk
  let (actions, sums) ← chainM (actionStep publics ivk nk) (startSums (balanceWord publics))
  assertEqual sums.1 sums.2
  pad (paddingCount N)
  return ⟨ak, nk, actions⟩

/-- The program's handles. It is irreducible, so that no proof evaluates the program, whose cost
grows with `N`; `handles_eq` unfolds it. -/
@[irreducible] def handles (N : Nat) : Handles N :=
  ((program N (publicValues (publicWordCount N))).run (Circuit.start (publicWordCount N))).1

theorem handles_eq (N : Nat) : handles N =
    ((program N (publicValues (publicWordCount N))).run (Circuit.start (publicWordCount N))).1 := by
  unfold handles; rfl

/-- The circuit of `N` Actions, **without spend authority**. -/
def circuit (N : Nat) : Circuit := Circuit.of (publicWordCount N) (program N)

/-! ## Its witness -/

/-- The words of a `SpentInputs`. -/
abbrev SpentWords :=
  BitVec 88 × BitVec 64 × Vector (BitVec 32) 8 × Vector (BitVec 32) 8 ×
    Vector (Vector (BitVec 32) 8 × BitVec 1) 32

/-- The words of a `NewInputs`. -/
abbrev NewWords := Vector (BitVec 32) 8 × BitVec 64 × Vector (BitVec 32) 8

/-- The Action whose private inputs are the words `spent` and `new`. -/
def actionOf (spent : SpentWords) (new : NewWords) : ActionWitness where
  diversifier := diversifierBytes spent.1
  valueOld := spent.2.1
  rhoOld := _root_.Blake3.digest (Spent.rho spent)
  rcmOld := _root_.Blake3.digest (Spent.rcm spent)
  position := toWord 32 fun l =>
    if h : l < 32 then ((Spent.path spent)[l]).2.getLsbD 0 else false
  siblings := (Spent.path spent).map fun layer => _root_.Blake3.digest layer.1
  apkNew := _root_.Blake3.digest new.1
  valueNew := new.2.1
  rcmNew := _root_.Blake3.digest new.2.2

/-- The words of the note an Action spends. -/
def spentWords (a : ActionWitness) : SpentWords :=
  (diversifierWord a.diversifier, a.valueOld, _root_.Blake3.keyWords a.rhoOld,
    _root_.Blake3.keyWords a.rcmOld,
    Vector.ofFn fun l => (_root_.Blake3.keyWords a.siblings[l],
      BitVec.ofBool (a.position.getLsbD l.val)))

/-- The words of the note an Action makes. -/
def newWords (a : ActionWitness) : NewWords :=
  (_root_.Blake3.keyWords a.apkNew, a.valueNew, _root_.Blake3.keyWords a.rcmNew)

/-- The private witness an environment holds: the values of the program's handles. -/
def extract (N : Nat) (env : Env) : Witness N where
  ak := _root_.Blake3.digest (wordsOf env (handles N).ak)
  nk := _root_.Blake3.digest (wordsOf env (handles N).nk)
  actions := Vector.ofFn fun i =>
    actionOf (Wires.read env (handles N).actions[i].1) (Wires.read env (handles N).actions[i].2)

/-- The private inputs of an Action, in the order the program takes them. -/
def actionInputs (a : ActionWitness) : List Bits :=
  Wires.bits (α := SpentInputs) (spentWords a) ++ Wires.bits (α := NewInputs) (newWords a)

/-- The private inputs of a witness: the words of `ak` and `nk`, then each Action's. -/
def privateInputs {N : Nat} (w : Witness N) : List Bits :=
  bitsOf (_root_.Blake3.keyWords w.ak) ++ (bitsOf (_root_.Blake3.keyWords w.nk) ++
    (List.ofFn fun i : Fin N => actionInputs w.actions[i]).flatten)

end TransactionWithoutSpendAuthority
