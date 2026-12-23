import Epoch.Check.Witness
import Epoch.Circuits.TransactionWithoutSpendAuthority
import Epoch.Proofs.R1CS
import Epoch.Tests.TransactionVectors

/-!
# Check: the transaction, WITHOUT SPEND AUTHORITY

`lake exe check-transaction-without-spend-authority <actions>` compiles the transaction's circuit
for that many Actions, 2, 4, 8 or 16, generates witnesses with the exporter's generator on the
public input of a statement (`encodePublic`), and checks, as `System.check` decides, which
satisfy the compiled system. The statements are the test vectors of an independent
implementation, for 8 and 16 Actions the one of 2 repeated, and each of the other cases changes
one thing of them; 8 and 16 Actions run fewer of the cases. For 2 and 4
Actions it also checks, on the vector, that the generator completeness is proved of
(`Entry.fillAll`), on the private inputs the theorem names (`privateInputs`), computes the same
witness: its time grows as the square of the Actions.

One case is there to be seen: the system is satisfied on **any sighash**, since nothing checks a
signature of it.

This is compiled code testing the compiler, the layout of a witness in words, and the exporter's
generator.
-/

namespace Check.Transaction

open Arithmetization TransactionWithoutSpendAuthority
open R1CS (ChipSystem PublicInput)

/-- The case in which only the sighash changes, and which must be accepted. -/
def anySighash : String := "ANY SIGHASH: SPEND AUTHORITY IS NOT CHECKED"

/-- The numbers of Actions the specification allows. -/
def allowed : List Nat := [2, 4, 8, 16]

/-- The vector of 2 Actions `k` times over: its Actions' nullifiers repeat, which the relation
does not forbid. -/
def repeated (k : Nat) : Statement (2 * k) × Witness (2 * k) :=
  let x := TransactionVectors.twoActionsPublic
  let w := TransactionVectors.twoActionsWitness
  let pick {α : Type} (v : Vector α 2) : Vector α (2 * k) := Vector.ofFn fun i => v[i.val % 2]
  ({ x with
      valueBalance := BitVec.ofInt 64 (k * x.valueBalance.toInt)
      nullifiers := pick x.nullifiers
      newCommitments := pick x.newCommitments },
    { w with actions := pick w.actions })

/-- A statement of `N` Actions and a witness of it to test with, for an even `N`. -/
def testCase (N : Nat) : Option (Statement N × Witness N) :=
  if h : N = 4 then
    some (h ▸ (TransactionVectors.fourActionsPublic, TransactionVectors.fourActionsWitness))
  else if h : 2 * (N / 2) = N then some (h ▸ repeated (N / 2))
  else none

/-- A witness's private inputs as numbers, in the order the circuit takes them. -/
def inputNumbers {N : Nat} (w : Witness N) : List Nat :=
  let words (d : Transaction.Digest) := (Blake3.keyWords d).toList.map (·.toNat)
  words w.ak ++ words w.nk ++ w.actions.toList.flatMap fun a =>
    [a.diversifier.toList.foldr (fun b n => b.toNat + 256 * n) 0, a.valueOld.toNat] ++
      words a.rhoOld ++ words a.rcmOld ++
      ((List.finRange 32).flatMap fun l =>
        words a.siblings[l] ++ [(a.position.getLsbD l.val).toNat]) ++
      words a.apkNew ++ [a.valueNew.toNat] ++ words a.rcmNew

/-- Whether the witness generated for `w` satisfies the compiled system on the public input of
`x` with the bits of `above` set in its word of flags, or why there is no witness. With
`proved`, the witness is checked to be that of the generator completeness is proved of. -/
def satisfied {N : Nat} (circuit : Circuit) (C : ChipSystem) (x : Statement N)
    (w : Witness N) (above : Nat) (proved : Bool) : Except String Bool := do
  -- Computed once: a public word is read many times.
  let words := Vector.ofFn (encodePublic x)
  let pub : PublicInput C.publicWords := fun j =>
    if h : j.val < publicWordCount N then
      words[j.val] ||| (if j.val = 9 then .ofNat 64 above else 0)
    else 0
  let ws ←
    if proved then Check.Witness.agreedWords circuit C pub (privateInputs w) (inputNumbers w)
    else
      match Check.Witness.words circuit C (List.ofFn fun j => (pub j).toNat).toArray
        (inputNumbers w) with
      | some ws => pure ws
      | none => throw "the private inputs are not those the circuit takes"
  let W : R1CS.Witness C.wordLog := fun i => BitVec.ofNat 64 (ws.getD i.val 0).toNat
  return C.toSystem.check pub W

/-- `w` with its last Action changed by `f`. -/
def changeLast {N : Nat} (w : Witness N) (f : ActionWitness → ActionWitness) : Witness N :=
  { w with actions := w.actions.mapFinIdx fun i a _ => if i + 1 = N then f a else a }

/-- `d` with one bit flipped. -/
def flip (d : Transaction.Digest) : Transaction.Digest := d.set 5 (d[5] ^^^ 8)

/-- What is checked: a label, a statement, a witness, the bits set above the flags, and whether
the system should be satisfied. The last Action's spent value is zero in the vector of 2 Actions,
and not in the one of 4. -/
def cases {N : Nat} (x : Statement N) (w : Witness N) :
    List (String × Statement N × Witness N × Nat × Bool) :=
  let onLast (f : Transaction.Digest → Transaction.Digest) (v : Vector Transaction.Digest N) :=
    v.mapFinIdx fun i d _ => if i + 1 = N then f d else d
  -- A path is checked where the value spent is not zero.
  let spends := (w.actions.toList.getLast?.map (·.valueOld != 0)).getD false
  let outputs := w.actions.toList.any (·.valueNew != 0)
  [("the vector", x, w, 0, true),
    (anySighash, { x with sighash := flip x.sighash }, w, 0,
      true),
    ("another anchor", { x with anchor := flip x.anchor }, w, 0, false),
    ("a wrong balance", { x with valueBalance := x.valueBalance + 1 }, w, 0, false),
    ("spends disabled", { x with enableSpends := false }, w, 0, false),
    ("outputs disabled", { x with enableOutputs := false }, w, 0, !outputs),
    ("a set bit above the two flags", x, w, 4, false),
    ("the top bit of the flags' word set", x, w, 2 ^ 63, false),
    ("another nullifier", { x with nullifiers := onLast flip x.nullifiers }, w, 0, false),
    ("another new commitment", { x with newCommitments := onLast flip x.newCommitments }, w, 0,
      false),
    ("another `ak`", x, { w with ak := flip w.ak }, 0, false),
    ("another `nk`", x, { w with nk := flip w.nk }, 0, false),
    ("another diversifier", x,
      changeLast w fun a =>
        { a with diversifier := a.diversifier.set 10 (a.diversifier[10] ^^^ 1) }, 0, false),
    ("another spent value", x,
      changeLast w fun a => { a with valueOld := a.valueOld ^^^ 1 }, 0, false),
    ("another `rho`", x, changeLast w fun a => { a with rhoOld := flip a.rhoOld }, 0, false),
    ("another `rcm` of the spent note", x,
      changeLast w fun a => { a with rcmOld := flip a.rcmOld }, 0, false),
    ("another recipient", x, changeLast w fun a => { a with apkNew := flip a.apkNew }, 0, false),
    ("another new value", x,
      changeLast w fun a => { a with valueNew := a.valueNew ^^^ 1 }, 0, false),
    ("another `rcm` of the new note", x,
      changeLast w fun a => { a with rcmNew := flip a.rcmNew }, 0, false),
    (s!"another position, of a value that is {if spends then "not " else ""}zero", x,
      changeLast w fun a => { a with position := a.position ^^^ 2 }, 0, !spends),
    (s!"another sibling, of a value that is {if spends then "not " else ""}zero", x,
      changeLast w fun a => { a with siblings := a.siblings.set 31 (flip a.siblings[31]) }, 0,
      !spends)]

/-- Runs the check with the number of Actions given. -/
def main (args : List String) : IO UInt32 := do
  let some N := args.head?.bind String.toNat? | do
    IO.eprintln "usage: check-transaction-without-spend-authority 2 | 4 | 8 | 16"
    return 2
  let some (x, w) := if N ∈ allowed then testCase N else none | do
    IO.eprintln s!"{N} Actions: the specification allows 2, 4, 8 or 16"
    return 2
  unless decide (Relation N x w) do
    IO.eprintln s!"{N} Actions: the vector does not meet the relation"
    return 1
  let circuit := circuit N
  let some C := circuit.compile | do
    IO.eprintln s!"{N} Actions: the circuit does not compile"
    return 1
  let mut ok := true
  -- Each case decides every row of the system, bit by bit, so the large circuits run fewer: those
  -- that reach the last Action, or the balance of them all, and the one that must be seen.
  let few := ["the vector", anySighash, "a wrong balance", "another nullifier",
    "another new commitment"]
  let chosen := (cases x w).filter fun c => N ≤ 4 || few.contains c.1
  let runs := chosen.zipIdx.map fun ((label, x', w', above, expected), i) =>
    (label, expected, above == 0 && decide (Relation N x' w'),
      Task.spawn fun _ => satisfied circuit C x' w' above (N ≤ 4 && i == 0))
  for (label, expected, related, run) in runs do
    match run.get with
    | .error e =>
      IO.eprintln s!"{N} Actions, {label}: {e}"
      return 1
    | .ok got =>
      IO.println s!"{N} Actions, {label}: satisfied={got}, expected {expected}"
      if got != expected || related != expected then ok := false
  return if ok then 0 else 1

end Check.Transaction
