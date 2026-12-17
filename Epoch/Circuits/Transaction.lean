import Epoch.Gadgets.Transaction
import Epoch.Gadgets.ValueChecks
import Epoch.Arithmetization.Lowering

/-!
# The transaction statement as a circuit

The transaction statement with `N` Actions (`Epoch/Spec/Transaction/Statement.lean`), without
spend authority, as a circuit program: `ak` and `nk` and the incoming viewing key; for each Action,
a composite chip, its private inputs, its spent note's paying key, commitment and Merkle root, its
nullifier and new commitment; then one call of the value checks per Action, which checks the
anchor and flag rules and adds the Action's values to the balance; and last, the balance asserted
equal to the value balance, sign-extended to 128 bits.

The public values are the specification's public input, in its order, one per public word:
`sighash` and `anchor` as 8 words of 32 bits each, `vbal` as one of 64 bits, `enS` and `enO` as
one bit each, then `nf_i` and `cm^new_i` as 8 words each for each Action. The first 19 are public
inputs, which the program reads as public values 0 to 18 and the circuit makes public as
themselves. Spend authority would read `sighash`; until it is added, nothing here does.

The chip system is whatever the circuit lowers to, and the proofs hold for every system it
lowers to. `Epoch/Check/Transaction.lean` checks that it lowers, and that a generated witness
satisfies it, for 2, 4, 8 and 16 Actions.
-/

namespace Circuits.Transaction

open R1CS (ChipSystem)
open Arithmetization Gadgets.Blake3 Gadgets.Transaction Gadgets.ValueChecks

/-! ## The circuit program -/

/-- The private inputs of one Action, as the circuit holds them: a 32-byte value as its 8
little-endian words, the diversifier as 3, a 64-bit value as one, and each layer of the Merkle
path as its sibling's words and the position's bit. -/
structure ActionInputs where
  /-- `d`, the diversifier of the spent note's address, as 3 words, the last holding 3 bytes. -/
  diversifier : Vector (Value 32) 3
  /-- `v^old`, the spent note's value. -/
  valueOld    : Value 64
  /-- `ρ^old`, the spent note's `ρ`. -/
  rhoOld      : Vector (Value 32) 8
  /-- `rcm^old`, the spent note's commitment trapdoor. -/
  rcmOld      : Vector (Value 32) 8
  /-- The spent note's Merkle path from the leaf up: each layer's sibling and the position's bit. -/
  path        : Vector (Vector (Value 32) 8 × Value 1) 32
  /-- `apk^new`, the new note's paying key. -/
  apkNew      : Vector (Value 32) 8
  /-- `v^new`, the new note's value. -/
  valueNew    : Value 64
  /-- `rcm^new`, the new note's commitment trapdoor. -/
  rcmNew      : Vector (Value 32) 8

/-- The private inputs of one Action, in order. -/
def actionInputs : CircuitM ActionInputs := do
  let diversifier ← privateInputs 3 32
  let valueOld ← privateInput 64
  let rhoOld ← privateInputs 8 32
  let rcmOld ← privateInputs 8 32
  let path ← Vector.ofFnM fun _ : Fin 32 => layerInputs
  let apkNew ← privateInputs 8 32
  let valueNew ← privateInput 64
  let rcmNew ← privateInputs 8 32
  return { diversifier, valueOld, rhoOld, rcmOld, path, apkNew, valueNew, rcmNew }

/-- What one Action holds: its private inputs, the root above its spent note, and its nullifier
and new commitment, which the circuit makes public. -/
structure ActionHandles where
  /-- The Action's private inputs. -/
  inputs        : ActionInputs
  /-- The Merkle root above the spent note's commitment. -/
  root          : Vector (Value 32) 8
  /-- `nf`, the Action's nullifier. -/
  nullifier     : Vector (Value 32) 8
  /-- `cm^new`, the new note's commitment. -/
  newCommitment : Vector (Value 32) 8

/-- One Action, a composite chip, with the transaction's `ivk` and `nk`: its private inputs,
`apk_old = H_apk(ivk ‖ d)`, `cm_old`, the root above `cm_old`, `nf = BLAKE3-keyed(nk, cm_old)` and
`cm_new`, whose `ρ` is `nf`. -/
def action (ivk nk : Vector (Value 32) 8) : CircuitM ActionHandles :=
  composite "action" do
    let a ← actionInputs
    let apkOld ← payingKey ivk a.diversifier
    let commitmentOld ← noteCommitment apkOld a.valueOld a.rhoOld a.rcmOld
    let root ← merkleRoot (nodeKeys 32) commitmentOld a.path
    let nf ← nullifier nk commitmentOld
    let commitmentNew ← noteCommitment a.apkNew a.valueNew nf a.rcmNew
    return ⟨a, root, nf, commitmentNew⟩

/-- The public inputs, in the order of the specification's public input encoding. -/
structure PublicHandles where
  /-- `sighash`, public values 0 to 7. -/
  sighash       : Vector (Value 32) 8
  /-- `anchor`, public values 8 to 15. -/
  anchor        : Vector (Value 32) 8
  /-- `vbal`, public value 16. -/
  valueBalance  : Value 64
  /-- `enS`, public value 17. -/
  enableSpends  : Value 1
  /-- `enO`, public value 18. -/
  enableOutputs : Value 1

/-- The public inputs, as public values 0 to 18: `sighash` and `anchor` as 8 words each, `vbal`
as one of 64 bits, and the flags `enS` and `enO` as one bit each. -/
def publicInputs : PublicHandles where
  sighash := Vector.ofFn fun k => publicValue 32 k
  anchor := Vector.ofFn fun k => publicValue 32 (8 + k)
  valueBalance := publicValue 64 16
  enableSpends := publicValue 1 17
  enableOutputs := publicValue 1 18

/-- What the program returns: `ak` and `nk`, and each Action's handles. -/
structure Handles (N : Nat) where
  /-- `ak`, the key that owns every spent note. -/
  ak      : Vector (Value 32) 8
  /-- `nk`, the nullifier deriving key of every spent note. -/
  nk      : Vector (Value 32) 8
  /-- Each Action's handles. -/
  actions : Vector ActionHandles N

/-- `ak` and `nk`, private, and `ivk = H_ivk(ak ‖ nk)`. -/
def keys : CircuitM (Vector (Value 32) 8 × Vector (Value 32) 8 × Vector (Value 32) 8) := do
  let ak ← privateInputs 8 32
  let nk ← privateInputs 8 32
  let ivk ← incomingViewingKey ak nk
  return (ak, nk, ivk)

/-- The value checks of Action `i` of `actions`, from the balance before it. -/
def checkStep {N : Nat} (anchor : Vector (Value 32) 8) (enableSpends enableOutputs : Value 1)
    (actions : Vector ActionHandles N) (balance : Vector (Value 64) 2) (i : Fin N) :
    CircuitM (Vector (Value 64) 2) :=
  checkAction actions[i].inputs.valueOld actions[i].inputs.valueNew
    (Vector.ofFn fun k => actions[i].root[k].xor anchor[k]) enableSpends enableOutputs balance

/-- The value balance: one call of the value checks per Action, from a balance of zero, and the
balance after them asserted to be the value balance, sign-extended to 128 bits. -/
def balance {N : Nat} (p : PublicHandles) (actions : Vector ActionHandles N) : CircuitM Unit := do
  let b ← (List.finRange N).foldlM (checkStep p.anchor p.enableSpends p.enableOutputs actions)
    #v[Value.constant 64 0, Value.constant 64 0]
  assertValueZero (b[0].xor p.valueBalance)
  assertValueZero (b[1].xor ((p.valueBalance.slice 63 1).broadcast 64))

/-- The circuit program with `N` Actions. -/
def program (N : Nat) : CircuitM (Handles N) := do
  let k ← keys
  let actions ← Vector.ofFnM fun _ : Fin N => action k.2.2 k.2.1
  balance publicInputs actions
  return ⟨k.1, k.2.1, actions⟩

/-- The circuit's public values: the public inputs, each as itself, then each Action's nullifier
and new commitment. -/
def publics {N : Nat} (h : Handles N) : List Term :=
  (publicInputs.sighash.toList ++ publicInputs.anchor.toList).map (·.term) ++
    [publicInputs.valueBalance.term, publicInputs.enableSpends.term,
      publicInputs.enableOutputs.term] ++
    h.actions.toList.flatMap fun a => (a.nullifier.toList ++ a.newCommitment.toList).map (·.term)

/-- The program's handles. It is irreducible, so that no proof evaluates the program, whose cost
grows with `N`; `handles_eq` unfolds it. -/
@[irreducible] def handles (N : Nat) : Handles N := (program N {}).1

theorem handles_eq (N : Nat) : handles N = (program N {}).1 := by unfold handles; rfl

/-- The circuit with `N` Actions. -/
def circuit (N : Nat) : Circuit := assemble (program N) publics

/-! ## The reduction

Its public input is the specification's, as the public values above hold it: each 32-byte value
as its little-endian words, `vbal` as its 64-bit two's complement, and each flag as one bit. Its
private witness is what the program's handles hold. -/

/-- The 8 little-endian words of a 32-byte value. -/
def digestWords (d : _root_.Transaction.Digest) : Vector Blake3.Word 8 := Blake3.keyWords d

/-- Public word `j` of public input `x`, as a number: `sighash` and `anchor` in words 0 to 15,
`vbal` in word 16, `enS` and `enO` in words 17 and 18, and `nf_i` and `cm^new_i` in words
`19 + 16 i` to `34 + 16 i`. -/
def publicNat {N : Nat} (x : _root_.Transaction.PublicInput N) (j : Nat) : Nat :=
  if h : j < 8 then (digestWords x.sighash)[j].toNat
  else if h : j < 16 then (digestWords x.anchor)[j - 8].toNat
  else if j = 16 then x.valueBalance.toNat
  else if j = 17 then x.enableSpends.toNat
  else if j = 18 then x.enableOutputs.toNat
  else if h : (j - 19) / 16 < N then
    if h' : (j - 19) % 16 < 8 then (digestWords x.nullifiers[(j - 19) / 16])[(j - 19) % 16].toNat
    else (digestWords x.newCommitments[(j - 19) / 16])[(j - 19) % 16 - 8].toNat
  else 0

/-- The public input of `x` to system `C`: its public values, one per word, zero-extended. -/
def encodePublic {N : Nat} (C : ChipSystem) (x : _root_.Transaction.PublicInput N) :
    R1CS.PublicInput C.publicWords :=
  fun j => BitVec.ofNat 64 (publicNat x j.val)

/-- The 32-byte value public words `first` to `first + 7` hold. -/
def publicDigestAt (C : ChipSystem) (pub : R1CS.PublicInput C.publicWords) (first : Nat) :
    _root_.Transaction.Digest :=
  Blake3.digest (Vector.ofFn fun k => publicWord 32 C pub (first + k))

/-- The public input a public input `pub` of `C` states. -/
def publicOf (N : Nat) (C : ChipSystem) (pub : R1CS.PublicInput C.publicWords) :
    _root_.Transaction.PublicInput N where
  sighash := publicDigestAt C pub 0
  anchor := publicDigestAt C pub 8
  valueBalance := publicWord 64 C pub 16
  enableSpends := (publicWord 1 C pub 17).getLsbD 0
  enableOutputs := (publicWord 1 C pub 18).getLsbD 0
  nullifiers := Vector.ofFn fun i => publicDigestAt C pub (19 + 16 * i.val)
  newCommitments := Vector.ofFn fun i => publicDigestAt C pub (27 + 16 * i.val)

/-- The first 11 bytes of 3 words: a diversifier. -/
def diversifierOfWords (ws : Vector Blake3.Word 3) : Vector Blake3.Byte 11 :=
  Vector.ofFn fun k => (ws.toList.flatMap Blake3.bytesOfWord).getD k.val 0

/-- The private witness of Action `a`'s handles, in environment `env`. -/
def actionWitness (env : Env) (a : ActionInputs) : _root_.Transaction.ActionWitness where
  diversifier := diversifierOfWords (wordsOf env a.diversifier)
  valueOld := wordOf env a.valueOld
  rhoOld := Blake3.digest (wordsOf env a.rhoOld)
  rcmOld := Blake3.digest (wordsOf env a.rcmOld)
  position := toWord 32 fun l => if h : l < 32 then a.path[l].2.term.eval env 0 else false
  siblings := Vector.ofFn fun l => Blake3.digest (wordsOf env a.path[l].1)
  apkNew := Blake3.digest (wordsOf env a.apkNew)
  valueNew := wordOf env a.valueNew
  rcmNew := Blake3.digest (wordsOf env a.rcmNew)

/-- The private witness handles `h` hold, in environment `env`. -/
def witnessOf {N : Nat} (env : Env) (h : Handles N) : _root_.Transaction.Witness N where
  ak := Blake3.digest (wordsOf env h.ak)
  nk := Blake3.digest (wordsOf env h.nk)
  actions := Vector.ofFn fun i => actionWitness env h.actions[i].inputs

/-- The private witness that witness `W` of `C`, on public input `pub`, holds: the values of the
program's handles. -/
def extract (N : Nat) (C : ChipSystem) (pub : R1CS.PublicInput C.publicWords)
    (W : R1CS.Witness C.wordLog) : _root_.Transaction.Witness N :=
  witnessOf (assembledVal (program N) publics ⟨vectorBits (circuit N) C W, publicBits C pub⟩)
    (handles N)

/-- The reduction from the statement with `N` Actions to the chip system `C`. Completeness is
not covered here, so the witness encoding is a placeholder. -/
def reduction (N : Nat) (C : ChipSystem) :
    R1CS.Reduction C.toSystem (_root_.Transaction.PublicInput N) (_root_.Transaction.Witness N)
    where
  encodePublic  := encodePublic C
  encodeWitness := fun _ _ _ => 0
  decodeWitness := fun x W => some (extract N C (encodePublic C x) W)

end Circuits.Transaction
