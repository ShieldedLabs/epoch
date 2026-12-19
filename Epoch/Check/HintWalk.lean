import Epoch.Arithmetization.Encoding

/-!
# An honest prover's private inputs, from a program's log

A walk of a log that computes what an honest prover does: each private input with a hint source
is what its hint computes from the values before it, each other private input is taken from
those given, and each call's vectors are what its chip computes from its inputs, its own hints
among them. It also notes every AND constraint and assertion that fails on the way.

`lake exe check-hints` runs it on one gadget a case; a check of a whole circuit takes the
private inputs it computes (`privates`) to witness generation.
-/

open Arithmetization

namespace Check.Hints

/-! ## Walking a log -/

/-- What a walk has computed: the private inputs so far, the calls so far, the given private
inputs not yet taken, and what failed. -/
structure State where
  privates   : Array Nat := #[]
  calls      : Array (Array Memo × (Nat → Bits)) := #[]
  given      : List Nat
  failures   : Array String := #[]
  hinted     : Nat := 0

/-- The bits of each variable so far. -/
def State.env (s : State) : Env :=
  callsEnv (fun id i => (s.privates.getD id 0).testBit i) (fun _ _ => false) s.calls

/-- A term's number. -/
def termNumber (env : Env) (t : Term) : Nat := (toWord t.width (t.eval env)).toNat

/-- The number of limbs, least significant first. -/
def limbsNumber (env : Env) : List Term → Nat
  | [] => 0
  | t :: rest => termNumber env t + 2 ^ t.width * limbsNumber env rest

/-- The AND constraints of `chip` that fail, when it computes its vectors from the inputs
`inputs`: each by position, with its width and the words of its three expressions. -/
def chipFailures (chip : Chip) (inputs : Nat → Bits) : List String :=
  let ids := Array.range chip.committedWidths.length
  let memos := ids.map fun id => Memo.of (inputs id)
  let input := fun id => Memo.lookup memos id (inputs id)
  let table := computeTableRev chip.witnessSources.toArray chip.committedWidths.toArray input
    chip.expressions.reverse
  let word := fun i => match table[i]? with
    | some m => m.word
    | none => 0
  chip.andConstraints.zipIdx.filterMap fun (c, i) =>
    let mask : BitVec 64 := BitVec.ofNat 64 (2 ^ c.width - 1)
    if word c.a &&& word c.b &&& mask = word c.c &&& mask then none
    else some s!"{i} (width {c.width}: {(word c.a).toNat} and {(word c.b).toNat} is not \
      {(word c.c).toNat}; expressions {c.a}, {c.b}, {c.c} of {chip.expressions.length})"

/-- The state after an entry, in the composite `path`. -/
partial def step (path : String) (s : State) : Entry → State
  | .privateInput id w none =>
    match s.given with
    | n :: rest => { s with privates := s.privates.push (n % 2 ^ w), given := rest }
    | [] => { s with privates := s.privates.push 0,
                     failures := s.failures.push s!"{path}: private input {id} is not given" }
  | .privateInput _ w (some h) =>
    let n := h.op.eval (h.arguments.map (limbsNumber s.env))
    { s with privates := s.privates.push ((n >>> h.low) % 2 ^ w), hinted := s.hinted + 1 }
  | .call T k inputs =>
    let passed := inputBits s.env T.interface.inputs inputs
    let failed := chipFailures T.chip passed
    { s with
      calls := s.calls.push (T.chip.computeTable passed, T.chip.compute passed)
      failures := match failed with
        | [] => s.failures
        | _ :: _ => s.failures.push
            s!"{path}: call {k} of {T.name}: {failed.length} constraints fail: \
              {failed.take 3}" }
  | .assertZero value =>
    if termNumber s.env value = 0 then s
    else { s with failures := s.failures.push s!"{path}: an assertion fails" }
  | .composite name entries => entries.foldl (step (path ++ "/" ++ name)) s

/-- The private inputs of a program, by number, given those with no hint source in order: what
an honest prover's hints compute for the rest. -/
def privates {α : Type} (program : CircuitM α) (plain : List Nat) : Array Nat :=
  ((program {}).2.2.foldl (step "") { given := plain }).privates

end Check.Hints
