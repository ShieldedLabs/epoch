import Epoch.Arithmetization.Log

/-!
# Witness generation

`Entry.fillAll` walks a log and fills every committed vector: one with a source from what the
source computes (`Source.computed`), a stored value from the value, a private input from the
next of the private inputs given, and a called chip's inputs from the call's arguments, or from
the private inputs where an input is its own argument. This is the function completeness is
proved of (`Honest`): an honest prover's witness is its result, not some witness that exists.

Private inputs are taken in the order the log commits them. One that is missing is zero.
-/

namespace Arithmetization

/-- `env`, with the bits of `v` replaced by `bits`. -/
def Env.set (env : Env) (v : Var) (bits : Bits) : Env := fun u => if u = v then bits else env u

/-- `env`, with frames `k` to `k + n - 1` holding frames `0` to `n - 1` of `ε`. -/
def Env.graft (env : Env) (k n : Nat) (ε : Env) : Env
  | .vec frame id =>
    if k ≤ frame ∧ frame < k + n then ε (.vec (frame - k) id) else env (.vec frame id)

/-- `env`, with the inputs of the chip called at frame `k`, of widths `ws`, holding `vals`
below their widths and zero above. -/
def Env.bindTo (env : Env) (k : Nat) (ws : List Nat) (vals : Nat → Bits) : Env
  | .vec frame id =>
    if frame = k ∧ id < ws.length then fun i => decide (i < ws.getD id 0) && vals id i
    else env (.vec frame id)

/-- What witness generation computes for a committed vector of `w` bits with source `source`,
from the values before it; `none` for a private input, which it is given. Sums are modulo
`2 ^ w`. -/
def Source.computed (env : Env) (w : Nat) : Source → Option (BitVec w)
  | .free => none
  | .and x y => some (toWord w (x.eval env) &&& toWord w (y.eval env))
  | .sum x y none => some (toWord w (x.eval env) + toWord w (y.eval env))
  | .sum x y (some mask) =>
    some ((toWord w (x.eval env) + toWord w (y.eval env)) ^^^ toWord w (mask.eval env))
  | .value x => some (toWord w (x.eval env))
  | .mux bit x y =>
    some (if bit.eval env 0 then toWord w (y.eval env) else toWord w (x.eval env))

/-- The private inputs a call takes for its chip's inputs: one for each input that is its own
argument, in order. -/
def ownInputs (frame : Nat) : Nat → List Nat → List Term → Nat
  | first, width :: widths, arg :: args =>
    (if isOwnInput arg frame first width then 1 else 0) + ownInputs frame (first + 1) widths args
  | _, _, _ => 0

/-- What witness generation gives input `id` of the chip called at frame `frame`: the next of
the private inputs `ps` if the input is its own argument, and what its argument holds in `env`
otherwise. `first` is the number of the first input of `widths`. -/
def inputValue (env : Env) (frame : Nat) (ps : List Bits) :
    Nat → List Nat → List Term → Nat → Bits
  | first, width :: widths, arg :: args, id =>
    if isOwnInput arg frame first width then
      if id = first then ps.headD (fun _ => false)
      else inputValue env frame ps.tail (first + 1) widths args id
    else
      if id = first then arg.eval env
      else inputValue env frame ps (first + 1) widths args id
  | _, _, _, _ => fun _ => false

mutual
/-- Fills what entry `e` commits, from `env` and the private inputs `ps`: the environment
after, and the private inputs left. -/
def Entry.fill (env : Env) (ps : List Bits) : Entry → Env × List Bits
  | .commit id width source =>
    match source.computed env width with
    | some v => (env.set (.vec 0 id) fun i => v.getLsbD i, ps)
    | none =>
      let v := toWord width (ps.headD fun _ => false)
      (env.set (.vec 0 id) fun i => v.getLsbD i, ps.tail)
  | .store id width value =>
    let v := toWord width (value.eval env)
    (env.set (.vec 0 id) fun i => v.getLsbD i, ps)
  | .call _ inputs frames body frame args =>
    let bound := env.bindTo frame inputs (inputValue env frame ps 0 inputs args)
    let filled := Entry.fillAll (bound.shift frame) (ps.drop (ownInputs frame 0 inputs args)) body
    (env.graft frame frames filled.1, filled.2)
  | .align .. => (env, ps)
  | .row .. => (env, ps)
  | .assertZero .. => (env, ps)

/-- Fills what a log commits, entry by entry. -/
def Entry.fillAll (env : Env) (ps : List Bits) : List Entry → Env × List Bits
  | [] => (env, ps)
  | e :: es =>
    let filled := e.fill env ps
    Entry.fillAll filled.1 filled.2 es
end

end Arithmetization
