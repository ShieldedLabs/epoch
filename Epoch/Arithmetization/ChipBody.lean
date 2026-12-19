import Epoch.Arithmetization.Builder
import Epoch.Arithmetization.Log

/-!
# Chip bodies: rows and calls in one program (study prototype)

A chip body is one program that both builds rows and calls other chips. Its rows go to the
chip's frame: one chip of the IR, built by the chip builder as a leaf chip is today. Its calls go
to the log, as a circuit program's do today. The two meet in two operations: `exportVector` gives
a vector of the frame as a value a call can read, and `materialize` gives a value of the log (a
value the body's caller passed, or a callee's output) as a vector of the frame that rows can
read. A body records what it materializes; how the vector is made equal to the value is for
what runs the body to say (`ChipTemplate.call`: as an input of the frame's call where it can).

A chip builder program is a body with no calls (`ChipM.rows`), and a circuit program is a body
with no rows (`ChipM.calls`); both lift into a body without being named, so a body's lines are
the lines a leaf chip or a composite has today.

A body is run as a chip template (`ChipTemplate.lean`).
-/

namespace Arithmetization

/-- A value a body materialized: committed vector `id` of the frame holds `term`, below the
term's width. -/
structure Materialized where
  id   : Nat
  term : Term
  deriving DecidableEq

/-- A chip body's run so far: its frame, the call of the log that the frame is, the counters of
the log after that call, the log the body has written, and what it has materialized, last
first. -/
structure ChipState where
  frame        : BuildState := {}
  frameCall    : Nat
  counters     : Counters
  log          : List Entry := []
  materialized : List Materialized := []

/-- A chip body: a program that builds its frame's rows and writes its calls to the log. -/
abbrev ChipM := StateM ChipState

namespace ChipM

/-- A chip builder program, run on the body's frame. -/
def rows {α : Type} (prog : BuilderM α) : ChipM α := fun s =>
  let r := prog.run s.frame
  (r.1, { s with frame := r.2 })

/-- A circuit program, run on the body's log. -/
def calls {α : Type} (prog : CircuitM α) : ChipM α := fun s =>
  let r := prog s.counters
  (r.1, { s with counters := r.2.1, log := s.log ++ r.2.2 })

instance : MonadLift BuilderM ChipM := ⟨rows⟩

instance : MonadLift CircuitM ChipM := ⟨calls⟩

end ChipM

namespace Builder

/-- The committed vector that holds `value`: `value` itself if it is one, else a new one, with
the rows that make it equal to `value`. What `output` does, without a name. -/
def committedVector {w : Nat} (value : Vec w) : BuilderM Nat := do
  let s ← get
  match committedId? s value with
  | some id => return id
  | none =>
    let stored ← addCommitted w (.expression value.expr)
    let difference ← xor stored value
    let ones ← constant w (2 ^ w - 1)
    let zero ← constant w 0
    pushConstraint difference ones zero
    return s.numCommitted

/-- A new committed vector that the chip's rows leave free, with its committed id. -/
def freeVector (w : Nat) : BuilderM (Vec w × Nat) := do
  let id := (← get).numCommitted
  let vector ← addCommitted w .input
  return (vector, id)

end Builder

/-- Vector `x` of the frame as a value a call can read: the frame's committed vector that holds
it, committed first if `x` is not one. -/
def exportVector {w : Nat} (x : Vec w) : ChipM (Value w) := fun s =>
  let r := (Builder.committedVector x).run s.frame
  (Value.whole w (.call s.frameCall r.1), { s with frame := r.2 })

/-- `value` as a vector of the frame that rows can read: a new free committed vector of the
frame, recorded as holding `value`. -/
def materialize {w : Nat} (value : Value w) : ChipM (Vec w) := fun s =>
  let r := (Builder.freeVector w).run s.frame
  (r.1.1, { s with frame := r.2, materialized := ⟨r.1.2, value.term⟩ :: s.materialized })

end Arithmetization
