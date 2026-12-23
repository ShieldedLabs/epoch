import Epoch.Arithmetization.Term

/-!
# Circuit programs

A circuit program writes a log. There is one kind of program: any program may commit vectors,
constrain them with AND rows, assert that a value is zero, and call chips. A chip is a program
with an interface, run once to give a template; a call records the template and the frame the
call runs in. So every invocation of a chip has the same rows, the same wiring and the same
witness program, and a chip may call chips to any depth.

What a log means is a property of an environment (`Entry.HoldsAll`): every row and assertion
holds, each stored value is what it stores, and each call's inputs are the caller's arguments and
its template holds in the environment the callee sees. The meaning of a value does not depend on
what the program does after it, so specifications compose without reference to a builder state.

How a committed vector is computed is recorded beside it (`Source`), for witness generation and
completeness. A source constrains nothing.
-/

namespace Arithmetization

/-- How witness generation computes a committed vector from the values before it. This is not a
constraint: a committed vector is only as constrained as the rows and stores make it. -/
inductive Source where
  /-- Supplied from outside the circuit: a private input. -/
  | free
  /-- The bitwise AND of two values. -/
  | and (x y : Term)
  /-- The sum of two values as integers, modulo `2 ^ width`, XORed with a mask if there is one. -/
  | sum (x y : Term) (mask : Option Term)
  /-- A value. -/
  | value (x : Term)
  /-- `y` if bit 0 of `bit` is set, and `x` otherwise. -/
  | mux (bit x y : Term)
  deriving DecidableEq, Repr, Inhabited

/-- An entry of a log. Vectors and rows are those of the program's own frame. -/
inductive Entry where
  /-- Committed vector `id`, of `width` bits, which witness generation computes from `source`. -/
  | commit (id width : Nat) (source : Source)
  /-- Rows `a[i] ∧ b[i] = c[i]` for each `i < width`, reading the program's own frame. -/
  | row (a b c : Term) (width : Nat)
  /-- Committed vector `id`, of `width` bits, constrained to equal `value`. -/
  | store (id width : Nat) (value : Term)
  /-- A layout request, with no meaning: the next committed vector starts a new word if
  `columns`, and the next row a new gate if `rows`. -/
  | align (columns rows : Bool)
  /-- An assertion that `value` is zero. -/
  | assertZero (value : Term)
  /-- A call, at frame `frame`, of the chip named `name`, whose inputs have widths `inputs` and
  are its committed vectors `0` onward, whose log is `body` and takes `frames` frames, with the
  caller's values `args` as its inputs. -/
  | call (name : String) (inputs : List Nat) (frames : Nat) (body : List Entry) (frame : Nat)
      (args : List Term)
  deriving Repr, Inhabited

/-- The inputs of a call are the arguments: input `j`, the callee's committed vector `first + j`,
holds argument `j` below its width. -/
def InputsBound (env : Env) (frame : Nat) : Nat → List Nat → List Term → Prop
  | _, [], _ => True
  | _, _ :: _, [] => True
  | first, width :: widths, arg :: args =>
    (∀ i < width, env (.vec frame first) i = arg.eval env i) ∧
      InputsBound env frame (first + 1) widths args

/-- `arg` is input `id` itself, of the chip called at frame `frame`: an argument that binds the
input to nothing. -/
def isOwnInput (arg : Term) (frame id width : Nat) : Bool :=
  arg.terms == [⟨.vec frame id, 0, 0, width⟩] && arg.constant == 0

mutual
/-- Entry `e` holds in `env`. -/
def Entry.Holds (env : Env) : Entry → Prop
  | .commit .. => True
  | .align .. => True
  | .row a b c width => ∀ i < width, (a.eval env.own i && b.eval env.own i) = c.eval env.own i
  | .store id width value => ∀ i < width, env (.vec 0 id) i = value.eval env i
  | .assertZero value => ∀ i < value.width, value.eval env i = false
  | .call _ inputs _ body frame args =>
    InputsBound env frame 0 inputs args ∧ Entry.HoldsAll (env.shift frame) body

/-- Every entry of a log holds in `env`. -/
def Entry.HoldsAll (env : Env) : List Entry → Prop
  | [] => True
  | e :: es => e.Holds env ∧ Entry.HoldsAll env es
end

mutual
/-- `x` and `y` are the same entry. Deciding equality of entries is by this check. -/
def Entry.same : Entry → Entry → Bool
  | .commit id width source, .commit id' width' source' =>
    id == id' && width == width' && source == source'
  | .row a b c width, .row a' b' c' width' => a == a' && b == b' && c == c' && width == width'
  | .store id width value, .store id' width' value' =>
    id == id' && width == width' && value == value'
  | .assertZero value, .assertZero value' => value == value'
  | .align columns rows, .align columns' rows' => columns == columns' && rows == rows'
  | .call name inputs frames body frame args, .call name' inputs' frames' body' frame' args' =>
    name == name' && inputs == inputs' && frames == frames' && Entry.sameAll body body' &&
      frame == frame' && args == args'
  | _, _ => false

/-- `Entry.same`, over lists. -/
def Entry.sameAll : List Entry → List Entry → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.same y && Entry.sameAll xs ys
  | _, _ => false
end

/-! ## Frames

A program's calls take consecutive frames, each as many as its chip takes: its own and those of
the chips it calls. Every program has such a log (`CircuitM.framed`), so two calls never share a
frame. -/

/-- The number of frames an entry takes. -/
def Entry.span : Entry → Nat
  | .call _ _ frames _ _ _ => frames
  | _ => 0

mutual
/-- If `e` is a call, it is at frame `lo`, and its chip's log is framed from 1 to the number of
frames the chip takes. -/
def Entry.Framed : Entry → Nat → Prop
  | .call _ _ frames body frame _, lo => frame = lo ∧ Entry.FramedAll body 1 frames
  | _, _ => True

/-- The calls of a log take consecutive frames, from `lo` up to `hi`. -/
def Entry.FramedAll : List Entry → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | e :: es, lo, hi => e.Framed lo ∧ Entry.FramedAll es (lo + e.span) hi
end

theorem Entry.framedAll_append : ∀ (l₁ l₂ : List Entry) (lo mid hi : Nat),
    Entry.FramedAll l₁ lo mid → Entry.FramedAll l₂ mid hi → Entry.FramedAll (l₁ ++ l₂) lo hi
  | [], _, _, _, _, h₁, h₂ => by
    simp only [Entry.FramedAll] at h₁
    rw [List.nil_append, h₁]; exact h₂
  | e :: es, l₂, lo, mid, hi, h₁, h₂ => by
    simp only [Entry.FramedAll, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, Entry.framedAll_append es l₂ _ mid hi h₁.2 h₂⟩

/-! ## Numbering

A program's committed vectors are numbered in the order it commits them, from those it starts
with: a chip starts with its inputs. Every program has such a log (`CircuitM.numbered`), so no two
committed vectors of a frame share a number. -/

/-- The number of vectors an entry commits to its program's frame. -/
def Entry.commits : Entry → Nat
  | .commit .. => 1
  | .store .. => 1
  | _ => 0

mutual
/-- If `e` commits a vector, it is vector `lo`; if it is a call, its chip's log is numbered from
the chip's inputs. -/
def Entry.Numbered : Entry → Nat → Prop
  | .commit id _ _, lo => id = lo
  | .store id _ _, lo => id = lo
  | .call _ inputs _ body _ _, _ => ∃ hi, Entry.NumberedAll body inputs.length hi
  | _, _ => True

/-- The vectors a log commits are numbered in order, from `lo` up to `hi`. -/
def Entry.NumberedAll : List Entry → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | e :: es, lo, hi => e.Numbered lo ∧ Entry.NumberedAll es (lo + e.commits) hi
end

theorem Entry.numberedAll_append : ∀ (l₁ l₂ : List Entry) (lo mid hi : Nat),
    Entry.NumberedAll l₁ lo mid → Entry.NumberedAll l₂ mid hi → Entry.NumberedAll (l₁ ++ l₂) lo hi
  | [], _, _, _, _, h₁, h₂ => by
    simp only [Entry.NumberedAll] at h₁
    rw [List.nil_append, h₁]; exact h₂
  | e :: es, l₂, lo, mid, hi, h₁, h₂ => by
    simp only [Entry.NumberedAll, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, Entry.numberedAll_append es l₂ _ mid hi h₁.2 h₂⟩

/-! ## Programs -/

/-- Where a program is: the next committed vector of its own frame, and the next frame for a
chip it calls. -/
structure Counters where
  /-- The number of committed vectors of the program's own frame so far. -/
  committed : Nat := 0
  /-- The next frame: one more than the frames taken so far by the chips the program called. -/
  frames    : Nat := 1
  deriving Repr

/-- A circuit program: from the counters, its result, the counters after it, and its log, whose
calls take the frames the counters count. -/
structure CircuitM (α : Type) where
  /-- The program's result, the counters after it and its log, from the counters. -/
  run    : Counters → α × Counters × List Entry
  /-- The log's calls take consecutive frames, from the counters' next frame to the next after. -/
  framed : ∀ c, Entry.FramedAll (run c).2.2 c.frames (run c).2.1.frames
  /-- The vectors the log commits are numbered in order, from the counters' next vector to the
  next after. -/
  numbered : ∀ c, Entry.NumberedAll (run c).2.2 c.committed (run c).2.1.committed

instance : Monad CircuitM where
  pure a := ⟨fun c => (a, c, []), fun _ => by simp [Entry.FramedAll],
    fun _ => by simp [Entry.NumberedAll]⟩
  bind m f :=
    ⟨fun c =>
      let r := m.run c
      let q := (f r.1).run r.2.1
      (q.1, q.2.1, r.2.2 ++ q.2.2),
     fun c => Entry.framedAll_append _ _ _ _ _ (m.framed c) ((f (m.run c).1).framed (m.run c).2.1),
     fun c => Entry.numberedAll_append _ _ _ _ _ (m.numbered c)
       ((f (m.run c).1).numbered (m.run c).2.1)⟩

/-- A program that takes no frames: its log `log` has no calls. -/
def CircuitM.plain {α : Type} (run : Counters → α × Counters)
    (log : Counters → List Entry)
    (counted : ∀ c, (run c).2.frames = c.frames := by intro _; rfl)
    (plain : ∀ c, Entry.FramedAll (log c) c.frames c.frames := by
      intro _; simp [Entry.FramedAll, Entry.Framed, Entry.span])
    (numbered : ∀ c, Entry.NumberedAll (log c) c.committed (run c).2.committed := by
      intro _; simp [Entry.NumberedAll, Entry.Numbered, Entry.commits]) : CircuitM α :=
  ⟨fun c => ((run c).1, (run c).2, log c), fun c => by rw [counted c]; exact plain c, numbered⟩

/-- A new committed vector of `w` bits, which witness generation computes from `source`. -/
def commit (w : Nat) (source : Source) : CircuitM (Value w) :=
  .plain (fun c => (Value.whole w (.vec 0 c.committed), { c with committed := c.committed + 1 }))
    (fun c => [.commit c.committed w source])

/-- A private input of `w` bits. -/
def privateInput (w : Nat) : CircuitM (Value w) := commit w .free

/-- A layout request: the next committed vector starts a new word if `columns`, and the next
row a new gate if `rows`. Two 32-bit vectors committed after it share a word, lane for lane,
and likewise the rows of two 32-bit operations a gate. -/
def align (columns rows : Bool) : CircuitM Unit :=
  .plain (fun c => ((), c)) (fun _ => [.align columns rows])

/-- Runs `n` steps in turn, each from the state the last left, and collects what each returns
beside its state: a hash chain, a Merkle path, a ripple of carries. -/
def chainM {σ β : Type} : {n : Nat} → (Fin n → σ → CircuitM (β × σ)) → σ →
    CircuitM (Vector β n × σ)
  | 0, _, state => pure (#v[], state)
  | n + 1, step, state => do
    let (outs, state) ← chainM (fun i : Fin n => step i.castSucc) state
    let (out, state) ← step (Fin.last n) state
    return (outs.push out, state)

/-- `n` private inputs of `w` bits. Together they are one value, which starts a new word if it
is 64 bits or more, as a vector of 64 bits or more does. -/
def privateInputs (n w : Nat) : CircuitM (Vector (Value w) n) := do
  align (decide (64 ≤ n * w)) false
  Vector.ofFnM fun _ => privateInput w

/-- A new committed vector of the program's own frame constrained to equal `value`. -/
def store {w : Nat} (value : Value w) : CircuitM (Value w) :=
  .plain (fun c => (Value.whole w (.vec 0 c.committed), { c with committed := c.committed + 1 }))
    (fun c => [.store c.committed w value.term])

/-- `value`, as a value that reads only the program's own frame: itself if it does, and stored
otherwise. A row reads only its own frame. -/
def own {w : Nat} (value : Value w) : CircuitM (Value w) :=
  if value.term.IsOwn then pure value else store value

/-- Asserts that `value` is zero. -/
def assertZero {w : Nat} (value : Value w) : CircuitM Unit :=
  .plain (fun c => ((), c)) (fun _ => [.assertZero value.term])

/-- Asserts that `x` and `y` are equal. -/
def assertEqual {w : Nat} (x y : Value w) : CircuitM Unit := assertZero (x.xor y)

/-- The rows `a ∧ b = c`, bit by bit. The values must read only the program's own frame. -/
def pushRow {w : Nat} (a b c : Value w) : CircuitM Unit :=
  .plain (fun counters => ((), counters)) (fun _ => [.row a.term b.term c.term w])

/-! ## Interfaces

What a chip takes and returns: values, and vectors and pairs of them. -/

/-- A type of values a chip can take or return. -/
class Wires (α : Type) where
  /-- What the values mean: words, and vectors and pairs of them. -/
  Meaning : Type
  /-- What the values hold in an environment. -/
  read : Env → α → Meaning
  /-- The width of each value, in order. -/
  widths : List Nat
  /-- The values as terms, in order. -/
  terms : α → List Term
  /-- The committed vectors `first` onward of frame `frame`, one per value, as the values. -/
  ofVectors : (frame first : Nat) → α
  /-- The values as a caller sees them, for a chip called at frame `k`. -/
  shift : Nat → α → α
  /-- Constants that mean `m`. -/
  constant : Meaning → α
  /-- `m` as private inputs: the bits of each of its words, in order. -/
  bits : Meaning → List Bits

instance (w : Nat) : Wires (Value w) where
  Meaning := BitVec w
  read := wordOf
  widths := [w]
  terms v := [v.term]
  ofVectors frame first := Value.whole w (.vec frame first)
  shift := Value.shift
  constant m := Value.constant w m.toNat
  bits m := [fun i => m.getLsbD i]

instance : Wires Unit where
  Meaning := Unit
  read _ _ := ()
  widths := []
  terms _ := []
  ofVectors _ _ := ()
  shift _ _ := ()
  constant _ := ()
  bits _ := []

instance {α β : Type} [Wires α] [Wires β] : Wires (α × β) where
  Meaning := Wires.Meaning α × Wires.Meaning β
  read env p := (Wires.read env p.1, Wires.read env p.2)
  widths := Wires.widths α ++ Wires.widths β
  terms p := Wires.terms p.1 ++ Wires.terms p.2
  ofVectors frame first :=
    (Wires.ofVectors frame first, Wires.ofVectors frame (first + (Wires.widths α).length))
  shift k p := (Wires.shift k p.1, Wires.shift k p.2)
  constant m := (Wires.constant m.1, Wires.constant m.2)
  bits m := Wires.bits (α := α) m.1 ++ Wires.bits (α := β) m.2

instance {α : Type} [Wires α] (n : Nat) : Wires (Vector α n) where
  Meaning := Vector (Wires.Meaning α) n
  read env v := Vector.ofFn fun i : Fin n => Wires.read env v[i]
  widths := (List.replicate n (Wires.widths α)).flatten
  terms v := v.toList.flatMap Wires.terms
  ofVectors frame first :=
    Vector.ofFn fun i : Fin n => Wires.ofVectors frame (first + i.val * (Wires.widths α).length)
  shift k v := v.map (Wires.shift k)
  constant m := Vector.ofFn fun i : Fin n => Wires.constant m[i]
  bits m := (List.ofFn fun i : Fin n => Wires.bits (α := α) m[i]).flatten

/-- A chip: a program run once on its inputs, its own committed vectors `0` onward. -/
structure Template (I O : Type) [Wires I] [Wires O] where
  /-- The chip's name; it has no effect on what the chip means. -/
  name   : String
  /-- The log of the chip's program. -/
  body   : List Entry
  /-- The frames the chip takes: its own and those of the chips it calls. -/
  frames : Nat
  /-- What the chip returns, over its own frames. -/
  out    : O
  /-- The chip's calls take the frames after its own. -/
  framed : Entry.FramedAll body 1 frames
  /-- The chip's vectors are numbered in order, from its inputs. -/
  numbered : ∃ hi, Entry.NumberedAll body (Wires.widths I).length hi

/-- The counters a chip's program starts from: its inputs committed, and no chip called. -/
def Template.start (I : Type) [Wires I] : Counters :=
  { committed := (Wires.widths I).length, frames := 1 }

/-- The chip named `name` of program `program`. -/
def Template.of {I O : Type} [Wires I] [Wires O] (name : String) (program : I → CircuitM O) :
    Template I O :=
  { name
    body := ((program (Wires.ofVectors 0 0)).run (Template.start I)).2.2
    frames := ((program (Wires.ofVectors 0 0)).run (Template.start I)).2.1.frames
    out := ((program (Wires.ofVectors 0 0)).run (Template.start I)).1
    framed := (program (Wires.ofVectors 0 0)).framed (Template.start I)
    numbered := ⟨_, (program (Wires.ofVectors 0 0)).numbered (Template.start I)⟩ }

/-- A call of chip `T` whose arguments may be the chip's inputs themselves. `args` is given the
chip's inputs, as the caller sees them, and returns the arguments. An input that is its own
argument is bound to nothing: it is a private input of the caller that lives in the chip's
columns and costs no check, as a private argument does in the reference prover's builder.
Witness generation takes such inputs from the private inputs, in order, at the call, and reads
every other argument in the values before the call: an argument that is not its own input
should read none of the chip's inputs. Returns the inputs and what the chip returns. -/
def callWhere {I O : Type} [Wires I] [Wires O] (T : Template I O) (args : I → I) :
    CircuitM (I × O) :=
  ⟨fun c =>
    let inputs : I := Wires.shift c.frames (Wires.ofVectors 0 0)
    ((inputs, Wires.shift c.frames T.out), { c with frames := c.frames + T.frames },
      [.call T.name (Wires.widths I) T.frames T.body c.frames (Wires.terms (args inputs))]),
   fun _ => by simp [Entry.FramedAll, Entry.Framed, Entry.span, T.framed],
   fun _ => by simpa [Entry.NumberedAll, Entry.Numbered, Entry.commits] using T.numbered⟩

/-- A call of chip `T` with `args`: a call none of whose inputs is its own argument. Returns
what the chip returns. -/
def call {I O : Type} [Wires I] [Wires O] (T : Template I O) (args : I) : CircuitM O := do
  let r ← callWhere T fun _ => args
  return r.2

/-! ## Rows -/

/-- The bitwise AND of `x` and `y`: a new committed vector, with the rows that define it. -/
def and {w : Nat} (x y : Value w) : CircuitM (Value w) := do
  let x ← own x
  let y ← own y
  let product ← commit w (.and x.term y.term)
  pushRow x y product
  return product

/-- `value` in a committed vector of the program's own frame, pinned by rows
`1 ∧ (out ⊕ value) = 0` and not by a copy constraint. A caller that reads it reads one vector,
where reading `value` would take a port for each of its terms. -/
def materialize {w : Nat} (value : Value w) : CircuitM (Value w) := do
  let value ← own value
  let out ← commit w (.value value.term)
  pushRow (Value.constant w (2 ^ w - 1)) (out.xor value) (Value.constant w 0)
  return out

/-- Asserts `x ∧ y = 0`, bit by bit. -/
def assertAndZero {w : Nat} (x y : Value w) : CircuitM Unit := do
  let x ← own x
  let y ← own y
  pushRow x y (Value.constant w 0)

/-- The sides of the rows saying `sum = x + y` modulo `2 ^ w`, `a ∧ b = c`, as the reference
prover's builder writes them. With `carry` the carries into each position, `x ⊕ y ⊕ sum`: row 0
says `carry[0] = 0`, as `1 ∧ carry[0] = 0`, and row `i + 1` says
`carry[i + 1] = maj(x[i], y[i], carry[i])`, as
`(x ⊕ y)[i] ∧ (y ⊕ sum)[i] = carry[i + 1] ⊕ x[i]`. Each of `x`, `y` and `sum` is read shifted by
one on the `a` and `b` sides, so neither has a whole vector unshifted. -/
def additionSides {w : Nat} (x y sum : Value w) : Value w × Value w × Value w :=
  let xY := x.xor y
  let carry := xY.xor sum
  ((xY.shiftLeft 1).xor (Value.constant w 1),
    ((y.xor sum).shiftLeft 1).xor (carry.place 0 1 0 w),
    (x.shiftLeft 1).xor (carry.place 1 (w - 1) 1 w))

/-- `x + y` modulo `2 ^ w`, committing the sum. -/
def wrappingAdd {w : Nat} (x y : Value w) : CircuitM (Value w) := do
  let x ← own x
  let y ← own y
  let sum ← commit w (.sum x.term y.term none)
  let sides := additionSides x y sum
  pushRow sides.1 sides.2.1 sides.2.2
  return sum

/-- `x + y` modulo `2 ^ w` and `(x + y) ⊕ mask`, committing the latter. -/
def wrappingAddXor {w : Nat} (x y mask : Value w) : CircuitM (Value w × Value w) := do
  let x ← own x
  let y ← own y
  let mask ← own mask
  let sumXorMask ← commit w (.sum x.term y.term (some mask.term))
  let sides := additionSides x y (sumXorMask.xor mask)
  pushRow sides.1 sides.2.1 sides.2.2
  return (sumXorMask.xor mask, sumXorMask)

end Arithmetization
