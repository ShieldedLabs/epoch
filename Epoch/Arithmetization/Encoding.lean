import Epoch.Arithmetization.Compile
import Epoch.Arithmetization.Witness

/-!
# A circuit's system, and how statements and witnesses are encoded in it

What each circuit's soundness and completeness theorems are stated with, besides its program
and the compiler: the chip system of a circuit (`Circuit.system`), the environment a witness of
it holds (`Circuit.env`), which soundness decodes, and the witness of an environment
(`Circuit.witness`) and of private inputs (`Circuit.generate`), which completeness encodes.
-/

namespace Arithmetization

open R1CS

/-! ## The system -/

/-- The circuit's chip system, given that the placement of its regions is valid. -/
def Circuit.system (circuit : Circuit)
    (h : ChipSystem.Valid circuit.shape circuit.regions
      (ioChecksOf circuit.shape.publicWords circuit.regions circuit.checks)) : ChipSystem :=
  ChipSystem.ofValid _ _ _ h

/-! ## The environment of a witness -/

/-- Bit `c` of the words: bit `c % 64` of word `c / 64`, and zero past the last word. -/
def columnBit {n : Nat} (words : Fin n → Word) (c : Nat) : Bool :=
  if h : c / 64 < n then (words ⟨c / 64, h⟩).getLsbD (c % 64) else false

/-- Column `c` of invocation `inv` of region `r` in witness `W`, and zero if there is none. -/
def frameBit (C : ChipSystem) (W : Witness C.wordLog) (r inv c : Nat) : Bool :=
  if hr : r < C.regions.size then
    if hi : inv < C.regions[r].invocations then columnBit (C.regions[r].sliceWitness W ⟨inv, hi⟩
      (C.regionsFit _ (Array.getElem_mem_toList hr))) c
    else false
  else false

/-- The columns of each frame in witness `W`: those of its invocation of its region. -/
def Circuit.cols (circuit : Circuit) (C : ChipSystem) (W : Witness C.wordLog) (f c : Nat) : Bool :=
  frameBit C W (circuit.tables.region.getD f 0) (circuit.tables.invocation.getD f 0) c

/-- The environment in which frame `f`'s committed vectors are its columns `cols f`, and a
vector the compiler has no columns for is zero. -/
def Tables.env (T : Tables) (cols : Nat → Nat → Bool) : Env
  | .vec f id => fun i =>
    match T.vector? f id with
    | some (column, width) => decide (i < width) && cols f (column + i)
    | none => false

/-- **The environment of a witness**: each frame's committed vectors are its columns. -/
def Circuit.env (circuit : Circuit) (C : ChipSystem) (W : Witness C.wordLog) : Env :=
  circuit.tables.env (circuit.cols C W)

/-! ## The witness of an environment -/

/-- The number of committed vectors frame `f`'s chip has columns for. -/
def Tables.vectors (T : Tables) (f : Nat) : Nat :=
  match T.region[f]? with
  | some r =>
    match T.layouts[r]? with
    | some l => l.columns.size
    | none => 0
  | none => 0

/-- **The columns of an environment**: column `c` of frame `f` holds the bit of the committed
vector that has that column, if one does. -/
def Tables.colsOf (T : Tables) (env : Env) (f c : Nat) : Bool :=
  (List.range (T.vectors f)).any fun id =>
    match T.vector? f id with
    | some (col, w) => decide (col ≤ c ∧ c < col + w) && env (.vec f id) (c - col)
    | none => false

/-- **The witness of columns**: each word of each frame's invocation holds the frame's columns. -/
def Circuit.witness (circuit : Circuit) (C : ChipSystem) (cols : Nat → Nat → Bool) :
    Witness C.wordLog :=
  fun g => pack64 fun lane => (List.range circuit.frameChips.length).any fun f =>
    match C.regions[circuit.tables.region.getD f 0]? with
    | some reg =>
      decide (reg.wordBase + circuit.tables.invocation.getD f 0 * reg.chip.numWords ≤ g.val ∧
          g.val < reg.wordBase + circuit.tables.invocation.getD f 0 * reg.chip.numWords +
            reg.chip.numWords) &&
        cols f (64 * (g.val - (reg.wordBase +
          circuit.tables.invocation.getD f 0 * reg.chip.numWords)) + lane.val)
    | none => false

/-! ## The witness of private inputs -/

/-- The bit of public word `w` at `b`, and zero past the last word and above bit 63. -/
def publicBit {pubWords : Nat} (pub : PublicInput pubWords) (w b : Nat) : Bool :=
  if h : w < pubWords ∧ b < 64 then (pub ⟨w, h.1⟩).getLsbD b else false

/-- The environment witness generation starts from: the circuit's own first vectors hold the
public words, and nothing else is committed. -/
def startEnv {m : Nat} (pub : PublicInput m) : Env
  | .vec 0 j => publicBit pub j
  | .vec _ _ => fun _ => false

/-- **The witness of a circuit**, for chip system `C` of it: what witness generation
(`Entry.fillAll`) fills from the public input and the private inputs `ps`, laid out in the
system's words. -/
def Circuit.generate (circuit : Circuit) (C : ChipSystem) (pub : PublicInput C.publicWords)
    (ps : List Bits) : Witness C.wordLog :=
  circuit.witness C (circuit.tables.colsOf (Entry.fillAll (startEnv pub) ps circuit.log).1)

/-- The bits of each word, in order: the private inputs that hold the words. -/
def bitsOf {w n : Nat} (X : Vector (BitVec w) n) : List Bits :=
  List.ofFn fun i : Fin n => fun j => X[i].getLsbD j

end Arithmetization
