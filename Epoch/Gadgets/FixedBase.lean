import Epoch.Gadgets.TableAddition
import Epoch.Gadgets.CompleteAddition

/-!
# Multiplying a fixed point by a scalar

`[k] G` for a public point `G` and a scalar `k` of 255 bits, by windows of eight bits: window
`w` holds bits `8 w` to `8 w + 7` of `k`, and its table has at `d` the point `[d 2^(8 w)] G`. So
the product is the sum of one entry of each of 32 tables, the last window holding seven bits.

Each entry but the last is added by the chord. The entry of a window is zero or a multiple of
`G` larger than the sum of the windows below it, and both are smaller than the group's order, so
the two are never equal and the chord's missing case does not arise. The last window can bring
the sum past the order, so its addition is the complete one, and every 255-bit scalar has a
witness.

The design is ShieldedLabs/epoch-joinsplit's `fixedFrame`.
-/

namespace Gadgets.FixedBase

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.TableAddition
  Gadgets.CompleteAddition

/-- Bits `low` to `low + width - 1` of `value`, as a table's ten-bit digit: the bits above them
are zero. -/
def digitOf {n : Nat} (value : Value n) (low width : Nat) : Value 10 :=
  ⟨⟨10, (value.slice low width).term.terms, (value.slice low width).term.constant⟩, rfl⟩

/-- Window `w` of a scalar: its bits `8 w` to `8 w + 7`, of which the last window has seven. -/
def windowDigit (scalar : FieldValue) (w : Nat) : Value 10 :=
  match w / 8 with
  | 0 => digitOf scalar.low[0] (8 * (w % 8)) 8
  | 1 => digitOf scalar.low[1] (8 * (w % 8)) 8
  | 2 => digitOf scalar.low[2] (8 * (w % 8)) 8
  | _ => digitOf scalar.top[0] (8 * (w % 8)) (if w % 8 = 7 then 7 else 8)

/-- The entry of window `w`'s table for a fixed point `G`, at `d`: `[d 2^(8 w)] G`, as `d` times
`G` doubled `8 w` times. -/
def windowEntry (G : Pallas.Point) (w d : Nat) : Nat :=
  pointEntry ((positionPoint (fun _ => G) (8 * w) 0).multiple d)

/-- `sum` plus the entries of the windows `windows`, in order, each added by the chord.
`tables w` is the name and the entries of window `w`'s table. -/
def windowSums (tables : Nat → String × (Nat → Nat)) (scalar : FieldValue) (sum : PointValue) :
    List Nat → CircuitM PointValue
  | [] => pure sum
  | w :: windows => do
    let entry ← entryPoint (tables w).1 (tables w).2 (windowDigit scalar w)
    windowSums tables scalar (← chordAdd entry sum) windows

/-- `[k] G` for the scalar `k` that `scalar` holds, any number below `2^255`, with `tables w`
the name and the entries of window `w`'s table for `G`: 32 table chips, 30 chord additions and
one complete addition. -/
def fixedMultiply (tables : Nat → String × (Nat → Nat)) (scalar : FieldValue) :
    CircuitM PointValue :=
  composite "pallas fixed base multiplication" do
    let first ← entryPoint (tables 0).1 (tables 0).2 (windowDigit scalar 0)
    let sum ← windowSums tables scalar first (List.range' 1 30)
    let last ← entryPoint (tables 31).1 (tables 31).2 (windowDigit scalar 31)
    completeAdd last sum

end Gadgets.FixedBase
