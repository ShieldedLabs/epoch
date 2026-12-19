import Epoch.Gadgets.FieldProduct

/-!
# Hints of the field chips

What an honest prover supplies to the field chips beside the values themselves: a value's limbs,
and its fold and residues for each width. The check programs of the chips compute their private
inputs with these.
-/

namespace Check.FieldHints

open Gadgets.FieldProduct

/-- The four limbs of a 255-bit value, least significant first. -/
def limbsOf (x : Nat) : List Nat :=
  [x % 2 ^ 64, x / 2 ^ 64 % 2 ^ 64, x / 2 ^ 128 % 2 ^ 64, x / 2 ^ 192]

/-- A fold as end-around addition gives it: zero only for zero. -/
def wrap (value modulus : Nat) : Nat :=
  if value = 0 then 0 else if value % modulus = 0 then modulus else value % modulus

/-- For each width, the fold and the two residues of each of `values`, in the order the chips
take them. -/
def residuesOf (values : List Nat) : List Nat :=
  pairWidths.flatMap fun j => values.flatMap fun x =>
    let fold := wrap x (2 ^ (2 * j) - 1)
    [fold, wrap (fold % 2 ^ j + fold / 2 ^ j) (2 ^ j - 1), fold % (2 ^ j + 1)]

end Check.FieldHints
