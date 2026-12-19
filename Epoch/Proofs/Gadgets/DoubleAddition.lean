import Epoch.Proofs.Gadgets.ChordAddition
import Epoch.Proofs.Gadgets.DoubleAdd

/-!
# The equations of doubling a point and adding a table's entry

`DoubleAddSum`: the step's equations for two slopes below the prime, which the step's relation
with its three products gives (`doubleAddSum_of_relation`).
-/

namespace Gadgets.DoubleAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Chord Gadgets.DoubleAdd

/-- The second line's slope, from the sum `total` of the two slopes; `total` itself where the
entry is at infinity. -/
def secondSlope (p v first total : Nat) : Nat := (total + p - (if v ≠ 0 then first else 0)) % p

/-- The equations of the step `2A + T` over the field, for the point `(x, y)`, the entry
`(u, v)`, the tangent's numerator at the entry and the slopes `first` and `total`:

* with the entry and the point finite and not opposite, `first` times the first line's run is
  its rise, or the tangent's numerator where the point has the entry's `x`;
* with the point finite, not opposite the entry, and the sum not coming back to the point's `x`,
  `total` times the second line's run is `2 * y`, or `3 * x^2` where the entry is at infinity;
* the result is the entry for a point at infinity, the point for opposite points, the point at
  infinity where the sum comes back, and otherwise the second line's third point. -/
def DoubleAddSum (p x y u v tangent first total sumX sumY : Nat) : Prop :=
  (v ≠ 0 → y ≠ 0 → ¬Opposite x y u v →
    first * (if x = u then (y + y) % p else (u + p - x) % p) % p =
      if x = u then tangent else (v + p - y) % p) ∧
  (y ≠ 0 → ¬Opposite x y u v → ¬Back p x u v first →
    total * (if v ≠ 0 then (x + p - middleX p x u v first) % p else (y + y) % p) % p =
      if v ≠ 0 then (y + y) % p else (x * x % p + (x * x % p + x * x % p) % p) % p) ∧
  (sumX, sumY) =
    if y = 0 then (u, v) else if Opposite x y u v then (x, y)
    else if Back p x u v first then (0, 0)
    else (chordX p (middleX p x u v first) x (secondSlope p v first total),
      (secondSlope p v first total *
        ((x + p - chordX p (middleX p x u v first) x (secondSlope p v first total)) % p) % p +
          p - y) % p)

/-- The chip's relation with the three products gives the step's equations. -/
theorem doubleAddSum_of_relation
    {p x y u v tangent first total m₁ m₂ m₃ run runTotal second step sumX sumY : Nat}
    (h : DoubleAddRelation p x y u v tangent first total m₁ m₂ m₃ run runTotal second step sumX
      sumY)
    (h₁ : m₁ = first * run % p) (h₂ : m₂ = total * runTotal % p)
    (h₃ : m₃ = second * step % p) :
    first < p ∧ total < p ∧ DoubleAddSum p x y u v tangent first total sumX sumY := by
  obtain ⟨hfirst, htotal, hrun, hrunTotal, hsecond, hstep, hline₁, hline₂, hsum⟩ := h
  subst hrun hrunTotal hsecond hstep h₁ h₂ h₃
  exact ⟨hfirst, htotal, hline₁, hline₂, hsum⟩

end Gadgets.DoubleAddition
