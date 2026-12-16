import Epoch.Arithmetization.Description

/-!
# What a description means

A description `describe` returns expands to exactly the circuit's copy constraints, so it means
what the circuit means: every theorem about the circuit's copy constraints, such as
`Circuit.lower_sound`, holds of the constraints the description gives.
-/

namespace Arithmetization

theorem expand_of_describe {s : CircuitBuilder} {D : Description} (h : describe s = .ok D) :
    D.expand = some s.finish.copyConstraints := by
  unfold describe at h
  cases hd : describeRuns s with
  | error e => rw [hd] at h; cases h
  | ok D' =>
    rw [hd] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h; assumption
    · cases h

end Arithmetization
