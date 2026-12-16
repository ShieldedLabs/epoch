import Epoch.Arithmetization.Description

/-!
# What a description means

A description `describe` returns expands to exactly the circuit's copy constraints, so it means
what the circuit means: every theorem about the circuit's copy constraints, such as
`Circuit.lower_sound`, holds of the constraints the description gives.
-/

namespace Arithmetization

theorem expand_of_describe {α : Type} {program : CircuitM α} {publics : α → List Term}
    {D : Description} (h : describe program publics = .ok D) :
    D.expand = some (assemble program publics).copyConstraints := by
  unfold describe at h
  cases hd : describeRuns (program {}).2.2 (assembled program publics).2
    (assembled program publics).1 with
  | error e => rw [hd] at h; cases h
  | ok D' =>
    rw [hd] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h; assumption
    · cases h

end Arithmetization
