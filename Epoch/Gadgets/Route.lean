import Epoch.Gadgets.Swap

/-!
# Switching networks

A switching network exchanges, or does not, the items at two positions, one pair after another;
which it does is the prover's choice, a private bit of each switch. Whatever the bits, what
comes out is what went in, in some order: that is all soundness uses, and it holds of every
network. That a network can put its items in every order is a fact about the network alone
(`Network.apply`), which only completeness uses.

A circuit routes with one where the order depends on secrets: the chains of a one-time
signature are walked from positions the message's digest gives, so which step follows which is
not known when the circuit is built (`Epoch/Examples/Chains.lean`).
-/

namespace Gadgets

open Arithmetization

/-- A switching network on `n` positions: its switches in order, each the two positions it
exchanges or leaves. -/
abbrev Network (n : Nat) := List (Fin n × Fin n)

/-- What a network makes of `items` with switch settings `bits`, one for each switch: a set
switch exchanges its two positions' items. A switch with no setting left is not set. -/
def Network.apply {α : Type} {n : Nat} : Network n → List Bool → Vector α n → Vector α n
  | [], _, items => items
  | (i, j) :: net, bits, items =>
    Network.apply net bits.tail
      (if bits.headD false then (items.set i items[j]).set j items[i] else items)

/-- The triangle on `n` positions: for each position `i` in turn, switches of neighbours from
the last position down to `i`, which bring any one item at or after `i` down to `i` and move
those it passes up by one. It can put its items in every order, with a number of switches
quadratic in `n`. -/
def Network.triangle (n : Nat) : Network n :=
  (List.range n).flatMap fun i => (List.range (n - 1 - i)).filterMap fun t =>
    if h : 0 < n - 1 - t ∧ n - 1 - t < n then
      some (⟨n - 1 - t - 1, by omega⟩, ⟨n - 1 - t, h.2⟩)
    else none

/-- Row `i` of the triangle on `n` positions: the switches of neighbours from the last
position down to `i`. The triangle is its rows, one for each position in turn. -/
def Network.triangleRow (n i : Nat) : Network n :=
  (List.range (n - 1 - i)).filterMap fun t =>
    if h : 0 < n - 1 - t ∧ n - 1 - t < n then
      some (⟨n - 1 - t - 1, by omega⟩, ⟨n - 1 - t, h.2⟩)
    else none

/-- The settings with which row `i` of the triangle on `n` positions brings the item at
position `p`, at or after `i`, down to `i`: the switches of the positions after `i` up to `p`
are set. -/
def Network.rowSettings (n i p : Nat) : List Bool :=
  (List.range (n - 1 - i)).map fun t => decide (n - 1 - t ≤ p)

/-- The settings of rows `i` to `i + m` with which they make `wanted` of `items`: row `i`
brings down the first item at or after `i` that is the one wanted at `i`, and the rows after it
do the same with what it makes. -/
def Network.settingsFrom {α : Type} [BEq α] {n : Nat} (wanted : Vector α n) :
    Nat → Nat → Vector α n → List Bool
  | 0, _, _ => []
  | m + 1, i, items =>
    if h : i < n then
      let bits := Network.rowSettings n i (i + (items.toList.drop i).idxOf wanted[i])
      bits ++ Network.settingsFrom wanted m (i + 1)
        (Network.apply (Network.triangleRow n i) bits items)
    else []

/-- The settings with which the triangle makes `wanted` of `items`, where `wanted` is `items`
in another order. -/
def Network.triangleSettings {α : Type} [BEq α] {n : Nat} (items wanted : Vector α n) :
    List Bool :=
  Network.settingsFrom wanted n 0 items

/-- A switch's inputs: two items of `k` words, and its setting. -/
abbrev SwitchInputs (k : Nat) := Vector (Value 32) k × Vector (Value 32) k × Value 1

/-- A switch of two items of `k` words: the items, exchanged if the setting is set. Both
results are committed vectors, so a later switch reads each as a copy. -/
def switchItems {k : Nat} (inputs : SwitchInputs k) :
    CircuitM (Vector (Value 32) k × Vector (Value 32) k) := do
  let (x, y, bit) := inputs
  let (left, right) ← swap bit x y
  align true true
  let right ← Vector.ofFnM fun i : Fin k => materialize right[i]
  return (left, right)

/-- The switch chip for items of `k` words. -/
def switch (k : Nat) :
    Template (SwitchInputs k) (Vector (Value 32) k × Vector (Value 32) k) :=
  Template.of "switch" switchItems

/-- Routes `items`, each of `k` words, through network `net`: one call of the switch chip for
each switch, whose setting is a private input. -/
def route {n k : Nat} :
    Network n → Vector (Vector (Value 32) k) n → CircuitM (Vector (Vector (Value 32) k) n)
  | [], items => pure items
  | (i, j) :: net, items => do
    let (_, (left, right)) ← callWhere (switch k) fun (_, _, bit) => (items[i], items[j], bit)
    route net ((items.set i left).set j right)

end Gadgets
