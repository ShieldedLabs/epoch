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

/-- Routes `items`, each of `k` words, through network `net`, with the switches' rows in this
frame, as the reference prover writes a swap: a switch commits its left result, and its right
is the XOR of that and its two items. `bits` are the settings, in order; a switch with none
left is not set. -/
def routeItems {n k : Nat} :
    Network n → List (Value 1) → Vector (Vector (Value 32) k) n →
      CircuitM (Vector (Vector (Value 32) k) n)
  | [], _, items => pure items
  | (i, j) :: net, bits, items => do
    let (left, right) ← swap (bits.headD (Value.constant 1 0)) items[i] items[j]
    routeItems net bits.tail ((items.set i left).set j right)

/-- A network chip's inputs: the items, and a setting for each switch. -/
abbrev RouteInputs (n k m : Nat) := Vector (Vector (Value 32) k) n × Vector (Value 1) m

/-- The chip of network `net` on items of `k` words: every switch's rows are its own, once for
every call. -/
def network {n : Nat} (net : Network n) (k : Nat) :
    Template (RouteInputs n k net.length) (Vector (Vector (Value 32) k) n) :=
  Template.of "network" fun inputs => routeItems net inputs.2.toList inputs.1

/-- Routes `items`, each of `k` words, through network `net`: one call of the network's chip,
whose settings are private inputs, and whose results the caller stores. -/
def route {n k : Nat} (net : Network n) (items : Vector (Vector (Value 32) k) n) :
    CircuitM (Vector (Vector (Value 32) k) n) := do
  let r ← callWhere (network net k) fun inputs => (items, inputs.2)
  let routed ← Vector.ofFnM fun t : Fin n => Vector.ofFnM fun u : Fin k => own r.2[t][u]
  return routed

end Gadgets
