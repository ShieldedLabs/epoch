import Epoch.Gadgets.Route
import Epoch.Proofs.Gadgets.Swap
import Epoch.Proofs.Gadgets.Compression

/-!
# What comes out of a switching network is what went in, in some order

`route_spec`: whatever the switches' settings, the routed items are the network applied to
the items with some settings (`Network.apply`), and so each is one of the items
(`route_mem`). This holds of every network, and it is all the soundness of a circuit that
routes tagged values needs: an item made twice would only be a value read twice.
-/

namespace Gadgets

open Arithmetization

/-! ## Networks -/

/-- **A network moves items, and makes none**: whatever the settings, each item it makes is
one of its items. -/
theorem Network.getElem_apply {α : Type} {n : Nat} :
    ∀ (net : Network n) (bits : List Bool) (items : Vector α n) (t : Fin n),
      ∃ u : Fin n, (Network.apply net bits items)[t] = items[u]
  | [], _, _, t => ⟨t, rfl⟩
  | (i, j) :: net, bits, items, t => by
    rw [Network.apply]
    obtain ⟨u, hu⟩ := Network.getElem_apply net bits.tail
      (if bits.headD false then (items.set i items[j]).set j items[i] else items) t
    rw [hu]
    split
    · simp only [Fin.getElem_fin, Vector.getElem_set]
      split
      · exact ⟨i, rfl⟩
      · split
        · exact ⟨j, rfl⟩
        · exact ⟨u, rfl⟩
    · exact ⟨u, rfl⟩

/-! ## The switch -/

/-- What a switch means: its items, exchanged if its setting is set. -/
def switchWords {k : Nat} (inputs : Wires.Meaning (SwitchInputs k)) :
    Vector (BitVec 32) k × Vector (BitVec 32) k :=
  let (x, y, bit) := inputs
  if bit.getLsbD 0 then (y, x) else (x, y)

/-- **The switch program**: its results are its items, exchanged if its setting is set. -/
theorem switchItems_spec {k : Nat} (inputs : SwitchInputs k) :
    Spec (switchItems inputs) fun out env =>
      Wires.read env out = switchWords (Wires.read env inputs) := by
  obtain ⟨x, y, bit⟩ := inputs
  unfold switchItems
  refine Spec.seq (swap_spec bit x y) fun swapped => Spec.seq (align_spec _ _) fun _ =>
    Spec.seq (Spec.ofFnM fun i : Fin k => materialize_spec swapped.2[i]) fun right =>
      Spec.pure fun env hright _ hswap => ?_
  have hbit : (wordOf env bit).getLsbD 0 = bit.term.eval env 0 := by simp
  show (wordsOf env swapped.1, wordsOf env right) =
    if (wordOf env bit).getLsbD 0 then (wordsOf env y, wordsOf env x)
    else (wordsOf env x, wordsOf env y)
  have hleft : wordsOf env swapped.1 =
      if bit.term.eval env 0 then wordsOf env y else wordsOf env x := by
    apply Vector.ext; intro i hi
    have := (hswap ⟨i, hi⟩).1
    cases hb : bit.term.eval env 0 <;> simpa [hb] using this
  have hright : wordsOf env right =
      if bit.term.eval env 0 then wordsOf env x else wordsOf env y := by
    apply Vector.ext; intro i hi
    have h₁ := (hright ⟨i, hi⟩).2
    have h₂ := (hswap ⟨i, hi⟩).2
    rw [Blake3.getElem_wordsOf]
    cases hb : bit.term.eval env 0 <;> simp_all
  rw [hleft, hright, hbit]
  cases bit.term.eval env 0 <;> rfl

/-! ## Routing -/

/-- The words of each of `items`. -/
abbrev itemWords {k n : Nat} (env : Env) (items : Vector (Vector (Value 32) k) n) :
    Vector (Vector (BitVec 32) k) n :=
  Wires.read env items

theorem getElem_itemWords {k n : Nat} (env : Env) (items : Vector (Vector (Value 32) k) n)
    (i : Nat) (hi : i < n) : (itemWords env items)[i] = wordsOf env items[i] := by
  show (Vector.ofFn fun l : Fin n => Wires.read env items[l])[i] = _
  rw [Vector.getElem_ofFn]
  rfl

/-- The words of items with one replaced. -/
theorem itemWords_set {k n : Nat} (env : Env) (items : Vector (Vector (Value 32) k) n)
    (i : Fin n) (x : Vector (Value 32) k) :
    itemWords env (items.set i x) = (itemWords env items).set i (wordsOf env x) := by
  apply Vector.ext; intro j hj
  rw [getElem_itemWords, Vector.getElem_set, Vector.getElem_set]
  split
  · rfl
  · rw [getElem_itemWords]

/-- **Routing.** Whatever the switches' settings, the routed items are what the network makes
of the items with some settings. -/
theorem route_spec {n k : Nat} :
    ∀ (net : Network n) (items : Vector (Vector (Value 32) k) n),
      Spec (route net items) fun out env => ∃ bits : List Bool,
        itemWords env out = Network.apply net bits (itemWords env items)
  | [], items => Spec.pure fun _ => ⟨[], rfl⟩
  | (i, j) :: net, items => by
    rw [route]
    refine Spec.seq (callWhere_spec_args (R := fun i o => o = switchWords i) switchItems_spec
      "switch" _) fun r => (route_spec net _).mono fun out env ⟨bits, hout⟩ hswitch => ?_
    obtain ⟨⟨x, y, bit⟩, left, right⟩ := r
    refine ⟨(wordOf env bit).getLsbD 0 :: bits, ?_⟩
    have hs : (wordsOf env left, wordsOf env right) =
        if (wordOf env bit).getLsbD 0 then (wordsOf env items[j], wordsOf env items[i])
        else (wordsOf env items[i], wordsOf env items[j]) := hswitch
    rw [hout, Network.apply, itemWords_set, itemWords_set]
    refine congrArg _ (Vector.ext fun l hl => ?_)
    simp only [List.headD_cons]
    cases hb : (wordOf env bit).getLsbD 0 <;> rw [hb] at hs <;>
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hs
    · simp only [h₁, h₂, Vector.getElem_set, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h; subst h; exact (getElem_itemWords env items j.val j.isLt).symm
      · split
        · rename_i h; subst h; exact (getElem_itemWords env items i.val i.isLt).symm
        · rfl
    · simp only [h₁, h₂, Vector.getElem_set, ↓reduceIte, Fin.getElem_fin, getElem_itemWords]

/-- **Routing makes no item**: each routed item is one of the items. -/
theorem route_mem {n k : Nat} (net : Network n) (items : Vector (Vector (Value 32) k) n) :
    Spec (route net items) fun out env => ∀ t : Fin n, ∃ u : Fin n,
      wordsOf env out[t] = wordsOf env items[u] :=
  (route_spec net items).mono fun out env ⟨bits, hout⟩ t => by
    obtain ⟨u, hu⟩ := Network.getElem_apply net bits (itemWords env items) t
    refine ⟨u, ?_⟩
    show wordsOf env out[t.val] = wordsOf env items[u.val]
    rw [← getElem_itemWords env out t.val t.isLt, ← getElem_itemWords env items u.val u.isLt]
    simpa [hout] using hu

/-! ## An honest prover can run them -/

/-- **An honest prover can run a switch**, on inputs in scope. -/
theorem switchItems_honest {k : Nat} (inputs : SwitchInputs k) {c : Counters} {pre : Env → Prop}
    (hin : Wires.Below c inputs) :
    Honest (switchItems inputs) c pre (fun r c' => Wires.Below c' r) fun _ _ => True := by
  obtain ⟨x, y, bit⟩ := inputs
  simp only [below_prod, below_value] at hin
  obtain ⟨hx, hy, hb⟩ := hin
  unfold switchItems
  refine Honest.seq (swap_honest bit x y hb hx hy) fun swapped c₁ h₁ hswapped =>
    Honest.seq (align_honest true true) fun _ c₂ h₂ _ =>
    Honest.seq (Honest.ofFnM (fun (r : Value 32) c' => r.term.Below c')
      (fun _ _ _ hle h => h.mono hle) (Q := fun _ _ _ => True) c₂ fun i c₃ h₃ =>
        materialize_honest swapped.2[i] (by have := hswapped.2; scope)) fun right c₄ h₄ hright =>
    Honest.pure ((below_prod _).mpr ⟨by have := hswapped.1; scope,
      below_of_getElem fun i hi => hright ⟨i, hi⟩⟩) fun _ _ => trivial

/-- The private input of a switch set as `b`. -/
def settingBits (b : Bool) : Bits := fun i => (BitVec.ofBool b).getLsbD i

/-- **Routing with given settings.** An honest prover can route items in scope with any
settings, one for each switch: the next of the private inputs. The routed items are what the
network makes of the items with those settings. -/
theorem route_honest {n k : Nat} {pre : Env → Prop} :
    ∀ (net : Network n) (bits : List Bool) (items : Vector (Vector (Value 32) k) n)
      {c : Counters}, bits.length = net.length →
      (∀ (i : Nat) (h : i < n), Wires.Below c items[i]) →
      Honest (route net items) c pre (fun r c' => ∀ (i : Nat) (h : i < n), Wires.Below c' r[i])
        (fun r e => itemWords e r = Network.apply net bits (itemWords e items))
        (bits.map settingBits)
  | [], bits, items, c, _, hitems => by
    cases bits with
    | nil => exact Honest.pure hitems fun _ _ => rfl
    | cons _ _ => simp at *
  | (i, j) :: net, [], items, c, hlen, _ => by simp at hlen
  | (i, j) :: net, b :: bits, items, c, hlen, hitems => by
    rw [route]
    obtain ⟨given, hgiven⟩ : ∃ given : SwitchInputs k, given =
      (items[i], items[j], Wires.constant (α := Value 1) (BitVec.ofBool b)) := ⟨_, rfl⟩
    refine Honest.seqSpec (callWhere_honest_given (I := SwitchInputs k)
      (O := Vector (Value 32) k × Vector (Value 32) k) (program := switchItems)
      (P := fun _ => True) (R := fun _ _ => True) (ps := [settingBits b])
      (switchItems_honest _ (below_ofVectors (SwitchInputs k))) _ _ given ?_ (fun hpos => ?_)
      fun _ _ => trivial)
      (callWhere_spec_args (R := fun i o => o = switchWords i) switchItems_spec "switch" _)
      (fun r c₁ h₁ hscope => (route_honest net bits _ (by simpa using hlen) ?_).mono
        (fun _ h => h) (fun _ _ h => h) fun out e hpre hout => ?_) (by simp)
    · rw [hgiven]
      exact (below_prod _).mpr ⟨hitems i.val i.isLt, (below_prod _).mpr
        ⟨hitems j.val j.isLt, below_wiresConstant c _⟩⟩
    · have h := argsGiven_prod (argsGiven_given hpos 0 (hitems i.val i.isLt))
        (argsGiven_prod (argsGiven_given hpos _ (hitems j.val j.isLt))
          (argsGiven_private (α := Value 1) c.frames _ (BitVec.ofBool b)))
      rw [hgiven]
      exact h
    · obtain ⟨hl, hr⟩ := (below_prod _).mp hscope.2
      intro l hl'
      rw [Vector.getElem_set]
      split
      · exact hr
      · rw [Vector.getElem_set]
        split
        · exact hl
        · exact (hitems l hl').mono h₁
    · obtain ⟨⟨x, y, bit⟩, left, right⟩ := r
      obtain ⟨hswitch, ⟨-, hread⟩, -⟩ := hpre
      rw [hgiven] at hread
      have hbit : (wordOf e bit).getLsbD 0 = b := by
        have h : wordOf e bit = BitVec.ofBool b := (congrArg (fun m => m.2.2) hread).trans
          (LawfulWires.read_constant (α := Value 1) e (BitVec.ofBool b))
        rw [h]
        cases b <;> rfl
      have hs : (wordsOf e left, wordsOf e right) =
          if (wordOf e bit).getLsbD 0 then (wordsOf e items[j], wordsOf e items[i])
          else (wordsOf e items[i], wordsOf e items[j]) := hswitch
      rw [hbit] at hs
      rw [hout, Network.apply, itemWords_set, itemWords_set]
      refine congrArg _ (Vector.ext fun l hl => ?_)
      simp only [List.headD_cons]
      cases b <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj hs
      · simp only [h₁, h₂, Vector.getElem_set, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i h; subst h; exact (getElem_itemWords e items j.val j.isLt).symm
        · split
          · rename_i h; subst h; exact (getElem_itemWords e items i.val i.isLt).symm
          · rfl
      · simp only [h₁, h₂, Vector.getElem_set, ↓reduceIte, Fin.getElem_fin, getElem_itemWords]

end Gadgets
