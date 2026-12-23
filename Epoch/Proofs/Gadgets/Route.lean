import Epoch.Gadgets.Route
import Epoch.Proofs.Gadgets.Swap
import Epoch.Proofs.Gadgets.Compression

/-!
# What comes out of a switching network is what went in, in some order

`route_spec`: whatever the switches' settings, the routed items are the network applied to
the items with some settings (`Network.apply`), and so they are the items in some order
(`route_perm`), each one of the items (`exists_of_perm`). This holds of every network, and it
is all the soundness of a circuit that routes tagged values needs.
-/

namespace Gadgets

open Arithmetization

/-! ## Networks -/

/-- **A network moves items, and makes none**: whatever the settings, the items it makes are
its items in some order, since each switch exchanges two or leaves them. -/
theorem Network.perm_apply {α : Type} {n : Nat} :
    ∀ (net : Network n) (bits : List Bool) (items : Vector α n),
      (Network.apply net bits items).toList.Perm items.toList
  | [], _, _ => List.Perm.refl _
  | (i, j) :: net, bits, items => by
    rw [Network.apply]
    refine (Network.perm_apply net bits.tail _).trans ?_
    split
    · have : (items.set i items[j]).set j items[i] = items.swap i j := by
        apply Vector.ext; intro k hk
        simp only [Fin.getElem_fin, Vector.getElem_set, Vector.getElem_swap]
        by_cases hi : k = i.val <;> by_cases hj : k = j.val <;>
          simp [hi, hj, show i.val = k ↔ k = i.val from eq_comm,
            show j.val = k ↔ k = j.val from eq_comm] <;>
          exact fun h => by simp only [h]
      rw [this, ← Vector.perm_iff_toList_perm]
      exact Vector.swap_perm i.isLt j.isLt
    · exact List.Perm.refl _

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

/-- A setting's bit, in an environment. -/
abbrev settingOf (env : Env) (bit : Value 1) : Bool := bit.term.eval env 0

/-- **Switches in a frame.** The routed items are what the network makes of the items with the
settings the bits hold. -/
theorem routeItems_spec {n k : Nat} :
    ∀ (net : Network n) (bits : List (Value 1)) (items : Vector (Vector (Value 32) k) n),
      Spec (routeItems net bits items) fun out env =>
        itemWords env out = Network.apply net (bits.map (settingOf env)) (itemWords env items)
  | [], _, items => Spec.pure fun _ => rfl
  | (i, j) :: net, bits, items => by
    rw [routeItems]
    obtain ⟨sw, hsw⟩ : ∃ sw, sw = bits.headD (Value.constant 1 0) := ⟨_, rfl⟩
    rw [← hsw]
    refine Spec.seq (swap_spec sw items[i] items[j]) fun r =>
      (routeItems_spec net bits.tail _).mono fun out env hout hswap => ?_
    obtain ⟨left, right⟩ := r
    dsimp only at hout hswap
    have hhead : (bits.map (settingOf env)).headD false = sw.term.eval env 0 := by
      rw [hsw]
      cases bits with
      | nil => simp [Value.constant, Linear.eval, termsAt]
      | cons _ _ => rfl
    have hleft : wordsOf env left =
        if sw.term.eval env 0 then wordsOf env items[j] else wordsOf env items[i] := by
      apply Vector.ext; intro l hl
      have := (hswap ⟨l, hl⟩).1
      cases hs : sw.term.eval env 0 <;> simpa [hs] using this
    have hright : wordsOf env right =
        if sw.term.eval env 0 then wordsOf env items[i] else wordsOf env items[j] := by
      apply Vector.ext; intro l hl
      have := (hswap ⟨l, hl⟩).2
      cases hs : sw.term.eval env 0 <;> simpa [hs] using this
    rw [hout, Network.apply, itemWords_set, itemWords_set, hhead, hleft, hright,
      List.map_tail]
    refine congrArg _ (Vector.ext fun l hl => ?_)
    cases sw.term.eval env 0
    · simp only [Vector.getElem_set, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h; subst h; exact (getElem_itemWords env items j.val j.isLt).symm
      · split
        · rename_i h; subst h; exact (getElem_itemWords env items i.val i.isLt).symm
        · rfl
    · simp only [Vector.getElem_set, ↓reduceIte, Fin.getElem_fin, getElem_itemWords]

/-- What a network chip means: what the network makes of its items with its settings. -/
def networkWords {n k : Nat} (net : Network n) {m : Nat}
    (inputs : Wires.Meaning (RouteInputs n k m)) : Vector (Vector (BitVec 32) k) n :=
  Network.apply net (inputs.2.toList.map (·.getLsbD 0)) inputs.1

/-- The settings a vector of bits holds. -/
theorem settings_read (env : Env) {m : Nat} (bits : Vector (Value 1) m) :
    (Wires.read env bits : Vector (BitVec 1) m).toList.map (·.getLsbD 0) =
      bits.toList.map (settingOf env) := by
  apply List.ext_getElem
  · simp
  · intro l h₁ h₂
    have hl : l < m := by simpa using h₂
    simp [Wires.read]

/-- **The network chip's program**: its result is what its inputs mean. -/
theorem network_spec {n k : Nat} (net : Network n) (inputs : RouteInputs n k net.length) :
    Spec (routeItems net inputs.2.toList inputs.1) fun out env =>
      Wires.read env out = networkWords net (Wires.read env inputs) :=
  (routeItems_spec net inputs.2.toList inputs.1).mono fun out env h => by
    rw [networkWords, show (Wires.read env inputs).2 = Wires.read env inputs.2 from rfl,
      settings_read]
    exact h

/-- **Routing.** Whatever the switches' settings, the routed items are what the network makes
of the items with some settings. -/
theorem route_spec {n k : Nat} (net : Network n) (items : Vector (Vector (Value 32) k) n) :
    Spec (route net items) fun out env => ∃ bits : List Bool,
      itemWords env out = Network.apply net bits (itemWords env items) := by
  unfold route
  refine Spec.seq (callWhere_spec_args (R := fun i o => o = networkWords net i)
    (network_spec net) "network" _) fun r =>
    (Spec.ofFnM fun t : Fin n => Spec.ofFnM fun u : Fin k => own_spec r.2[t][u]).mono
      fun routed env hown hcall => ?_
  refine ⟨_, Eq.trans ?_ hcall⟩
  refine Vector.ext fun t ht => ?_
  rw [getElem_itemWords]
  refine Eq.trans ?_ (getElem_itemWords env r.2 t ht).symm
  exact Vector.ext fun u hu => by
    rw [Blake3.getElem_wordsOf, Blake3.getElem_wordsOf]
    exact wordOf_congr ((hown ⟨t, ht⟩ ⟨u, hu⟩).2)

/-- **Routing makes no item**: the routed items are the items in some order. -/
theorem route_perm {n k : Nat} (net : Network n) (items : Vector (Vector (Value 32) k) n) :
    Spec (route net items) fun out env =>
      (itemWords env out).toList.Perm (itemWords env items).toList :=
  (route_spec net items).mono fun out env ⟨bits, hout⟩ => by
    rw [hout]
    exact Network.perm_apply net bits _

/-- Of items in some order, each is one of the items. -/
theorem exists_of_perm {n k : Nat} (env : Env) {out items : Vector (Vector (Value 32) k) n}
    (h : (itemWords env out).toList.Perm (itemWords env items).toList) (t : Fin n) :
    ∃ u : Fin n, wordsOf env out[t] = wordsOf env items[u] := by
  have hmem : wordsOf env out[t] ∈ (itemWords env items).toList := by
    rw [← h.mem_iff, Fin.getElem_fin, ← getElem_itemWords env out t.val t.isLt,
      Vector.mem_toList_iff]
    exact Vector.getElem_mem _
  obtain ⟨u, hu, heq⟩ := List.getElem_of_mem hmem
  have hu' : u < n := by simpa using hu
  refine ⟨⟨u, hu'⟩, ?_⟩
  rw [← heq, Vector.getElem_toList]
  exact getElem_itemWords env items u hu'

/-! ## An honest prover can run them -/

/-- **An honest prover can run switches in a frame**, on items and settings in scope. -/
theorem routeItems_honest {n k : Nat} {pre : Env → Prop} :
    ∀ (net : Network n) (bits : List (Value 1)) (items : Vector (Vector (Value 32) k) n)
      {c : Counters}, (∀ b ∈ bits, b.term.Below c) →
      (∀ (i : Nat) (h : i < n), Wires.Below c items[i]) →
      Honest (routeItems net bits items) c pre
        (fun r c' => ∀ (i : Nat) (h : i < n), Wires.Below c' r[i]) fun _ _ => True
  | [], _, items, c, _, hitems => Honest.pure hitems fun _ _ => trivial
  | (i, j) :: net, bits, items, c, hbits, hitems => by
    rw [routeItems]
    have hhead : (bits.headD (Value.constant 1 0)).term.Below c := by
      cases bits with
      | nil => exact below_constant _ _ _
      | cons b _ => exact hbits b List.mem_cons_self
    refine Honest.seq (swap_honest _ items[i] items[j] hhead (hitems i.val i.isLt)
      (hitems j.val j.isLt)) fun r c₁ h₁ hswapped =>
      routeItems_honest net bits.tail _
        (fun b hb => (hbits b (List.mem_of_mem_tail hb)).mono h₁) fun l hl => ?_
    rw [Vector.getElem_set]
    split
    · exact hswapped.2
    · rw [Vector.getElem_set]
      split
      · exact hswapped.1
      · exact (hitems l hl).mono h₁

/-- The private input of a switch set as `b`. -/
def settingBits (b : Bool) : Bits := fun i => (BitVec.ofBool b).getLsbD i

/-- **Routing with given settings.** An honest prover can route items in scope with any
settings, one for each switch: the next of the private inputs. The routed items are what the
network makes of the items with those settings. -/
theorem route_honest {n k : Nat} {pre : Env → Prop} (net : Network n) (bits : List Bool)
    (items : Vector (Vector (Value 32) k) n) {c : Counters} (hlen : bits.length = net.length)
    (hitems : ∀ (i : Nat) (h : i < n), Wires.Below c items[i]) :
    Honest (route net items) c pre (fun r c' => ∀ (i : Nat) (h : i < n), Wires.Below c' r[i])
      (fun r e => itemWords e r = Network.apply net bits (itemWords e items))
      (bits.map settingBits) := by
  unfold route
  -- The settings, as the chip's inputs mean them.
  obtain ⟨held, hheld⟩ : ∃ held : Vector (BitVec 1) net.length,
      held = Vector.ofFn fun l => BitVec.ofBool (bits[l.val]'(by rw [hlen]; exact l.isLt)) :=
    ⟨_, rfl⟩
  obtain ⟨given, hgiven⟩ : ∃ given : RouteInputs n k net.length, given =
    (items, Wires.constant (α := Vector (Value 1) net.length) held) := ⟨_, rfl⟩
  have hbelow : Wires.Below c items := (below_vector items).mpr hitems
  refine Honest.seqSpec (callWhere_honest_given (I := RouteInputs n k net.length)
      (O := Vector (Vector (Value 32) k) n)
      (program := fun inputs => routeItems net inputs.2.toList inputs.1)
      (P := fun _ => True) (R := fun _ _ => True)
      (ps := Wires.bits (α := Vector (Value 1) net.length) held)
      ((routeItems_honest net _ _ (fun b hb => ?_) fun i hi => ?_).mono (fun _ h => h)
        (fun r c' h => (below_vector r).mpr h) fun _ _ _ _ => trivial)
      _ _ given ?_ (fun hpos => ?_) fun _ _ => trivial)
    (callWhere_spec_args (R := fun i o => o = networkWords net i) (network_spec net) "network" _)
    (fun r c₁ h₁ hscope =>
      (((Honest.ofFnM (fun (v : Vector (Value 32) k) c' => Wires.Below c' v)
          (fun _ _ _ hle h => h.mono hle) (Q := fun _ _ _ => True) c₁ fun t c₂ h₂ =>
            (Honest.ofFnM (fun (v : Value 32) c' => v.term.Below c')
              (fun _ _ _ hle h => h.mono hle) (Q := fun _ _ _ => True) c₂ fun u c₃ h₃ =>
                (own_honest r.2[t][u] ?_).mono (fun _ h => h) (fun _ _ h => h.1)
                  fun _ _ _ _ => trivial).mono (fun _ h => h)
              (fun v c' h => below_of_getElem fun u hu => h ⟨u, hu⟩)
              fun _ _ _ _ => trivial).withSpec
        (Spec.ofFnM fun t : Fin n => Spec.ofFnM fun u : Fin k => own_spec r.2[t][u])).mono
        (fun _ h => h) (fun routed c' h i hi => h ⟨i, hi⟩) fun routed e he hown => ?_))
    ?_
  · have := (below_prod _).mp (below_ofVectors (RouteInputs n k net.length))
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hb
    simpa using below_getElem this.2 l (by simpa using hl)
  · have := (below_prod _).mp (below_ofVectors (RouteInputs n k net.length))
    exact (below_vector _).mp this.1 i hi
  · rw [hgiven]
    exact (below_prod _).mpr ⟨hbelow, below_wiresConstant c _⟩
  · have h := argsGiven_prod (argsGiven_given hpos 0 hbelow)
      (argsGiven_private (α := Vector (Value 1) net.length) c.frames _ held)
    rw [hgiven]
    exact h
  · have := (below_vector _).mp hscope.2 t.val t.isLt
    exact (below_getElem this u.val u.isLt).mono (Counters.le_trans h₂ h₃)
  · obtain ⟨hcall, ⟨-, hread⟩, -⟩ := he
    replace hown := hown.2
    have hset : Wires.read e r.1.2 = held := by
      rw [hgiven] at hread
      exact (congrArg Prod.snd hread).trans
        (LawfulWires.read_constant (α := Vector (Value 1) net.length) e held)
    have hbits : (Wires.read e r.1.2 : Vector (BitVec 1) net.length).toList.map (·.getLsbD 0) =
        bits := by
      rw [hset, hheld]
      apply List.ext_getElem
      · simp [hlen]
      · intro l h₁ h₂
        simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn]
        cases bits[l] <;> rfl
    have hcall' : itemWords e r.2 = Network.apply net bits (itemWords e items) := by
      rw [← hbits]; exact hcall
    rw [← hcall']
    refine Vector.ext fun t ht => ?_
    rw [getElem_itemWords, getElem_itemWords]
    exact Vector.ext fun u hu => by
      rw [Blake3.getElem_wordsOf, Blake3.getElem_wordsOf]
      exact wordOf_congr ((hown ⟨t, ht⟩ ⟨u, hu⟩).2)
  · rw [hheld]
    rw [List.append_nil, List.append_nil]
    simp only [Wires.bits, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [flatten_ofFn_singleton]
    apply List.ext_getElem
    · simp [hlen]
    · intro l h₁ h₂
      simp only [List.getElem_map, List.getElem_ofFn]
      rfl

end Gadgets
