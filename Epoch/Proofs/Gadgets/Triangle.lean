import Epoch.Gadgets.Route

/-!
# The triangle's settings make whatever is wanted of its items

`Network.apply_triangleSettings`: for items and what is wanted of them, the items in another
order, the triangle with the settings computed for them (`Network.triangleSettings`) makes what
is wanted. This is a fact about the network alone (`Network.apply`), and only completeness uses
it: soundness holds of every network (`Epoch/Proofs/Gadgets/Route.lean`).

The triangle is a row of switches for each position `i` in turn (`Network.triangleRow`). A row
with its settings for an item at or after `i` brings it down to `i` and leaves those before `i`
where they are (`Network.triangleRow_bring`); so row by row the items agree with what is wanted
at one position more (`Network.apply_settingsFrom`).
-/

namespace Gadgets

/-! ## Networks one after another -/

/-- **Two networks one after another**: the second is applied to what the first makes. -/
theorem Network.apply_append {α : Type} {n : Nat} :
    ∀ (net₁ net₂ : Network n) (bits₁ bits₂ : List Bool) (items : Vector α n),
      bits₁.length = net₁.length →
      Network.apply (net₁ ++ net₂) (bits₁ ++ bits₂) items =
        Network.apply net₂ bits₂ (Network.apply net₁ bits₁ items)
  | [], net₂, bits₁, bits₂, items, h => by
    rw [List.length_eq_zero_iff.mp h]
    rfl
  | (i, j) :: net₁, net₂, [], bits₂, items, h => by simp at h
  | (i, j) :: net₁, net₂, b :: bits₁, bits₂, items, h => by
    simp only [List.cons_append, Network.apply, List.headD_cons, List.tail_cons]
    exact Network.apply_append net₁ net₂ bits₁ bits₂ _ (by simpa using h)

/-- **A set switch makes no item and loses none**: what it makes is its items in another
order. -/
theorem Network.swap_perm {α : Type} {n : Nat} (items : Vector α n) (i j : Fin n) :
    ((items.set i items[j]).set j items[i]).toList.Perm items.toList := by
  have h := List.set_set_perm (as := items.toList) (i := i.val) (j := j.val)
    (by simp) (by simp)
  simpa only [Fin.getElem_fin, Vector.toList_set, Vector.getElem_toList] using h

/-! ## A row of the triangle -/

/-- The triangle is its rows, one for each position in turn. -/
theorem Network.triangle_eq_rows (n : Nat) :
    Network.triangle n = (List.range n).flatMap (Network.triangleRow n) := rfl

/-- The last row has no switch. -/
theorem Network.triangleRow_last {n i : Nat} (h : n ≤ i + 1) : Network.triangleRow n i = [] := by
  have : n - 1 - i = 0 := by omega
  simp [Network.triangleRow, this]

/-- A row is the next row, then the switch of its position and the one after. -/
theorem Network.triangleRow_succ {n i : Nat} (h : i + 1 < n) :
    Network.triangleRow n i =
      Network.triangleRow n (i + 1) ++ [(⟨i, by omega⟩, ⟨i + 1, h⟩)] := by
  have hlen : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
  have hc : 0 < n - 1 - (n - 1 - (i + 1)) ∧ n - 1 - (n - 1 - (i + 1)) < n := by omega
  unfold Network.triangleRow
  rw [hlen, List.range_succ, List.filterMap_append]
  refine congrArg _ ?_
  simp only [List.filterMap_cons, List.filterMap_nil, hc, and_self, ↓reduceDIte]
  refine congrArg (fun x => [x]) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · show n - 1 - (n - 1 - (i + 1)) - 1 = i
    omega
  · show n - 1 - (n - 1 - (i + 1)) = i + 1
    omega

theorem Network.triangleRow_length {n : Nat} :
    ∀ (m i : Nat), n - 1 - i = m → (Network.triangleRow n i).length = m
  | 0, i, h => by rw [Network.triangleRow_last (by omega)]; rfl
  | m + 1, i, h => by
    rw [Network.triangleRow_succ (by omega), List.length_append,
      Network.triangleRow_length m (i + 1) (by omega)]
    rfl

theorem Network.rowSettings_length (n i p : Nat) :
    (Network.rowSettings n i p).length = (Network.triangleRow n i).length := by
  rw [Network.triangleRow_length _ i rfl]
  simp [Network.rowSettings]

/-- A row's settings are the next row's, then whether the position after its own is at most
the item's. -/
theorem Network.rowSettings_succ {n i : Nat} (h : i + 1 < n) (p : Nat) :
    Network.rowSettings n i p = Network.rowSettings n (i + 1) p ++ [decide (i + 1 ≤ p)] := by
  have hlen : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
  have hlast : n - 1 - (n - 1 - (i + 1)) = i + 1 := by omega
  unfold Network.rowSettings
  rw [hlen, List.range_succ, List.map_append, List.map_cons, List.map_nil, hlast]

/-- **A row, with its settings for the item at `p`, brings it down to the row's position**, if
it is at or after it; it leaves the items before its position where they are, and makes of the
items only another order. -/
theorem Network.triangleRow_bring {α : Type} {n : Nat} :
    ∀ (m i : Nat) (hi : i < n), n - 1 - i = m → ∀ (cur : Vector α n) (p : Nat) (hp : p < n),
      (i ≤ p → (Network.apply (Network.triangleRow n i) (Network.rowSettings n i p) cur)[i] =
        cur[p]) ∧
      (∀ (q : Nat) (hq : q < i),
        (Network.apply (Network.triangleRow n i) (Network.rowSettings n i p) cur)[q] = cur[q]) ∧
      (Network.apply (Network.triangleRow n i) (Network.rowSettings n i p) cur).toList.Perm
        cur.toList
  | 0, i, hi, hm, cur, p, hp => by
    rw [Network.triangleRow_last (by omega)]
    refine ⟨fun hip => ?_, fun _ _ => rfl, List.Perm.refl _⟩
    have hpi : p = i := by omega
    subst hpi
    rfl
  | m + 1, i, hi, hm, cur, p, hp => by
    have hi' : i + 1 < n := by omega
    obtain ⟨hat, hlow, hperm⟩ :=
      Network.triangleRow_bring m (i + 1) hi' (by omega) cur p hp
    rw [Network.triangleRow_succ hi', Network.rowSettings_succ hi',
      Network.apply_append _ _ _ _ _ (Network.rowSettings_length n (i + 1) p)]
    by_cases hpi : i + 1 ≤ p
    · simp only [Network.apply, hpi, decide_true, List.headD_cons, ↓reduceIte]
      refine ⟨fun _ => ?_, fun q hq => ?_,
        (Network.swap_perm _ ⟨i, hi⟩ ⟨i + 1, hi'⟩).trans hperm⟩
      · have h₁ : ¬i + 1 = i := by omega
        simp only [Fin.getElem_fin, Vector.getElem_set, h₁, ↓reduceIte]
        exact hat hpi
      · have h₁ : ¬i + 1 = q := by omega
        have h₂ : ¬i = q := by omega
        simp only [Fin.getElem_fin, Vector.getElem_set, h₁, h₂, ↓reduceIte]
        exact hlow q (by omega)
    · simp only [Network.apply, hpi, decide_false, List.headD_cons, Bool.false_eq_true,
        ↓reduceIte]
      refine ⟨fun hip => ?_, fun q hq => hlow q (by omega), hperm⟩
      have hpi' : p = i := by omega
      subst hpi'
      exact hlow p (Nat.lt_succ_self p)

/-! ## The rows in turn -/

/-- **The rows from position `i` on, with their settings, make what is wanted of the items**,
where the items before `i` are already those wanted and the rest are the rest in another
order. -/
theorem Network.apply_settingsFrom {α : Type} [BEq α] [LawfulBEq α] {n : Nat} :
    ∀ (m i : Nat) (_ : i + m = n) (cur tgt : Vector α n),
      (∀ (q : Nat) (hq : q < i), cur[q]'(by omega) = tgt[q]'(by omega)) →
      (cur.toList.drop i).Perm (tgt.toList.drop i) →
      (Network.settingsFrom tgt m i cur).length =
          ((List.range' i m).flatMap (Network.triangleRow n)).length ∧
        Network.apply ((List.range' i m).flatMap (Network.triangleRow n))
          (Network.settingsFrom tgt m i cur) cur = tgt
  | 0, i, him, cur, tgt, hlow, _ => by
    refine ⟨rfl, ?_⟩
    show cur = tgt
    exact Vector.ext fun q hq => hlow q (by omega)
  | m + 1, i, him, cur, tgt, hlow, hperm => by
    have hi : i < n := by omega
    simp only [Network.settingsFrom, hi, ↓reduceDIte]
    -- The item wanted at `i` is among those from `i` on.
    have hmem : tgt[i] ∈ cur.toList.drop i := by
      refine hperm.symm.subset ?_
      rw [List.drop_eq_getElem_cons (by simpa using hi), Vector.getElem_toList]
      exact List.mem_cons_self
    have hk := List.idxOf_lt_length_of_mem hmem
    have hkp := List.getElem_idxOf hk
    generalize (cur.toList.drop i).idxOf tgt[i] = k at hk hkp ⊢
    have hk' : i + k < n := by
      have := hk
      rw [List.length_drop, Vector.length_toList] at this
      omega
    rw [List.getElem_drop, Vector.getElem_toList] at hkp
    obtain ⟨hat, hrow, hrperm⟩ :=
      Network.triangleRow_bring (n - 1 - i) i hi rfl cur (i + k) hk'
    have hat := hat (Nat.le_add_right i k)
    have hlen₁ := Network.rowSettings_length n i (i + k)
    generalize Network.rowSettings n i (i + k) = bits₁ at hat hrow hrperm hlen₁ ⊢
    have hlow' : ∀ (q : Nat) (hq : q < i + 1),
        (Network.apply (Network.triangleRow n i) bits₁ cur)[q]'(by omega) =
          tgt[q]'(by omega) := by
      intro q hq
      by_cases hqi : q = i
      · subst hqi
        rw [hat, hkp]
      · rw [hrow q (by omega)]
        exact hlow q (by omega)
    have hperm' : ((Network.apply (Network.triangleRow n i) bits₁ cur).toList.drop (i + 1)).Perm
        (tgt.toList.drop (i + 1)) := by
      have htake : (Network.apply (Network.triangleRow n i) bits₁ cur).toList.take i =
          cur.toList.take i := by
        refine List.ext_getElem (by simp) fun q h₁ h₂ => ?_
        have hq : q < i := by
          have := h₁
          rw [List.length_take] at this
          omega
        rw [List.getElem_take, List.getElem_take, Vector.getElem_toList, Vector.getElem_toList]
        exact hrow q hq
      have h₁ : ((Network.apply (Network.triangleRow n i) bits₁ cur).toList.drop i).Perm
          (cur.toList.drop i) := by
        have := hrperm
        rw [← List.take_append_drop i (Network.apply (Network.triangleRow n i) bits₁ cur).toList,
          ← List.take_append_drop i cur.toList, htake] at this
        exact (List.perm_append_left_iff _).mp this
      have h₂ := h₁.trans hperm
      rw [List.drop_eq_getElem_cons (by simpa using hi),
        List.drop_eq_getElem_cons (l := tgt.toList) (by simpa using hi),
        Vector.getElem_toList, Vector.getElem_toList, hlow' i (Nat.lt_succ_self i)] at h₂
      exact h₂.cons_inv
    obtain ⟨hlen₂, happly⟩ :=
      Network.apply_settingsFrom m (i + 1) (by omega) _ tgt hlow' hperm'
    refine ⟨?_, ?_⟩
    · rw [List.range'_succ, List.flatMap_cons, List.length_append, List.length_append, hlen₁,
        hlen₂]
    · rw [List.range'_succ, List.flatMap_cons, Network.apply_append _ _ _ _ _ hlen₁]
      exact happly

/-- **The triangle, with its settings, makes what is wanted of its items**, where that is the
items in another order. -/
theorem Network.apply_triangleSettings {α : Type} [BEq α] [LawfulBEq α] {n : Nat}
    (cur tgt : Vector α n) (h : cur.toList.Perm tgt.toList) :
    (Network.triangleSettings cur tgt).length = (Network.triangle n).length ∧
      Network.apply (Network.triangle n) (Network.triangleSettings cur tgt) cur = tgt := by
  rw [Network.triangle_eq_rows, List.range_eq_range']
  exact Network.apply_settingsFrom n 0 (Nat.zero_add n) cur tgt
    (fun q hq => absurd hq (Nat.not_lt_zero q)) (by simpa using h)

end Gadgets
