/-!
# List facts

Facts about lists the proofs use that Lean's core library does not have: lists related element
by element (`Forall₂`), what a successful `mapM` in `Option` gives, finding an entry among
distinct ones, and reading through a prefix.
-/

namespace Arithmetization

/-- `R` relates the lists element by element. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  /-- The empty lists are related. -/
  | nil : Forall₂ R [] []
  /-- Two lists are related if their heads are and their tails are. -/
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → Forall₂ R l l' →
      Forall₂ R (a :: l) (b :: l')

theorem Forall₂.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → Forall₂ S l l'
  | _, _, .nil => .nil
  | _, _, .cons hab rest => .cons (h _ _ hab) (rest.imp h)

theorem Forall₂.getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → ∀ k (h₁ : k < l.length) (h₂ : k < l'.length),
      R l[k] l'[k]
  | _, _, .nil, _, h₁, _ => absurd h₁ (by simp)
  | _, _, .cons hab rest, 0, _, _ => hab
  | _, _, .cons _ rest, k + 1, h₁, h₂ =>
    rest.getElem k (by simpa using h₁) (by simpa using h₂)

theorem forall₂_of_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.length = l'.length →
      (∀ k (h₁ : k < l.length) (h₂ : k < l'.length), R l[k] l'[k]) → Forall₂ R l l'
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | _ :: _, _ :: _, h, hR =>
    .cons (hR 0 (by simp) (by simp)) (forall₂_of_getElem (by simpa using h)
      fun k h₁ h₂ => hR (k + 1) (by simpa using h₁) (by simpa using h₂))

/-- Lists related element by element, split after a first part of equal lengths. -/
theorem Forall₂.split {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {l₁' l₂' : List β}, l₁.length = l₁'.length →
      Forall₂ R (l₁ ++ l₂) (l₁' ++ l₂') → Forall₂ R l₁ l₁' ∧ Forall₂ R l₂ l₂'
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | [], _, _ :: _, _, hl, _ => absurd hl (by simp)
  | _ :: _, _, [], _, hl, _ => absurd hl (by simp)
  | _ :: _, _, _ :: _, _, hl, .cons hab rest =>
    let ⟨h₁, h₂⟩ := rest.split (by simpa using hl); ⟨.cons hab h₁, h₂⟩

theorem forall₂_of_mapM_eq_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by simp at h; subst h; exact .nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h; subst h
        exact .cons ha (forall₂_of_mapM_eq_some hl)

theorem exists_of_forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → ∀ {a}, a ∈ l → ∃ b ∈ l', R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := exists_of_forall₂_mem rest h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- Lists related element by element, appended. -/
theorem Forall₂.append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {m₁ : List α} {m₂ : List β}, Forall₂ R l₁ l₂ →
      Forall₂ R m₁ m₂ → Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab rest, h => .cons hab (Forall₂.append rest h)

/-- Lists related element by element, with a fact of every left element. -/
theorem forall₂_and_mem {α β : Type} {R : α → β → Prop} {Q : α → Prop} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → (∀ a ∈ l, Q a) →
      Forall₂ (fun a b => R a b ∧ Q a) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons hab rest, h =>
    .cons ⟨hab, h _ List.mem_cons_self⟩
      (forall₂_and_mem rest fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- `exists_of_forall₂_mem`, from the right. -/
theorem exists_of_forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → ∀ {b}, b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := exists_of_forall₂_mem_right rest h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- The index of an entry of a list without repeats. -/
theorem findIdx?_of_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) {k : Nat}
    (hk : k < l.length) : l.findIdx? (· == l[k]) = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, by simp, fun j hj => ?_⟩
  simp only [beq_iff_eq]
  intro he
  have := (hnd.getElem_inj (hi := Nat.lt_trans hj hk) (hj := hk)).mp he
  omega

/-- The entry of a list whose key `f` is that of entry `i`, the keys being distinct. -/
theorem find?_of_nodup {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ (i : Nat) (h : i < l.length),
      l.find? (f · == f l[i]) = some l[i]
  | [], _, _, h => absurd h (by simp)
  | x :: xs, hnd, i, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp
    | succ i =>
      have hne : ¬ (f x == f (x :: xs)[i + 1]) = true := by
        simp only [List.getElem_cons_succ, beq_iff_eq]
        intro he
        exact hnd.1 (he ▸ List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
      have ih := find?_of_nodup f xs hnd.2 i (by simpa using h)
      simp only [List.getElem_cons_succ] at hne ih ⊢
      simp only [List.find?_cons, Bool.not_eq_true] at hne ⊢
      rw [hne]; exact ih

/-- The first of a range that `f` finds something at. -/
theorem findSome?_range_of {β : Type} {f : Nat → Option β} {n k : Nat} {x : β} (hk : k < n)
    (hx : f k = some x) (hnone : ∀ j < k, f j = none) : (List.range n).findSome? f = some x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append]
    by_cases hkn : k < n
    · rw [ih hkn]; rfl
    · have : k = n := by omega
      subst this
      have : (List.range k).findSome? f = none := by
        rw [List.findSome?_eq_none_iff]
        intro j hj; exact hnone j (List.mem_range.mp hj)
      rw [this]; simp [hx]

theorem map_eq_of_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → l.map f = l'.map g
  | _, _, .nil => rfl
  | _, _, .cons hab rest => by simp [hfg _ _ hab, map_eq_of_forall₂ hfg rest]

theorem Forall₂.compose {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, Forall₂ R l₁ l₂ → Forall₂ S l₂ l₃ →
      Forall₂ (fun a c => ∃ b, R a b ∧ S b c) l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hab rest, .cons hbc rest' => .cons ⟨_, hab, hbc⟩ (rest.compose rest')

theorem getElem?_of_prefix {α : Type} {l l' : List α} (h : l <+: l') {i : Nat} {x : α}
    (hx : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.lt_or_ge i l.length with hlt | hge
  · rw [List.getElem?_append_left hlt, hx]
  · rw [List.getElem?_eq_none hge] at hx; contradiction

end Arithmetization
