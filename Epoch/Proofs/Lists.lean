/-!
# List facts

Facts about lists the proofs use that Lean's core library does not have: lists related element
by element (`Forall₂`), what a successful `mapM` in `Option` gives, and reading through a
prefix.
-/

namespace Arithmetization

/-- `R` relates the lists element by element. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → Forall₂ R l l' →
      Forall₂ R (a :: l) (b :: l')

theorem Forall₂.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → Forall₂ S l l'
  | _, _, .nil => .nil
  | _, _, .cons hab rest => .cons (h _ _ hab) (rest.imp h)

theorem Forall₂.append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₁' : List β} {l₂ : List α} {l₂' : List β},
      Forall₂ R l₁ l₁' → Forall₂ R l₂ l₂' → Forall₂ R (l₁ ++ l₂) (l₁' ++ l₂')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab rest, h => .cons hab (rest.append h)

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
