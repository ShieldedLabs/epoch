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

theorem forall₂_cons_iff {α β : Type} {R : α → β → Prop} {a : α} {b : β} {l : List α}
    {l' : List β} : Forall₂ R (a :: l) (b :: l') ↔ R a b ∧ Forall₂ R l l' :=
  ⟨fun | .cons h t => ⟨h, t⟩, fun ⟨h, t⟩ => .cons h t⟩

theorem Forall₂.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [rest.length_eq]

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

theorem forall₂_map_left_iff {α β γ : Type} {R : γ → β → Prop} {f : α → γ} :
    ∀ {l : List α} {l' : List β}, Forall₂ R (l.map f) l' ↔ Forall₂ (fun a b => R (f a) b) l l'
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, _ :: _ => by simp only [List.map_cons, forall₂_cons_iff, forall₂_map_left_iff]

theorem forall₂_map_right_iff {α β γ : Type} {R : α → γ → Prop} {f : β → γ} :
    ∀ {l : List α} {l' : List β}, Forall₂ R l (l'.map f) ↔ Forall₂ (fun a b => R a (f b)) l l'
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, _ :: _ => by simp only [List.map_cons, forall₂_cons_iff, forall₂_map_right_iff]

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
