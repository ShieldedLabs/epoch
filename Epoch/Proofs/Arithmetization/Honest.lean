import Epoch.Proofs.Arithmetization.Flatten
import Epoch.Arithmetization.Witness

/-!
# What an honest prover commits

A program is complete when witness generation fills in its committed vectors so that its log
holds. `Honest prog c pre scope post ps` says so: from any environment in which `pre` holds,
witness generation (`Entry.fillAll`), on the private inputs `ps`, gives the vectors the program
commits from counters `c` values with which the program's log holds and `post` holds of its
result. The environment is extended, never changed: the values of the
vectors committed before `c` stay as they are, so what was shown of them stays shown.

The rules follow the program, as those of `Spec` do (`Honest.seq`), and a chip's rule carries to
every call of it (`call_honest`). What a step's result means comes from the step's specification
(`Honest.seqSpec`): a later step may assume it.

A value must read only vectors committed before it is used, since the prover computes vectors in
the order the program commits them: `Term.Below` says so, and each rule that reads a value asks
for it.
-/

namespace Arithmetization

/-! ## Scope -/

instance : LE Counters := ⟨fun a b => a.committed ≤ b.committed ∧ a.frames ≤ b.frames⟩

theorem Counters.le_refl (c : Counters) : c ≤ c := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Counters.le_trans {a b c : Counters} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩

/-- Variable `v` is one a program at counters `c` already has: one of its own committed vectors
so far, or a vector of a chip it has called. -/
def Var.Below (c : Counters) : Var → Prop
  | .vec frame id => (frame = 0 ∧ id < c.committed) ∨ (0 < frame ∧ frame < c.frames)

theorem Var.Below.mono {c c' : Counters} {v : Var} (h : v.Below c) (hle : c ≤ c') :
    v.Below c' := by
  cases v with
  | vec frame id =>
    rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact .inl ⟨h₀, Nat.lt_of_lt_of_le h₁ hle.1⟩
    · exact .inr ⟨h₀, Nat.lt_of_lt_of_le h₁ hle.2⟩

/-- The program's own vector `id` is one it has when it has committed more than `id`. -/
theorem Var.below_own {c : Counters} {id : Nat} (h : id < c.committed) : (Var.vec 0 id).Below c :=
  Or.inl ⟨rfl, h⟩

/-- A variable of a chip called at frame `k`, as the caller sees it, is one the caller has after
the call. -/
theorem Var.Below.shift {cT c' : Counters} {v : Var} (h : v.Below cT) {k : Nat} (hk : 0 < k)
    (hT : 0 < cT.frames) (hc' : k + cT.frames ≤ c'.frames) : (v.shift k).Below c' := by
  cases v with
  | vec frame id =>
    show _ ∨ (0 < k + frame ∧ k + frame < c'.frames)
    refine .inr ⟨by omega, ?_⟩
    rcases h with ⟨h₀, -⟩ | ⟨-, h₁⟩ <;> omega

/-- Term `t` reads only variables a program at counters `c` already has. -/
def Term.Below (c : Counters) (t : Term) : Prop := ∀ p ∈ t.terms, p.source.Below c

theorem Term.Below.mono {c c' : Counters} {t : Term} (h : t.Below c) (hle : c ≤ c') :
    t.Below c' := fun p hp => (h p hp).mono hle

theorem Term.Below.shift {cT c' : Counters} {t : Term} (h : t.Below cT) {k : Nat} (hk : 0 < k)
    (hT : 0 < cT.frames) (hc' : k + cT.frames ≤ c'.frames) : (t.shift k).Below c' := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h q hq).shift hk hT hc'

/-- The values `a` read only variables a program at counters `c` already has. -/
def Wires.Below {α : Type} [Wires α] (c : Counters) (a : α) : Prop :=
  ∀ t ∈ Wires.terms a, t.Below c

theorem Wires.Below.mono {α : Type} [Wires α] {c c' : Counters} {a : α} (h : Wires.Below c a)
    (hle : c ≤ c') : Wires.Below c' a := fun t ht => (h t ht).mono hle

@[simp] theorem below_value {c : Counters} {w : Nat} (v : Value w) :
    Wires.Below c v ↔ v.term.Below c := by
  simp [Wires.Below, Wires.terms]

@[simp] theorem below_unit {c : Counters} (u : Unit) : Wires.Below c u := fun _ h => by cases h

@[simp] theorem below_prod {α β : Type} [Wires α] [Wires β] {c : Counters} (p : α × β) :
    Wires.Below c p ↔ Wires.Below c p.1 ∧ Wires.Below c p.2 := by
  simp only [Wires.Below, Wires.terms, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (.inl ht), fun t ht => h t (.inr ht)⟩,
    fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

theorem below_vector {α : Type} [Wires α] {c : Counters} {n : Nat} (v : Vector α n) :
    Wires.Below c v ↔ ∀ (i : Nat) (h : i < n), Wires.Below c v[i] := by
  simp only [Wires.Below, Wires.terms, List.mem_flatMap]
  constructor
  · exact fun h i hi t ht => h t ⟨v[i], by simp, ht⟩
  · rintro h t ⟨x, hx, ht⟩
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hx)
    exact h i hi t ht

/-! ## Values in scope -/

theorem below_constant (c : Counters) (w n : Nat) : (Value.constant w n).term.Below c :=
  fun _ h => by cases h

theorem below_whole {c : Counters} {v : Var} (h : v.Below c) (w : Nat) :
    (Value.whole w v).term.Below c := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h

/-- A circuit's public words are in scope from its start. -/
theorem publics_below {n : Nat} (j : Nat) (hj : j < n) :
    ((publicValues n)[j]).term.Below (Circuit.start n) := by
  rw [publicValues_getElem hj]
  exact below_whole (Var.below_own hj) 64

theorem below_xor {c : Counters} {w : Nat} {a b : Value w} (ha : a.term.Below c)
    (hb : b.term.Below c) : (a.xor b).term.Below c := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem below_slice {c : Counters} {w : Nat} {v : Value w} (h : v.term.Below c)
    (low width : Nat) : (v.slice low width).term.Below c := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
  simp only [Placement.slice] at hq
  split at hq
  · cases hq; exact h p hp
  · cases hq

theorem below_raise {c : Counters} {w : Nat} {v : Value w} (h : v.term.Below c)
    (offset w' : Nat) : (v.raise offset w').term.Below c := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact h p hp

theorem below_place {c : Counters} {w : Nat} {v : Value w} (h : v.term.Below c)
    (low width offset w' : Nat) : (v.place low width offset w').term.Below c :=
  below_raise (below_slice h low width) offset w'

theorem below_rotateRight {c : Counters} {w : Nat} {v : Value w} (h : v.term.Below c) (n : Nat) :
    (v.rotateRight n).term.Below c :=
  below_xor (below_place h _ _ _ _) (below_place h _ _ _ _)

theorem below_shiftLeft {c : Counters} {w : Nat} {v : Value w} (h : v.term.Below c) (n : Nat) :
    (v.shiftLeft n).term.Below c :=
  below_place h _ _ _ _

theorem below_broadcast {c : Counters} {bit : Value 1} (h : bit.term.Below c) (w : Nat) :
    (bit.broadcast w).term.Below c := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  split at hq
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq; exact h p hp
  · cases hq

theorem below_getElem {c : Counters} {w n : Nat} {v : Vector (Value w) n} (h : Wires.Below c v)
    (i : Nat) (hi : i < n) : v[i].term.Below c :=
  (below_value _).mp ((below_vector v).mp h i hi)

/-- `scope` proves that a value is in scope. It follows the value's shape through the
operations that commit nothing, down to constants, public inputs and values a hypothesis puts in
scope, and follows the hypotheses `c ≤ c'` back from the current counters to where one applies. -/
syntax "scope" : tactic

/-- `scope_le` proves `c ≤ c'` from the hypotheses of that form, back from `c'`. -/
syntax "scope_le" : tactic

macro_rules
  | `(tactic| scope_le) => `(tactic| first
    | exact Counters.le_refl _
    | assumption
    | (refine Counters.le_trans ?_ (by assumption); scope_le)
    | fail "scope: a hypothesis puts this value in scope, but not at counters before these")

/-- `scope_hyp` finds a hypothesis that a value is in scope at some counters. -/
syntax "scope_hyp" : tactic

macro_rules
  | `(tactic| scope_hyp) => `(tactic| first
    | assumption
    | exact And.left (by assumption)
    | exact And.right (by assumption))

macro_rules
  | `(tactic| scope) => `(tactic| first
    | (refine Term.Below.mono (by scope_hyp) ?_; scope_le)
    | (refine Wires.Below.mono (by scope_hyp) ?_; scope_le)
    | exact below_constant _ _ _
    | (apply below_xor <;> scope)
    | (apply below_slice; scope)
    | (apply below_raise; scope)
    | (apply below_place; scope)
    | (apply below_rotateRight; scope)
    | (apply below_shiftLeft; scope)
    | (apply below_broadcast; scope)
    | (refine below_getElem ?_ _ _; scope)
    | fail "scope: no hypothesis puts this value, or the values it is made of, in scope")

/-! ## Environments that agree -/

/-- `env` and `env'` give the same bits to every variable a program at counters `c` has. -/
def Env.Agree (c : Counters) (env env' : Env) : Prop := ∀ v, v.Below c → env v = env' v

theorem Env.Agree.refl (c : Counters) (env : Env) : Env.Agree c env env := fun _ _ => rfl

theorem Env.Agree.trans {c : Counters} {e₁ e₂ e₃ : Env} (h₁ : Env.Agree c e₁ e₂)
    (h₂ : Env.Agree c e₂ e₃) : Env.Agree c e₁ e₃ := fun v hv => (h₁ v hv).trans (h₂ v hv)

theorem Env.Agree.mono {c c' : Counters} {e₁ e₂ : Env} (h : Env.Agree c' e₁ e₂) (hle : c ≤ c') :
    Env.Agree c e₁ e₂ := fun v hv => h v (hv.mono hle)

theorem eval_agree {c : Counters} {env env' : Env} (h : Env.Agree c env env') {t : Term}
    (ht : t.Below c) : t.eval env = t.eval env' := by
  funext row
  simp only [Linear.eval]
  congr 1
  exact termsAt_congr (fun p hp => h _ (ht p hp)) row

theorem wordOf_agree {c : Counters} {env env' : Env} (h : Env.Agree c env env') {w : Nat}
    {v : Value w} (hv : v.term.Below c) : wordOf env v = wordOf env' v := by
  simp only [wordOf, eval_agree h hv]

theorem read_agree {α : Type} [Wires α] [LawfulWires α] {c : Counters} {env env' : Env}
    (h : Env.Agree c env env') {a : α} (ha : Wires.Below c a) :
    Wires.read env a = Wires.read env' a :=
  LawfulWires.read_congr env env' a fun t ht => eval_agree h (ha t ht)

/-- Every variable a program at counters `c` does not have yet is zero. -/
def Env.Fresh (c : Counters) (env : Env) : Prop := ∀ v, ¬ v.Below c → ∀ i, env v i = false

/-- Every bit that is set in `env'` and not in `env` is one `log` declares. -/
def Bounded (env env' : Env) (log : List Entry) : Prop :=
  ∀ frame id i, env' (.vec frame id) i = true →
    env (.vec frame id) i = true ∨ Entry.Declared 0 log frame id i

/-- `P` holds in every environment that agrees with `env` on what a program at `c` has. -/
def Env.Stable (c : Counters) (P : Env → Prop) (env : Env) : Prop :=
  ∀ e, Env.Agree c env e → P e

/-! ## The judgment -/

/-- **An honest prover can run `prog` from counters `c`, on the private inputs `ps`.** The
counters only grow, the result is in `scope` after it, and from every environment where `pre`
holds, witness generation (`Entry.fillAll`) takes exactly `ps` of the private inputs and fills
the vectors the program commits, and no others, so that the program's log holds and `post`
holds of its result, and go on holding however later vectors are filled. -/
def Honest {α : Type} (prog : CircuitM α) (c : Counters) (pre : Env → Prop)
    (scope : α → Counters → Prop) (post : α → Env → Prop) (ps : List Bits := []) : Prop :=
  0 < c.frames →
    c ≤ (prog.run c).2.1 ∧ scope (prog.run c).1 (prog.run c).2.1 ∧
      ∀ env rest, Env.Fresh c env → Env.Stable c pre env →
        ∃ env' : Env, Entry.fillAll env (ps ++ rest) (prog.run c).2.2 = (env', rest) ∧
          Env.Agree c env env' ∧ Env.Fresh (prog.run c).2.1 env' ∧
          Bounded env env' (prog.run c).2.2 ∧
          Env.Stable (prog.run c).2.1
            (fun e => Entry.HoldsAll e (prog.run c).2.2 ∧ post (prog.run c).1 e) env'

theorem fillAll_append (env : Env) (ps : List Bits) : ∀ l₁ l₂ : List Entry,
    Entry.fillAll env ps (l₁ ++ l₂) =
      Entry.fillAll (Entry.fillAll env ps l₁).1 (Entry.fillAll env ps l₁).2 l₂
  | [], _ => rfl
  | e :: es, l₂ => by
    simp only [List.cons_append, Entry.fillAll]
    exact fillAll_append _ _ es l₂

/-- A program that commits nothing is honest where its log holds. -/
theorem Honest.static {α : Type} {prog : CircuitM α} {c : Counters} {pre : Env → Prop}
    {S : α → Counters → Prop} {Q : α → Env → Prop} (hc : (prog.run c).2.1 = c)
    (hs : S (prog.run c).1 c)
    (hfill : ∀ env ps, Entry.fillAll env ps (prog.run c).2.2 = (env, ps))
    (h : ∀ e, pre e → Entry.HoldsAll e (prog.run c).2.2 ∧ Q (prog.run c).1 e) :
    Honest prog c pre S Q := by
  intro _
  rw [hc]
  exact ⟨Counters.le_refl c, hs, fun env rest hfresh hpre =>
    ⟨env, hfill env _, Env.Agree.refl c env, hfresh, fun _ _ _ h => .inl h,
      fun e he => h e (hpre e he)⟩⟩

theorem Honest.pure {α : Type} {a : α} {c : Counters} {pre : Env → Prop}
    {S : α → Counters → Prop} {Q : α → Env → Prop} (hs : S a c) (hp : ∀ e, pre e → Q a e) :
    Honest (Pure.pure a) c pre S Q :=
  Honest.static rfl hs (fun _ _ => rfl) fun e he => ⟨by simp, hp e he⟩

/-- **One step**: `m`, then `f` of its result, which may assume what `m`'s specification shows of
the result, what `m` leaves true, and what was true before. -/
theorem Honest.seqSpec {α β : Type} {m : CircuitM α} {f : α → CircuitM β} {c : Counters}
    {pre : Env → Prop} {S : α → Counters → Prop} {Q φ : α → Env → Prop}
    {S' : β → Counters → Prop} {R : β → Env → Prop}
    {ps₁ ps₂ ps : List Bits}
    (hm : Honest m c pre S Q ps₁) (hs : Spec m φ)
    (hf : ∀ a c₁, c ≤ c₁ → S a c₁ →
      Honest (f a) c₁ (fun e => φ a e ∧ Q a e ∧ pre e) S' R ps₂)
    (hps : ps = ps₁ ++ ps₂ := by rfl) :
    Honest (m >>= f) c pre S' R ps := by
  intro hc
  subst hps
  obtain ⟨hle, hS, hfill⟩ := hm hc
  obtain ⟨hle', hS', hfill'⟩ := hf _ _ hle hS (Nat.lt_of_lt_of_le hc hle.2)
  simp only [run_bind]
  refine ⟨Counters.le_trans hle hle', hS', fun env rest hfresh hpre => ?_⟩
  obtain ⟨env₁, hrun₁, hag₁, hfresh₁, hb₁, hst₁⟩ := hfill env (ps₂ ++ rest) hfresh hpre
  obtain ⟨env₂, hrun₂, hag₂, hfresh₂, hb₂, hst₂⟩ := hfill' env₁ rest hfresh₁ fun e he =>
    ⟨hs c e (hst₁ e he).1, (hst₁ e he).2, hpre e (hag₁.trans (he.mono hle))⟩
  refine ⟨env₂, by rw [fillAll_append, List.append_assoc, hrun₁, hrun₂],
    hag₁.trans (hag₂.mono hle), hfresh₂, ?_, fun e he => ?_⟩
  · intro frame id i h
    rcases hb₂ frame id i h with h | h
    · rcases hb₁ frame id i h with h | h
      · exact .inl h
      · exact .inr (h.append_left _)
    · exact .inr (h.append_right _)
  · have h₁ := hst₁ e (hag₂.trans (he.mono hle'))
    have h₂ := hst₂ e he
    exact ⟨(holdsAll_append e _ _).mpr ⟨h₁.1, h₂.1⟩, h₂.2⟩

/-- A weaker judgment: a stronger condition before, and less after. -/
theorem Honest.mono {α : Type} {prog : CircuitM α} {c : Counters} {pre pre' : Env → Prop}
    {S S' : α → Counters → Prop} {Q Q' : α → Env → Prop} {ps : List Bits}
    (h : Honest prog c pre S Q ps)
    (hpre : ∀ e, pre' e → pre e) (hS : ∀ a c', S a c' → S' a c')
    (hQ : ∀ a e, pre' e → Q a e → Q' a e) : Honest prog c pre' S' Q' ps := by
  intro hc
  obtain ⟨hle, hs, hfill⟩ := h hc
  refine ⟨hle, hS _ _ hs, fun env rest hfresh hp => ?_⟩
  obtain ⟨env', hrun, hag, hfresh', hb, hst⟩ := hfill env rest hfresh fun e he => hpre e (hp e he)
  exact ⟨env', hrun, hag, hfresh', hb, fun e he =>
    ⟨(hst e he).1, hQ _ e (hp e (hag.trans (he.mono hle))) (hst e he).2⟩⟩

/-- What a program's specification shows of its result holds after an honest run of it. -/
theorem Honest.withSpec {α : Type} {prog : CircuitM α} {c : Counters} {pre : Env → Prop}
    {S : α → Counters → Prop} {Q φ : α → Env → Prop} {ps : List Bits}
    (h : Honest prog c pre S Q ps) (hs : Spec prog φ) :
    Honest prog c pre S (fun r e => Q r e ∧ φ r e) ps := by
  intro hc
  obtain ⟨hle, hS, hfill⟩ := h hc
  refine ⟨hle, hS, fun env rest hfresh hp => ?_⟩
  obtain ⟨env', hrun, hag, hfresh', hb, hst⟩ := hfill env rest hfresh hp
  exact ⟨env', hrun, hag, hfresh', hb, fun e he =>
    ⟨(hst e he).1, (hst e he).2, hs c e (hst e he).1⟩⟩

/-- **One step**, with no use of the first program's specification. -/
theorem Honest.seq {α β : Type} {m : CircuitM α} {f : α → CircuitM β} {c : Counters}
    {pre : Env → Prop} {S : α → Counters → Prop} {Q : α → Env → Prop}
    {S' : β → Counters → Prop} {R : β → Env → Prop} {ps₁ ps₂ ps : List Bits}
    (hm : Honest m c pre S Q ps₁)
    (hf : ∀ a c₁, c ≤ c₁ → S a c₁ → Honest (f a) c₁ (fun e => Q a e ∧ pre e) S' R ps₂)
    (hps : ps = ps₁ ++ ps₂ := by rfl) :
    Honest (m >>= f) c pre S' R ps :=
  Honest.seqSpec hm (Spec.true m) (fun a c₁ hle hS =>
    (hf a c₁ hle hS).mono (fun _ h => h.2) (fun _ _ h => h) (fun _ _ _ h => h)) hps

/-- A program run over a list, from an initial result: honest if each step is, with `inv` of
the result kept. -/
theorem Honest.foldlM {β γ : Type} {f : β → γ → CircuitM β} {pre : Env → Prop}
    (inv : β → Counters → Prop) :
    ∀ (xs : List γ) (init : β) (c : Counters), inv init c →
      (∀ b x c₁, x ∈ xs → c ≤ c₁ → inv b c₁ →
        Honest (f b x) c₁ pre inv fun _ _ => True) →
      Honest (xs.foldlM f init) c pre inv fun _ _ => True
  | [], _, _, hinv, _ => Honest.pure hinv fun _ _ => trivial
  | x :: xs, init, c, hinv, hstep => by
    rw [List.foldlM_cons]
    exact Honest.seq (hstep init x c List.mem_cons_self (Counters.le_refl c) hinv)
      fun acc c₁ hle hacc =>
        (Honest.foldlM inv xs acc c₁ hacc fun b y c₂ hy hle₂ hb =>
          hstep b y c₂ (List.mem_cons_of_mem _ hy) (Counters.le_trans hle hle₂) hb).mono
          (fun _ h => h.2) (fun _ _ h => h) (fun _ _ _ h => h)

/-- A vector of results: honest if each is, with each one's scope, which must last, and what it
leaves true. The private inputs are each one's, in turn. -/
theorem Honest.ofFnM_taking {α : Type} {pre : Env → Prop} (S : α → Counters → Prop)
    (hS : ∀ a c c', c ≤ c' → S a c → S a c') :
    ∀ {n : Nat} {f : Fin n → CircuitM α} {Q : Fin n → α → Env → Prop}
      (ps : Fin n → List Bits) (c : Counters),
      (∀ i c₁, c ≤ c₁ → Honest (f i) c₁ pre S (Q i) (ps i)) →
      Honest (Vector.ofFnM f) c pre (fun r c' => ∀ i : Fin n, S r[i] c')
        (fun r e => ∀ i : Fin n, Q i r[i] e) (List.ofFn ps).flatten
  | 0, _, _, _, _, _ => by
    rw [Vector.ofFnM_zero]
    exact Honest.pure (fun i => i.elim0) fun _ _ i => i.elim0
  | n + 1, f, Q, ps, c, h => by
    rw [Vector.ofFnM_succ]
    refine Honest.seq (Honest.ofFnM_taking S hS (fun i => ps i.castSucc) c
        fun i c₁ hle => h i.castSucc c₁ hle)
      (fun first c₁ hle₁ hfirst =>
        Honest.seq ((h (Fin.last n) c₁ hle₁).mono (fun _ h => h.2) (fun _ _ h => h)
          (fun _ _ _ h => h)) fun last c₂ hle₂ hlast =>
            Honest.pure
              (forall_push (P := fun _ a => S a c₂) (fun j => hS _ _ _ hle₂ (hfirst j)) hlast)
              fun e he => forall_push (P := fun i a => Q i a e) he.2.1 he.1)
      (by rw [List.ofFn_succ_last, List.flatten_append]; simp)

theorem flatten_ofFn_nil (n : Nat) :
    (List.ofFn fun _ : Fin n => ([] : List Bits)).flatten = [] := by
  simp

/-- A vector of results of programs that take no private inputs. -/
theorem Honest.ofFnM {α : Type} {pre : Env → Prop} (S : α → Counters → Prop)
    (hS : ∀ a c c', c ≤ c' → S a c → S a c') {n : Nat} {f : Fin n → CircuitM α}
    {Q : Fin n → α → Env → Prop} (c : Counters)
    (h : ∀ i c₁, c ≤ c₁ → Honest (f i) c₁ pre S (Q i)) :
    Honest (Vector.ofFnM f) c pre (fun r c' => ∀ i : Fin n, S r[i] c')
      fun r e => ∀ i : Fin n, Q i r[i] e :=
  flatten_ofFn_nil n ▸ Honest.ofFnM_taking S hS (fun _ => []) c h

/-- **A chain of steps, keeping an invariant of its state.** Honest if each step is, from any
state in scope `S` of which `J` holds, leaving its output in scope `T`, its state in scope `S`
and `J` of the next state; each step's output keeps what its step leaves true. `J i` is of the
state before step `i`. The private inputs are each step's, in turn. -/
theorem Honest.chainM_inv {σ β : Type} {pre : Env → Prop} (S : σ → Counters → Prop)
    (T : β → Counters → Prop) (hT : ∀ b c c', c ≤ c' → T b c → T b c')
    (J : Nat → σ → Env → Prop) :
    ∀ {n : Nat} {step : Fin n → σ → CircuitM (β × σ)} {Q : Fin n → β → Env → Prop}
      (ps : Fin n → List Bits) (init : σ) (c : Counters), S init c →
      (∀ e, pre e → J 0 init e) →
      (∀ i state c₁, c ≤ c₁ → S state c₁ →
        Honest (step i state) c₁ (fun e => J i.val state e ∧ pre e)
          (fun r c' => T r.1 c' ∧ S r.2 c') (fun r e => Q i r.1 e ∧ J (i.val + 1) r.2 e)
          (ps i)) →
      Honest (Arithmetization.chainM step init) c pre
        (fun r c' => (∀ i : Fin n, T r.1[i] c') ∧ S r.2 c')
        (fun r e => (∀ i : Fin n, Q i r.1[i] e) ∧ J n r.2 e)
        (List.ofFn ps).flatten
  | 0, _, _, _, _, _, hinit, hJ, _ =>
    Honest.pure ⟨fun i => i.elim0, hinit⟩ fun e he => ⟨fun i => i.elim0, hJ e he⟩
  | n + 1, step, Q, ps, init, c, hinit, hJ, h => by
    rw [Arithmetization.chainM]
    refine Honest.seq (Honest.chainM_inv S T hT J (fun i => ps i.castSucc) init c hinit hJ
        fun i state c₁ hle hs => h i.castSucc state c₁ hle hs)
      (fun ⟨outs, state⟩ c₁ hle₁ hfirst =>
        Honest.seq ((h (Fin.last n) state c₁ hle₁ hfirst.2).mono (fun _ h => ⟨h.1.2, h.2⟩)
          (fun _ _ h => h) (fun _ _ _ h => h)) fun ⟨out, last⟩ c₂ hle₂ hlast =>
            Honest.pure
              ⟨forall_push (P := fun _ b => T b c₂) (fun j => hT _ _ _ hle₂ (hfirst.1 j)) hlast.1,
                hlast.2⟩
              fun e ⟨⟨hl, hJ⟩, ⟨hf, _⟩, _⟩ => ⟨forall_push (P := fun i b => Q i b e) hf hl, hJ⟩)
      (by rw [List.ofFn_succ_last, List.flatten_append]; simp)

/-- **A chain of steps**: honest if each step is, from any state in scope `S`, leaving its
output in scope `T` and its state in scope `S`; each step's output keeps what its step leaves
true. The private inputs are each step's, in turn. -/
theorem Honest.chainM {σ β : Type} {pre : Env → Prop} (S : σ → Counters → Prop)
    (T : β → Counters → Prop) (hT : ∀ b c c', c ≤ c' → T b c → T b c')
    {n : Nat} {step : Fin n → σ → CircuitM (β × σ)} {Q : Fin n → β → Env → Prop}
    (ps : Fin n → List Bits) (init : σ) (c : Counters) (hinit : S init c)
    (h : ∀ i state c₁, c ≤ c₁ → S state c₁ →
      Honest (step i state) c₁ pre (fun r c' => T r.1 c' ∧ S r.2 c') (fun r e => Q i r.1 e)
        (ps i)) :
    Honest (Arithmetization.chainM step init) c pre
      (fun r c' => (∀ i : Fin n, T r.1[i] c') ∧ S r.2 c') (fun r e => ∀ i : Fin n, Q i r.1[i] e)
      (List.ofFn ps).flatten :=
  (Honest.chainM_inv S T hT (fun _ _ _ => True) ps init c hinit (fun _ _ => trivial)
    fun i state c₁ hle hs => (h i state c₁ hle hs).mono (fun _ h => h.2) (fun _ _ h => h)
      fun _ _ _ h => ⟨h, trivial⟩).mono (fun _ h => h) (fun _ _ h => h) fun _ _ _ h => h.1

/-! ## Vectors, stores, assertions and rows -/

/-- A new vector of the program's own frame can hold any word: the environment with it set is
the old one on what the program had, and it is fresh after, with the new bits declared. -/
theorem Env.extend {c : Counters} {env : Env} (hfresh : Env.Fresh c env) {w : Nat} (X : BitVec w)
    {log : List Entry} (hdecl : (0, c.committed, w) ∈ Entry.declsAll 0 log) :
    Env.Agree c env (env.set (.vec 0 c.committed) fun i => X.getLsbD i) ∧
      Env.Fresh { c with committed := c.committed + 1 }
        (env.set (.vec 0 c.committed) fun i => X.getLsbD i) ∧
      Bounded env (env.set (.vec 0 c.committed) fun i => X.getLsbD i) log ∧
      ∀ e, Env.Agree { c with committed := c.committed + 1 }
          (env.set (.vec 0 c.committed) fun i => X.getLsbD i) e →
        toWord w (e (.vec 0 c.committed)) = X := by
  refine ⟨fun v hv => ?_, fun v hv i => ?_, fun frame id i h => ?_, fun e he => ?_⟩
  · show env v = if v = .vec 0 c.committed then _ else env v
    split
    · rename_i h
      subst h
      rcases hv with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
    · rfl
  · show (if v = .vec 0 c.committed then _ else env v) i = false
    split
    · rename_i h
      subst h
      exact absurd (Var.below_own (Nat.lt_succ_self _)) hv
    · exact hfresh v (fun h => hv (h.mono ⟨Nat.le_succ _, Nat.le_refl _⟩)) i
  · by_cases hv : Var.vec frame id = .vec 0 c.committed
    · injection hv with h₀ h₁
      subst h₀ h₁
      have h : X.getLsbD i = true := by simpa [Env.set] using h
      exact .inr ⟨w, hdecl, BitVec.lt_of_getLsbD h⟩
    · exact .inl (by simpa [Env.set, hv] using h)
  · rw [← he _ (Var.below_own (Nat.lt_succ_self _))]
    exact (toWord_eq_iff _ _).mpr fun i _ => by simp [Env.set]

/-- **A new committed vector**, holding the word `X` that witness generation computes from
its source (`hsource`), which reads what the program has. -/
theorem commit_honest (w : Nat) (source : Source) (X : Env → BitVec w) {c : Counters}
    {pre : Env → Prop} (hX : ∀ e e', Env.Agree c e e' → X e = X e')
    (hsource : ∀ e, source.computed e w = some (X e)) :
    Honest (commit w source) c pre (fun r c' => r.term.Below c' ∧ r.term.IsOwn = true)
      fun r e => wordOf e r = X e := by
  intro _
  refine ⟨⟨Nat.le_succ _, Nat.le_refl _⟩,
    ⟨below_whole (Var.below_own (Nat.lt_succ_self _)) w, rfl⟩, fun env rest hfresh _ => ?_⟩
  obtain ⟨hag, hfresh', hb, hword⟩ := Env.extend hfresh (X env)
    (log := [.commit c.committed w source]) (by simp [Entry.declsAll, Entry.decls])
  refine ⟨_, ?_, hag, hfresh', hb, fun e he => ⟨?_, ?_⟩⟩
  · show Entry.fillAll env ([] ++ rest) [.commit c.committed w source] = _
    simp only [Entry.fillAll, Entry.fill, hsource env, List.nil_append]
  · show Entry.HoldsAll e [.commit c.committed w source]
    simp [Entry.HoldsAll, Entry.Holds]
  · show wordOf e (Value.whole w (.vec 0 c.committed)) = X e
    rw [wordOf_whole, hword e he]
    exact hX env e (hag.trans (he.mono ⟨Nat.le_succ _, Nat.le_refl _⟩))

/-- **A private input**, holding the word `X`: the next of the private inputs. -/
theorem privateInput_honest (w : Nat) (X : BitVec w) {c : Counters} {pre : Env → Prop} :
    Honest (privateInput w) c pre (fun r c' => r.term.Below c' ∧ r.term.IsOwn = true)
      (fun r e => wordOf e r = X) [fun i => X.getLsbD i] := by
  intro _
  refine ⟨⟨Nat.le_succ _, Nat.le_refl _⟩,
    ⟨below_whole (Var.below_own (Nat.lt_succ_self _)) w, rfl⟩, fun env rest hfresh _ => ?_⟩
  obtain ⟨hag, hfresh', hb, hword⟩ := Env.extend hfresh X
    (log := [.commit c.committed w .free]) (by simp [Entry.declsAll, Entry.decls])
  refine ⟨_, ?_, hag, hfresh', hb, fun e he => ⟨?_, ?_⟩⟩
  · show Entry.fillAll env ([fun i => X.getLsbD i] ++ rest) [.commit c.committed w .free] = _
    have hX : toWord w (fun i => X.getLsbD i) = X := (toWord_eq_iff _ _).mpr fun _ _ => rfl
    simp only [Entry.fillAll, Entry.fill, Source.computed, List.cons_append, List.nil_append,
      List.headD_cons, List.tail_cons, hX]
  · show Entry.HoldsAll e [.commit c.committed w .free]
    simp [Entry.HoldsAll, Entry.Holds]
  · show wordOf e (Value.whole w (.vec 0 c.committed)) = X
    rw [wordOf_whole, hword e he]

/-- **A stored value**, which must be in scope. -/
theorem store_honest {w : Nat} (value : Value w) {c : Counters} {pre : Env → Prop}
    (hv : value.term.Below c) :
    Honest (store value) c pre (fun r c' => r.term.Below c' ∧ r.term.IsOwn = true)
      fun _ _ => True := by
  intro _
  refine ⟨⟨Nat.le_succ _, Nat.le_refl _⟩,
    ⟨below_whole (Var.below_own (Nat.lt_succ_self _)) w, rfl⟩, fun env rest hfresh _ => ?_⟩
  obtain ⟨hag, hfresh', hb, hword⟩ := Env.extend hfresh (wordOf env value)
    (log := [.store c.committed w value.term]) (by simp [Entry.declsAll, Entry.decls])
  refine ⟨_, rfl, hag, hfresh', hb, fun e he => ⟨?_, trivial⟩⟩
  have hage := hag.trans (he.mono ⟨Nat.le_succ _, Nat.le_refl _⟩)
  refine (holdsAll_cons e _ _).mpr ⟨?_, by simp⟩
  simp only [Entry.Holds]
  intro i hi
  have := (toWord_eq_iff _ _).mp (hword e he) i hi
  rw [this, getLsbD_toWord, eval_agree hage hv]
  simp [hi]

/-- `own value`, for a value in scope. -/
theorem own_honest {w : Nat} (value : Value w) {c : Counters} {pre : Env → Prop}
    (hv : value.term.Below c) :
    Honest (own value) c pre (fun r c' => r.term.Below c' ∧ r.term.IsOwn = true)
      fun _ _ => True := by
  unfold own
  split
  · rename_i h; exact Honest.pure ⟨hv, h⟩ fun _ _ => trivial
  · exact store_honest value hv

/-- **An assertion**, of a value that is zero. -/
theorem assertZero_honest {w : Nat} (value : Value w) {c : Counters} {pre : Env → Prop}
    (h : ∀ e, pre e → ∀ i < value.term.width, value.term.eval e i = false) :
    Honest (assertZero value) c pre (fun _ _ => True) fun _ _ => True :=
  Honest.static rfl trivial (fun _ _ => rfl) fun e he =>
    ⟨(holdsAll_cons e _ _).mpr ⟨by simp only [Entry.Holds]; exact h e he, by simp⟩, trivial⟩

/-- **An equality**, of values that hold the same words. -/
theorem assertEqual_honest {w : Nat} (x y : Value w) {c : Counters} {pre : Env → Prop}
    (h : ∀ e, pre e → wordOf e x = wordOf e y) :
    Honest (assertEqual x y) c pre (fun _ _ => True) fun _ _ => True :=
  assertZero_honest (x.xor y) fun e he i hi => by
    rw [(x.xor y).width_eq] at hi
    have := congrArg (·.getLsbD i) (h e he)
    simp only [wordOf, getLsbD_toWord, hi, decide_true, Bool.true_and] at this
    rw [eval_xor, this]
    simp

/-- **A layout request**, which says nothing. -/
theorem align_honest (columns rows : Bool) {c : Counters} {pre : Env → Prop} :
    Honest (align columns rows) c pre (fun _ _ => True) fun _ _ => True :=
  Honest.static rfl trivial (fun _ _ => rfl) fun e _ =>
    ⟨(holdsAll_cons e _ _).mpr ⟨by simp only [Entry.Holds], by simp⟩, trivial⟩

/-- **Rows**, which hold. -/
theorem pushRow_honest {w : Nat} (a b p : Value w) {c : Counters} {pre : Env → Prop}
    (ha : a.term.IsOwn = true) (hb : b.term.IsOwn = true) (hp : p.term.IsOwn = true)
    (h : ∀ e, pre e → ∀ i < w, (a.term.eval e i && b.term.eval e i) = p.term.eval e i) :
    Honest (pushRow a b p) c pre (fun _ _ => True) fun _ _ => True :=
  Honest.static rfl trivial (fun _ _ => rfl) fun e he =>
    ⟨(holdsAll_cons e _ _).mpr ⟨by
      simp only [Entry.Holds, eval_own e ha, eval_own e hb, eval_own e hp]; exact h e he,
      by simp⟩, trivial⟩

/-! ## Gadgets -/

/-- `and x y`, of values in scope. -/
theorem and_honest {w : Nat} (x y : Value w) {c : Counters} {pre : Env → Prop}
    (hx : x.term.Below c) (hy : y.term.Below c) :
    Honest (and x y) c pre (fun r c' => r.term.Below c') fun _ _ => True := by
  unfold and
  refine Honest.seq (own_honest x hx) fun x' c₁ h₁ hx' =>
    Honest.seq (own_honest y (by scope)) fun y' c₂ h₂ hy' =>
      Honest.seq (commit_honest w _ (fun e => wordOf e x' &&& wordOf e y') (fun e e' he => by
          rw [wordOf_agree he (hx'.1.mono h₂), wordOf_agree he hy'.1])
          (fun _ => rfl)) fun p c₃ h₃ hp =>
        Honest.seq (pushRow_honest x' y' p hx'.2 hy'.2 hp.2 fun e he i hi => ?_)
          fun _ c₄ h₄ _ => Honest.pure (by scope) fun _ _ => trivial
  have := congrArg (·.getLsbD i) he.1
  simpa [hi] using this.symm

/-- `assertAndZero x y`, of values in scope no bit of which is set in both. -/
theorem assertAndZero_honest {w : Nat} (x y : Value w) {c : Counters} {pre : Env → Prop}
    (hx : x.term.Below c) (hy : y.term.Below c)
    (h : ∀ e, pre e → wordOf e x &&& wordOf e y = 0) :
    Honest (assertAndZero x y) c pre (fun _ _ => True) fun _ _ => True := by
  unfold assertAndZero
  refine Honest.seqSpec (own_honest x hx) (own_spec x) fun x' c₁ h₁ hx' =>
    Honest.seqSpec (own_honest y (by scope)) (own_spec y) fun y' c₂ h₂ hy' =>
      pushRow_honest x' y' _ hx'.2 hy'.2 (isOwn_constant _ _) fun e he i hi => ?_
  obtain ⟨hy'', -, hx'', -, hp⟩ := he
  have := congrArg (·.getLsbD i) (h e hp)
  rw [hx''.2 i hi, hy''.2 i hi, eval_constant]
  simpa [wordOf, hi] using this

/-- `materialize value`, of a value in scope. -/
theorem materialize_honest {w : Nat} (value : Value w) {c : Counters} {pre : Env → Prop}
    (hv : value.term.Below c) :
    Honest (materialize value) c pre (fun r c' => r.term.Below c') fun _ _ => True := by
  unfold materialize
  refine Honest.seq (own_honest value hv) fun value' c₁ h₁ hv' =>
    Honest.seq (commit_honest w _ (fun e => wordOf e value') (fun e e' he => by
        rw [wordOf_agree he hv'.1]) fun _ => rfl) fun out c₂ h₂ hout =>
      Honest.seq (pushRow_honest _ (out.xor value') _ (isOwn_constant _ _)
          (by simp [hout.2, hv'.2]) (isOwn_constant _ _) fun e he i hi => ?_)
        fun _ c₃ h₃ _ => Honest.pure (by scope) fun _ _ => trivial
  have := congrArg (·.getLsbD i) he.1
  simp only [getLsbD_toWord, hi, decide_true, Bool.true_and] at this
  simp [eval_constant, eval_xor, hi, this]

/-- `wrappingAdd x y`, of values in scope. -/
theorem wrappingAdd_honest {w : Nat} (x y : Value w) (hw : 2 ≤ w) {c : Counters}
    {pre : Env → Prop} (hx : x.term.Below c) (hy : y.term.Below c) :
    Honest (wrappingAdd x y) c pre (fun r c' => r.term.Below c') fun _ _ => True := by
  unfold wrappingAdd
  refine Honest.seq (own_honest x hx) fun x' c₁ h₁ hx' =>
    Honest.seq (own_honest y (by scope)) fun y' c₂ h₂ hy' =>
      Honest.seq (commit_honest w _ (fun e => wordOf e x' + wordOf e y') (fun e e' he => by
          rw [wordOf_agree he (hx'.1.mono h₂), wordOf_agree he hy'.1])
          fun _ => rfl) fun sum c₃ h₃ hsum =>
        Honest.seq (pushRow_honest _ _ _ (isOwn_additionSides hx'.2 hy'.2 hsum.2).1
            (isOwn_additionSides hx'.2 hy'.2 hsum.2).2.1
            (isOwn_additionSides hx'.2 hy'.2 hsum.2).2.2
            fun e he => (additionSides_iff e hw x' y' sum).mpr he.1)
          fun _ c₄ h₄ _ => Honest.pure (hsum.1.mono h₄) fun _ _ => trivial

/-- `wrappingAddXor x y mask`, of values in scope. -/
theorem wrappingAddXor_honest {w : Nat} (x y mask : Value w) (hw : 2 ≤ w) {c : Counters}
    {pre : Env → Prop} (hx : x.term.Below c) (hy : y.term.Below c) (hm : mask.term.Below c) :
    Honest (wrappingAddXor x y mask) c pre
      (fun r c' => r.1.term.Below c' ∧ r.2.term.Below c') fun _ _ => True := by
  unfold wrappingAddXor
  refine Honest.seq (own_honest x hx) fun x' c₁ h₁ hx' =>
    Honest.seq (own_honest y (by scope)) fun y' c₂ h₂ hy' =>
      Honest.seq (own_honest mask (by scope)) fun mask' c₃ h₃ hm' =>
        Honest.seq (commit_honest w _ (fun e => (wordOf e x' + wordOf e y') ^^^ wordOf e mask')
            (fun e e' he => by
              rw [wordOf_agree he (hx'.1.mono (Counters.le_trans h₂ h₃)),
                wordOf_agree he (hy'.1.mono h₃), wordOf_agree he hm'.1])
            fun _ => rfl)
          fun stored c₄ h₄ hstored =>
            Honest.seq (pushRow_honest _ _ _
                (isOwn_additionSides hx'.2 hy'.2
                  (show (stored.xor mask').term.IsOwn = true by simp [hstored.2, hm'.2])).1
                (isOwn_additionSides hx'.2 hy'.2
                  (show (stored.xor mask').term.IsOwn = true by simp [hstored.2, hm'.2])).2.1
                (isOwn_additionSides hx'.2 hy'.2
                  (show (stored.xor mask').term.IsOwn = true by simp [hstored.2, hm'.2])).2.2
                fun e he => (additionSides_iff e hw x' y' (stored.xor mask')).mpr (by
                  rw [wordOf_xor, he.1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]))
              fun _ c₅ h₅ _ =>
                Honest.pure ⟨below_xor (hstored.1.mono h₅) (hm'.1.mono (Counters.le_trans h₄ h₅)),
                  hstored.1.mono h₅⟩ fun _ _ => trivial

/-! ## Calls -/

/-- The inputs of a call are bound when each is its argument, below its width. -/
theorem inputsBound_iff (env : Env) (k : Nat) : ∀ (first : Nat) (ws : List Nat) (ts : List Term),
    ts.length = ws.length →
    (InputsBound env k first ws ts ↔
      ∀ (j : Nat) (hw : j < ws.length) (ht : j < ts.length), ∀ i < ws[j],
        env (.vec k (first + j)) i = ts[j].eval env i)
  | _, [], [], _ => by simp [InputsBound]
  | first, w :: ws, t :: ts, h => by
    simp only [InputsBound, inputsBound_iff env k (first + 1) ws ts (by simpa using h)]
    constructor
    · rintro ⟨h₀, hrest⟩ j hw ht
      cases j with
      | zero => simpa using h₀
      | succ j =>
        have := hrest j (by simpa using hw) (by simpa using ht)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · intro hall
      refine ⟨fun i hi => hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) i hi, fun j hw ht => ?_⟩
      have := hall (j + 1) (by simpa using hw) (by simpa using ht)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem Env.graft_in (env : Env) {k n : Nat} (ε : Env) {frame : Nat}
    (h : k ≤ frame ∧ frame < k + n) (id : Nat) :
    env.graft k n ε (.vec frame id) = ε (.vec (frame - k) id) := by
  simp only [Env.graft, h, and_self, ↓reduceIte]

theorem Env.graft_out (env : Env) {k n : Nat} (ε : Env) {frame : Nat}
    (h : ¬ (k ≤ frame ∧ frame < k + n)) (id : Nat) :
    env.graft k n ε (.vec frame id) = env (.vec frame id) := by
  simp only [Env.graft, h, ↓reduceIte]

/-- A chip's inputs are in scope where its program starts. -/
theorem below_ofVectors (I : Type) [Wires I] [LawfulWires I] :
    Wires.Below (Template.start I) (Wires.ofVectors 0 0 : I) := by
  intro t ht p hp
  obtain ⟨j, hj, e⟩ := LawfulWires.terms_ofVectors (α := I) 0 t ht p hp
  rw [e]
  exact Var.below_own (by simpa [Template.start] using hj)

/-! ## Calls whose arguments may be the chip's inputs -/

theorem Env.bindTo_in (env : Env) {k : Nat} (ws : List Nat) (vals : Nat → Bits) {id : Nat}
    (h : id < ws.length) (i : Nat) :
    env.bindTo k ws vals (.vec k id) i = (decide (i < ws.getD id 0) && vals id i) := by
  simp only [Env.bindTo, h, and_self, ↓reduceIte]

theorem Env.bindTo_out (env : Env) {k : Nat} (ws : List Nat) (vals : Nat → Bits) {frame id : Nat}
    (h : ¬ (frame = k ∧ id < ws.length)) :
    env.bindTo k ws vals (.vec frame id) = env (.vec frame id) := by
  simp only [Env.bindTo, h, ↓reduceIte]

/-- **A call whose arguments may be the chip's inputs.** The prover gives the chip's inputs
the bits `vals`, computed from what the program has. If inputs that hold them are bound to the
arguments, and an honest prover can run the chip's program wherever `P` holds, and `P` holds of
inputs that hold `vals` below their widths and zero above, then it can run the call, leaving the
inputs holding `vals` and `R` between what the inputs and the result mean. -/
private theorem callWhere_honest {I O : Type} [Wires I] [Wires O] [LawfulWires I] [LawfulWires O]
    {program : I → CircuitM O} {P : Wires.Meaning I → Prop}
    {R : Wires.Meaning I → Wires.Meaning O → Prop} {psT : List Bits}
    (h : Honest (program (Wires.ofVectors 0 0)) (Template.start I)
      (fun ε => P (Wires.read ε (Wires.ofVectors 0 0 : I)))
      (fun out cT => Wires.Below cT out)
      (fun out ε => R (Wires.read ε (Wires.ofVectors 0 0 : I)) (Wires.read ε out)) psT)
    (name : String) (args : I → I) (vals : Env → Nat → Bits) {c : Counters} {pre : Env → Prop}
    (psOwn : List Bits)
    (hown : ownInputs c.frames 0 (Wires.widths I)
      (Wires.terms (args (Wires.shift c.frames (Wires.ofVectors 0 0)))) = psOwn.length)
    (hgen : ∀ env tail, Env.Fresh c env → Env.Stable c pre env →
      ∀ j < (Wires.widths I).length, ∀ i < (Wires.widths I).getD j 0,
        inputValue env c.frames (psOwn ++ tail) 0 (Wires.widths I)
          (Wires.terms (args (Wires.shift c.frames (Wires.ofVectors 0 0)))) j i = vals env j i)
    (hvals : ∀ e e', Env.Agree c e e' → vals e = vals e')
    (hbound : ∀ e e', Env.Agree c e e' →
      (∀ j < (Wires.widths I).length, ∀ i < (Wires.widths I).getD j 0,
        e' (.vec c.frames j) i = vals e j i) →
      InputsBound e' c.frames 0 (Wires.widths I)
        (Wires.terms (args (Wires.shift c.frames (Wires.ofVectors 0 0)))))
    (hpre : ∀ e, pre e → ∀ ε : Env,
      (∀ j < (Wires.widths I).length, ∀ i,
        ε (.vec 0 j) i = (decide (i < (Wires.widths I).getD j 0) && vals e j i)) →
      P (Wires.read ε (Wires.ofVectors 0 0 : I))) :
    Honest (callWhere (Template.of name program) args) c pre
      (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => R (Wires.read e r.1) (Wires.read e r.2) ∧
        ∀ j < (Wires.widths I).length, ∀ i < (Wires.widths I).getD j 0,
          e (.vec c.frames j) i = vals e j i) (psOwn ++ psT) := by
  intro hc
  obtain ⟨hleT, hST, hfillT⟩ := h Nat.zero_lt_one
  generalize hrun : (program (Wires.ofVectors 0 0)).run (Template.start I) = run at hleT hST hfillT
  generalize hts : Wires.terms (args (Wires.shift c.frames (Wires.ofVectors 0 0 : I))) = ts
    at hbound hown hgen ⊢
  have hcall : (callWhere (Template.of name program) args).run c =
      ((Wires.shift c.frames (Wires.ofVectors 0 0 : I), Wires.shift c.frames run.1),
        { c with frames := c.frames + run.2.1.frames },
        [.call name (Wires.widths I) run.2.1.frames run.2.2 c.frames ts]) := by
    rw [← hrun, ← hts]; rfl
  rw [hcall]
  have hframes : 0 < run.2.1.frames := Nat.lt_of_lt_of_le Nat.zero_lt_one hleT.2
  have hle' : c ≤ { c with frames := c.frames + run.2.1.frames } :=
    ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  refine ⟨hle', ⟨?_, ?_⟩, fun env rest hfresh hpre' => ?_⟩
  · -- The inputs are in scope.
    intro t ht
    rw [LawfulWires.terms_shift] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact (below_ofVectors I t₀ ht₀).shift hc Nat.zero_lt_one
      (show c.frames + 1 ≤ c.frames + run.2.1.frames by omega)
  · -- The result is in scope.
    intro t ht
    rw [LawfulWires.terms_shift] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact (hST t₀ ht₀).shift hc hframes (Nat.le_refl _)
  -- The environment with the inputs holding what the prover gives them.
  generalize hin : env.bindTo c.frames (Wires.widths I) (vals env) = envIn
  have hagIn : Env.Agree c env envIn := by
    intro v hv
    rw [← hin]
    cases v with
    | vec frame id =>
      refine (Env.bindTo_out env _ _ fun hcond => ?_).symm
      rcases hv with ⟨h₀, -⟩ | ⟨-, h₁⟩ <;> omega
  have hinput : ∀ j < (Wires.widths I).length, ∀ i < (Wires.widths I).getD j 0,
      envIn (.vec c.frames j) i = vals env j i := by
    intro j hw i hi
    rw [← hin, Env.bindTo_in env _ _ hw, decide_eq_true hi, Bool.true_and]
  have hfreshIn : Env.Fresh (Template.start I) (envIn.shift c.frames) := by
    intro v hv i
    cases v with
    | vec frame id =>
      show envIn (.vec (c.frames + frame) id) i = false
      rw [← hin, Env.bindTo_out env _ _ fun hcond => hv
        (Or.inl ⟨by omega, by simpa [Template.start] using hcond.2⟩)]
      refine hfresh _ (fun hb => ?_) i
      rcases hb with ⟨h₀, -⟩ | ⟨-, h₁⟩ <;> omega
  obtain ⟨ε', hrunT, hagT, -, hbT, hstT⟩ := hfillT _ rest hfreshIn fun ε₂ he => by
    show P (Wires.read ε₂ (Wires.ofVectors 0 0 : I))
    refine hpre env (hpre' env (Env.Agree.refl c env)) ε₂ fun j hj i => ?_
    rw [← he (.vec 0 j) (Var.below_own (by simpa [Template.start] using hj))]
    show envIn (.vec (c.frames + 0) j) i = _
    rw [← hin]
    exact Env.bindTo_in env _ _ hj i
  -- The environment with the chip's frames filled.
  have hag : Env.Agree c env (env.graft c.frames run.2.1.frames ε') := by
    intro v hv
    cases v with
    | vec frame id =>
      refine (Env.graft_out env ε' (fun hcond => ?_) id).symm
      rcases hv with ⟨h₀, -⟩ | ⟨-, h₁⟩ <;> omega
  refine ⟨env.graft c.frames run.2.1.frames ε', ?_, hag, ?_, ?_, ?_⟩
  · have hbind : env.bindTo c.frames (Wires.widths I)
        (inputValue env c.frames (psOwn ++ psT ++ rest) 0 (Wires.widths I) ts) = envIn := by
      rw [← hin]
      funext v
      cases v with
      | vec frame id =>
        by_cases hcond : frame = c.frames ∧ id < (Wires.widths I).length
        · obtain ⟨rfl, hid⟩ := hcond
          funext i
          rw [Env.bindTo_in _ _ _ hid, Env.bindTo_in _ _ _ hid]
          by_cases hi : i < (Wires.widths I).getD id 0
          · rw [List.append_assoc, hgen env _ hfresh hpre' id hid i hi]
          · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
        · rw [Env.bindTo_out _ _ _ hcond, Env.bindTo_out _ _ _ hcond]
    simp only [Entry.fillAll, Entry.fill]
    rw [hbind, hown, List.append_assoc, List.drop_left, hrunT]
  · intro v hv i
    cases v with
    | vec frame id =>
      rw [Env.graft_out env ε' (fun hcond => hv (Or.inr ⟨by omega, hcond.2⟩)) id]
      exact hfresh _ (fun hb => hv (hb.mono hle')) i
  · intro frame id i htrue
    by_cases hcond : c.frames ≤ frame ∧ frame < c.frames + run.2.1.frames
    · rw [Env.graft_in env ε' hcond id] at htrue
      rcases hbT _ id i htrue with hε | ⟨w, hw, hi⟩
      · have hε : envIn (.vec (c.frames + (frame - c.frames)) id) i = true := hε
        rw [show c.frames + (frame - c.frames) = frame by omega, ← hin] at hε
        by_cases hinp : frame = c.frames ∧ id < (Wires.widths I).length
        · obtain ⟨rfl, hid⟩ := hinp
          rw [Env.bindTo_in env _ _ hid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid,
            Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hε
          refine .inr ⟨(Wires.widths I)[id], ?_, hε.1⟩
          simp only [Entry.declsAll, Entry.decls, List.append_nil, List.mem_append, List.mem_map]
          exact .inl ⟨((Wires.widths I)[id], id),
            List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hid), by simp⟩
        · rw [Env.bindTo_out env _ _ hinp] at hε
          exact .inl hε
      · refine .inr ⟨w, ?_, hi⟩
        simp only [Entry.declsAll, Entry.decls, List.append_nil, List.mem_append]
        refine .inr ?_
        rw [declsAll_base, List.mem_map]
        exact ⟨_, hw, by simp; omega⟩
    · rw [Env.graft_out env ε' hcond id] at htrue
      exact .inl htrue
  · intro e he
    have hage : Env.Agree c env e := hag.trans (he.mono hle')
    have hshift : Env.Agree run.2.1 ε' (e.shift c.frames) := by
      intro v hv
      have := he (v.shift c.frames) (hv.shift hc hframes (Nat.le_refl _))
      show ε' v = e (v.shift c.frames)
      rw [← this]
      cases v with
      | vec frame id =>
        have hlt : frame < run.2.1.frames := by
          rcases hv with ⟨h₀, -⟩ | ⟨-, h₁⟩ <;> omega
        show ε' _ = env.graft c.frames run.2.1.frames ε' (.vec (c.frames + frame) id)
        rw [Env.graft_in env ε' ⟨Nat.le_add_right _ _, by omega⟩ id, Nat.add_sub_cancel_left]
    obtain ⟨hbody, hR⟩ := hstT _ hshift
    have hbits : ∀ j < (Wires.widths I).length, ∀ i < (Wires.widths I).getD j 0,
        e (.vec c.frames j) i = vals env j i := by
      intro j hw i hi
      rw [← he (.vec c.frames j) (Or.inr ⟨hc, Nat.lt_add_of_pos_right hframes⟩),
        Env.graft_in env ε' ⟨Nat.le_refl _, Nat.lt_add_of_pos_right hframes⟩ j, Nat.sub_self,
        ← hagT (.vec 0 j) (Var.below_own (by simpa [Template.start] using hw))]
      show envIn (.vec (c.frames + 0) j) i = _
      exact hinput j hw i hi
    have hsame : vals e = vals env := (hvals env e hage).symm
    have hbe : InputsBound e c.frames 0 (Wires.widths I) ts := hbound env e hage hbits
    refine ⟨(holdsAll_cons e _ _).mpr ⟨?_, by simp⟩, ?_, fun j hj i hi => ?_⟩
    · simp only [Entry.Holds]
      exact ⟨hbe, hbody⟩
    · show R (Wires.read e (Wires.shift c.frames (Wires.ofVectors 0 0 : I)))
        (Wires.read e (Wires.shift c.frames run.1))
      rw [LawfulWires.read_shift, LawfulWires.read_shift]
      exact hR
    · rw [hbits j hj i hi, hsame]

/-! ## Which inputs of a call are private -/

/-- **How a call's arguments give its chip's inputs the values `given`.** Each argument of the
chip called at frame `k` is either the given value itself, or the input it is the argument of:
a private input, which the prover gives what the given value holds, a value that reads no
variable. `ps` is the private inputs the call takes, in order. -/
inductive ArgsGiven (k : Nat) : Nat → List Nat → List Term → List Term → List Bits → Prop
  /-- No inputs. -/
  | nil (first : Nat) : ArgsGiven k first [] [] [] []
  /-- An input whose argument is the given value. -/
  | given {first w : Nat} {ws : List Nat} {a : Term} {as gs : List Term} {ps : List Bits} :
    isOwnInput a k first w = false → ArgsGiven k (first + 1) ws as gs ps →
    ArgsGiven k first (w :: ws) (a :: as) (a :: gs) ps
  /-- A private input, which holds the given value. -/
  | own {first w : Nat} {ws : List Nat} {a g : Term} {as gs : List Term} {p : Bits}
      {ps : List Bits} :
    isOwnInput a k first w = true → (∀ e, g.eval e = p) → ArgsGiven k (first + 1) ws as gs ps →
    ArgsGiven k first (w :: ws) (a :: as) (g :: gs) (p :: ps)

theorem ArgsGiven.append {k : Nat} {first : Nat} {ws₁ : List Nat} {as₁ gs₁ : List Term}
    {ps₁ : List Bits} (h₁ : ArgsGiven k first ws₁ as₁ gs₁ ps₁) :
    ∀ {ws₂ : List Nat} {as₂ gs₂ : List Term} {ps₂ : List Bits},
      ArgsGiven k (first + ws₁.length) ws₂ as₂ gs₂ ps₂ →
      ArgsGiven k first (ws₁ ++ ws₂) (as₁ ++ as₂) (gs₁ ++ gs₂) (ps₁ ++ ps₂) := by
  induction h₁ with
  | nil first => intro _ _ _ _ h₂; simpa using h₂
  | given ho _ ih =>
    intro _ _ _ _ h₂
    refine .given ho (ih ?_)
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h₂
  | own ho hc _ ih =>
    intro _ _ _ _ h₂
    refine .own ho hc (ih ?_)
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h₂

/-- The private inputs a call takes are those its arguments leave to the prover. -/
theorem ArgsGiven.ownInputs {k first : Nat} {ws : List Nat} {as gs : List Term} {ps : List Bits}
    (h : ArgsGiven k first ws as gs ps) : ownInputs k first ws as = ps.length := by
  induction h with
  | nil => rfl
  | given ho _ ih => simp [Arithmetization.ownInputs, ho, ih]
  | own ho _ _ ih => simp [Arithmetization.ownInputs, ho, ih, Nat.add_comm]

/-- Witness generation gives each input what the given value holds. -/
theorem ArgsGiven.inputValue {k first : Nat} {ws : List Nat} {as gs : List Term}
    {ps : List Bits} (h : ArgsGiven k first ws as gs ps) (env : Env) (tail : List Bits) :
    ∀ j, first ≤ j → j < first + ws.length →
      inputValue env k (ps ++ tail) first ws as j = (gs.getD (j - first) default).eval env := by
  induction h with
  | nil => intro j h₁ h₂; simp at h₂; omega
  | @given first w ws a as gs ps ho _ ih =>
    intro j h₁ h₂
    rw [Arithmetization.inputValue]
    simp only [ho, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j = first
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      rw [ih j (by omega) (by simp at h₂; omega),
        show j - first = (j - (first + 1)) + 1 by omega]
      rfl
  | @own first w ws a g as gs p ps ho hc _ ih =>
    intro j h₁ h₂
    rw [Arithmetization.inputValue]
    simp only [ho, ↓reduceIte]
    by_cases hj : j = first
    · subst hj; simpa using (hc env).symm
    · simp only [hj, ↓reduceIte]
      rw [List.cons_append, List.tail_cons, ih j (by omega) (by simp at h₂; omega),
        show j - first = (j - (first + 1)) + 1 by omega]
      rfl

/-- An argument that is the input itself holds what the input holds. -/
theorem eval_isOwnInput (env : Env) {a : Term} {k id w : Nat} (h : isOwnInput a k id w = true)
    {i : Nat} (hi : i < w) : a.eval env i = env (.vec k id) i := by
  simp only [isOwnInput, Bool.and_eq_true, beq_iff_eq] at h
  rw [← Value.eval_whole env w (.vec k id) hi]
  show (termsAt env a.terms i ^^ a.constant.testBit i) = _
  rw [h.1, h.2]
  rfl

/-- Inputs bound to the given values are bound to the arguments. -/
theorem ArgsGiven.bound {k first : Nat} {ws : List Nat} {as gs : List Term} {ps : List Bits}
    (h : ArgsGiven k first ws as gs ps) (env : Env) :
    InputsBound env k first ws gs → InputsBound env k first ws as := by
  induction h with
  | nil => exact fun h => h
  | given _ _ ih => exact fun hb => ⟨hb.1, ih hb.2⟩
  | own ho _ _ ih => exact fun hb => ⟨fun i hi => (eval_isOwnInput env ho hi).symm, ih hb.2⟩

/-- Arguments in scope are given as they are, and none is a private input. -/
theorem argsGiven_same {c : Counters} (hc : 0 < c.frames) :
    ∀ (first : Nat) (ws : List Nat) (ts : List Term), ts.length = ws.length →
      (∀ t ∈ ts, t.Below c) → ArgsGiven c.frames first ws ts ts []
  | first, [], [], _, _ => .nil first
  | first, w :: ws, t :: ts, hl, hb => by
    refine .given ?_ (argsGiven_same hc (first + 1) ws ts (by simpa using hl)
      fun u hu => hb u (List.mem_cons_of_mem _ hu))
    cases ho : isOwnInput t c.frames first w with
    | false => rfl
    | true =>
      simp only [isOwnInput, Bool.and_eq_true, beq_iff_eq] at ho
      have := hb t List.mem_cons_self ⟨.vec c.frames first, 0, 0, w⟩ (by rw [ho.1]; simp)
      rcases this with ⟨h₀, -⟩ | ⟨-, h₁⟩ <;> omega
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

/-- Arguments that are the chip's inputs are private inputs, given what values that hold `ps`
in every environment hold. -/
theorem argsGiven_own {k : Nat} :
    ∀ (first : Nat) (ws : List Nat) (as gs : List Term) (ps : List Bits),
      OwnInputs k first ws as → as.length = ws.length → gs.length = ws.length →
      (∀ e, gs.map (fun g => g.eval e) = ps) → ArgsGiven k first ws as gs ps
  | first, [], [], [], [], _, _, _, _ => .nil first
  | first, w :: ws, a :: as, g :: gs, p :: ps, ho, ha, hg, hc =>
    .own ho.1 (fun e => (List.cons.inj (hc e)).1) (argsGiven_own (first + 1) ws as gs ps ho.2
      (by simpa using ha) (by simpa using hg) fun e => (List.cons.inj (hc e)).2)
  | _, [], [], [], _ :: _, _, _, _, hc => by simpa using hc fun _ _ => false
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, hc => by simpa using hc fun _ _ => false
  | _, [], _ :: _, _, _, _, ha, _, _ => by simp at ha
  | _, [], [], _ :: _, _, _, _, hg, _ => by simp at hg
  | _, _ :: _, [], _, _, _, ha, _, _ => by simp at ha
  | _, _ :: _, _ :: _, [], _, _, _, hg, _ => by simp at hg

/-- A pair's arguments give its values when each part's do. -/
theorem argsGiven_prod {α β : Type} [Wires α] [Wires β] [LawfulWires α] {k first : Nat}
    {a g : α} {b g' : β} {ps₁ ps₂ : List Bits}
    (h₁ : ArgsGiven k first (Wires.widths α) (Wires.terms a) (Wires.terms g) ps₁)
    (h₂ : ArgsGiven k (first + (Wires.widths α).length) (Wires.widths β) (Wires.terms b)
      (Wires.terms g') ps₂) :
    ArgsGiven k first (Wires.widths (α × β)) (Wires.terms (a, b)) (Wires.terms (g, g'))
      (ps₁ ++ ps₂) :=
  h₁.append h₂

/-- An argument in scope is given as it is. -/
theorem argsGiven_given {α : Type} [Wires α] [LawfulWires α] {c : Counters} (hc : 0 < c.frames)
    (first : Nat) {a : α} (h : Wires.Below c a) :
    ArgsGiven c.frames first (Wires.widths α) (Wires.terms a) (Wires.terms a) [] :=
  argsGiven_same hc first _ _ (LawfulWires.terms_length a) h

/-- Constants are in scope everywhere. -/
theorem below_wiresConstant {α : Type} [Wires α] [LawfulWires α] (c : Counters)
    (m : Wires.Meaning α) : Wires.Below c (Wires.constant m : α) := fun t ht p hp => by
  rw [LawfulWires.terms_constant m t ht] at hp
  cases hp

/-- A constant holds what it is a constant of. -/
@[simp] theorem wordOf_wiresConstant (env : Env) {w : Nat} (m : BitVec w) :
    wordOf env (Wires.constant (α := Value w) m) = m :=
  LawfulWires.read_constant (α := Value w) env m

/-- **A private input of a call.** A chip's inputs as their own arguments are private inputs
of the call; the prover gives them `m`, as the bits of its words. The given value to pass
`callWhere_honest_given` is `Wires.constant m`. -/
theorem argsGiven_private {α : Type} [Wires α] [LawfulWires α] (k first : Nat)
    (m : Wires.Meaning α) :
    ArgsGiven k first (Wires.widths α) (Wires.terms (Wires.shift k (Wires.ofVectors 0 first : α)))
      (Wires.terms (Wires.constant m : α)) (Wires.bits (α := α) m) :=
  argsGiven_own first _ _ _ _ (LawfulWires.inputs_own k first) (LawfulWires.terms_length _)
    (LawfulWires.terms_length _) fun e => LawfulWires.bits_constant e m

/-- **A call whose inputs hold given values.** The prover gives the chip's inputs what the
values `given`, in scope, hold. If inputs bound to `given` are bound to the arguments, and an
honest prover can run the chip's program wherever `P` holds, and `P` holds of what `given`
means, then it can run the call, leaving the inputs meaning what `given` means and `R` between
what they and the result mean. -/
theorem callWhere_honest_given {I O : Type} [Wires I] [Wires O] [LawfulWires I] [LawfulWires O]
    {program : I → CircuitM O} {P : Wires.Meaning I → Prop}
    {R : Wires.Meaning I → Wires.Meaning O → Prop} {psT : List Bits}
    (h : Honest (program (Wires.ofVectors 0 0)) (Template.start I)
      (fun ε => P (Wires.read ε (Wires.ofVectors 0 0 : I)))
      (fun out cT => Wires.Below cT out)
      (fun out ε => R (Wires.read ε (Wires.ofVectors 0 0 : I)) (Wires.read ε out)) psT)
    (name : String) (args : I → I) (given : I) {c : Counters} {pre : Env → Prop}
    {ps : List Bits}
    (hbelow : Wires.Below c given)
    (hsplit : 0 < c.frames → ArgsGiven c.frames 0 (Wires.widths I)
      (Wires.terms (args (Wires.shift c.frames (Wires.ofVectors 0 0)))) (Wires.terms given) ps)
    (hpre : ∀ e, pre e → P (Wires.read e given)) :
    Honest (callWhere (Template.of name program) args) c pre
      (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => R (Wires.read e r.1) (Wires.read e r.2) ∧
        Wires.read e r.1 = Wires.read e given) (ps ++ psT) := by
  intro hc
  have hsplit := hsplit hc
  have hbound := fun e : Env => hsplit.bound e
  -- Every given term, and the default past the last, is in scope.
  have hmem : ∀ j, ((Wires.terms given).getD j default).Below c := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases hj : (Wires.terms given)[j]? with
    | none => intro p hp; cases hp
    | some t => exact hbelow t (List.mem_of_getElem? hj)
  -- Inputs that hold what the given values hold are bound to them.
  have hgiven : ∀ (e e' : Env), Env.Agree c e e' →
      (∀ j < (Wires.widths I).length, ∀ i < (Wires.widths I).getD j 0,
        e' (.vec c.frames j) i = ((Wires.terms given).getD j default).eval e i) →
      InputsBound e' c.frames 0 (Wires.widths I) (Wires.terms given) := fun e e' hag he =>
    (inputsBound_iff _ _ 0 _ _ (LawfulWires.terms_length given)).mpr fun j hw ht i hi => by
      have := he j hw i (by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw] using hi)
      rw [eval_agree hag (hmem j)] at this
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this
  have key := callWhere_honest h name args
    (fun e j => ((Wires.terms given).getD j default).eval e) (c := c) (pre := pre) ps
    hsplit.ownInputs
    (fun env tail _ _ j hj i _ => by
      rw [hsplit.inputValue env tail j (Nat.zero_le j) (by simpa using hj)]; rfl)
    (fun e e' he => funext fun j => eval_agree he (hmem j))
    (fun e e' hag he => hbound e' (hgiven e e' hag he))
    (fun e hp ε hε => by
      -- The caller's environment with the chip's inputs holding the given values.
      generalize hC : e.bindTo c.frames (Wires.widths I)
        (fun j => ((Wires.terms given).getD j default).eval e) = envC
      have hag : Env.Agree c e envC := by
        intro v hv
        rw [← hC]
        cases v with
        | vec frame id =>
          refine (Env.bindTo_out e _ _ fun hcond => ?_).symm
          rcases hv with ⟨h₀, -⟩ | ⟨-, h₁⟩ <;> omega
      have hin : ∀ j < (Wires.widths I).length, ∀ i,
          envC (.vec c.frames j) i = (decide (i < (Wires.widths I).getD j 0) &&
            ((Wires.terms given).getD j default).eval e i) := fun j hj i => by
        rw [← hC]; exact Env.bindTo_in e _ _ hj i
      have hrd : Wires.read ε (Wires.ofVectors 0 0 : I) = Wires.read e given := by
        rw [read_agree hag hbelow, ← LawfulWires.read_inputs envC c.frames 0 given
          (hgiven e envC hag fun j hj i hi => by
            rw [hin j hj i, decide_eq_true hi, Bool.true_and])]
        refine LawfulWires.read_congr _ _ _ fun t ht => ?_
        funext row
        simp only [Linear.eval]
        congr 1
        refine termsAt_congr (fun p hp => ?_) row
        obtain ⟨j, hj, hsrc⟩ := LawfulWires.terms_ofVectors (α := I) 0 t ht p hp
        rw [hsrc]
        funext i
        show ε (.vec 0 (0 + j)) i = envC (.vec (c.frames + 0) (0 + j)) i
        rw [Nat.zero_add, hε j hj i, ← hin j hj i]
        rfl
      rw [hrd]
      exact hpre e hp)
  obtain ⟨hle, hs, hfill⟩ := key hc
  refine ⟨hle, hs, fun env rest hfresh hp => ?_⟩
  obtain ⟨env', hrun, hag, hfresh', hb, hst⟩ := hfill env rest hfresh hp
  refine ⟨env', hrun, hag, hfresh', hb, fun e he => ?_⟩
  obtain ⟨hall, hR, hbits⟩ := hst e he
  have hrd := LawfulWires.read_inputs e c.frames 0 given
    (hgiven e e (Env.Agree.refl c e) hbits)
  rw [← LawfulWires.read_shift] at hrd
  exact ⟨hall, hR, hrd⟩

/-- **A call of a chip.** If an honest prover can run the chip's program on its inputs, wherever
`P` holds of what they mean, leaving `R` between what they and the result mean, then it can run
a call with arguments in scope of which `P` holds, leaving `R` between what the arguments and
the result mean. It is `callWhere_honest_given` with the arguments given. -/
theorem call_honest {I O : Type} [Wires I] [Wires O] [LawfulWires I] [LawfulWires O]
    {program : I → CircuitM O} {P : Wires.Meaning I → Prop}
    {R : Wires.Meaning I → Wires.Meaning O → Prop} {ps : List Bits}
    (h : Honest (program (Wires.ofVectors 0 0)) (Template.start I)
      (fun ε => P (Wires.read ε (Wires.ofVectors 0 0 : I)))
      (fun out cT => Wires.Below cT out)
      (fun out ε => R (Wires.read ε (Wires.ofVectors 0 0 : I)) (Wires.read ε out)) ps)
    (name : String) (args : I) {c : Counters} {pre : Env → Prop}
    (hargs : Wires.Below c args) (hpre : ∀ e, pre e → P (Wires.read e args)) :
    Honest (call (Template.of name program) args) c pre (fun r c' => Wires.Below c' r)
      (fun r e => R (Wires.read e args) (Wires.read e r)) ps :=
  Honest.seq (callWhere_honest_given h name (fun _ => args) args hargs
    (fun hc => argsGiven_given hc 0 hargs) hpre)
    (fun _ _ _ hs => Honest.pure hs.2 fun _ he => he.1.2 ▸ he.1.1) (by simp)

/-! ## Vectors of values in scope -/

theorem below_of_getElem {c : Counters} {w n : Nat} {v : Vector (Value w) n}
    (h : ∀ (i : Nat) (hi : i < n), v[i].term.Below c) : Wires.Below c v :=
  (below_vector v).mpr fun i hi => (below_value _).mpr (h i hi)

theorem below_set {c : Counters} {w n : Nat} {v : Vector (Value w) n} (h : Wires.Below c v)
    {x : Value w} (hx : x.term.Below c) (i : Nat) (hi : i < n) : Wires.Below c (v.set i x) :=
  below_of_getElem fun j hj => by
    rw [Vector.getElem_set]
    split
    · exact hx
    · exact below_getElem h j hj

theorem below_ofFn {c : Counters} {w n : Nat} {f : Fin n → Value w}
    (h : ∀ i, (f i).term.Below c) : Wires.Below c (Vector.ofFn f) :=
  below_of_getElem fun i hi => by rw [Vector.getElem_ofFn]; exact h ⟨i, hi⟩

theorem flatten_ofFn_singleton {α : Type} : ∀ {n : Nat} (f : Fin n → α),
    (List.ofFn fun i => [f i]).flatten = List.ofFn f
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ_last, List.flatten_append, flatten_ofFn_singleton, List.ofFn_succ_last]
    simp

/-- **Private inputs**, holding the words `X`: the next of the private inputs. -/
theorem privateInputs_honest (n w : Nat) (X : Vector (BitVec w) n) {c : Counters}
    {pre : Env → Prop} :
    Honest (privateInputs n w) c pre (fun r c' => Wires.Below c' r)
      (fun r e => ∀ (i : Nat) (h : i < n), wordOf e r[i] = X[i]) (bitsOf X) := by
  unfold privateInputs
  exact Honest.seq (align_honest _ false) (fun _ c₀ _ _ =>
    (Honest.ofFnM_taking (fun (r : Value w) c' => r.term.Below c' ∧ r.term.IsOwn = true)
      (fun _ _ _ hle h => ⟨h.1.mono hle, h.2⟩) (n := n) (Q := fun i r e => wordOf e r = X[i])
      (fun i => [fun j => X[i].getLsbD j]) c₀
      fun i c₁ _ => privateInput_honest w X[i]).mono (fun _ h => h)
    (fun r c' h => below_of_getElem fun i hi => (h ⟨i, hi⟩).1) fun r e _ h i hi => h ⟨i, hi⟩)
    (by rw [List.nil_append, bitsOf, flatten_ofFn_singleton])

end Arithmetization
