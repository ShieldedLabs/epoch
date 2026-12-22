import Epoch.Arithmetization.Log
import Epoch.Proofs.Arithmetization.Values

/-!
# What a program means

A program's specification says what its result means in every environment its log holds in
(`Spec`). Specifications compose by appending logs (`Spec.seq`), with no state.

A chip is a program run once, and a call of it embeds its log, so a chip's specification is its
program's: `call_spec` carries a relation between what the inputs and the result mean from the
program to every call. There is one logic, for the rows a program writes and for the chips it
calls.
-/

namespace Arithmetization

/-! ## The monad -/

@[simp] theorem run_pure {α : Type} (a : α) (c : Counters) :
    (pure a : CircuitM α).run c = (a, c, []) := rfl

@[simp] theorem run_bind {α β : Type} (m : CircuitM α) (f : α → CircuitM β) (c : Counters) :
    (m >>= f).run c =
      (((f (m.run c).1).run (m.run c).2.1).1, ((f (m.run c).1).run (m.run c).2.1).2.1,
        (m.run c).2.2 ++ ((f (m.run c).1).run (m.run c).2.1).2.2) :=
  rfl

/-- Programs that run the same are the same. -/
theorem CircuitM.ext {α : Type} : ∀ {x y : CircuitM α}, (∀ c, x.run c = y.run c) → x = y
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by
    have := funext h
    subst this
    rfl

instance : LawfulMonad CircuitM := LawfulMonad.mk'
  (id_map := fun x => CircuitM.ext fun c => by
    show ((x.run c).1, (x.run c).2.1, (x.run c).2.2 ++ []) = x.run c; simp)
  (pure_bind := fun a f => CircuitM.ext fun c => by
    show (((f a).run c).1, ((f a).run c).2.1, [] ++ ((f a).run c).2.2) = (f a).run c; simp)
  (bind_assoc := fun x f g => CircuitM.ext fun c => by
    simp only [run_bind, List.append_assoc])

/-! ## Meaning -/

@[simp] theorem holdsAll_nil (env : Env) : Entry.HoldsAll env [] = True := by
  simp [Entry.HoldsAll]

theorem holdsAll_cons (env : Env) (e : Entry) (es : List Entry) :
    Entry.HoldsAll env (e :: es) ↔ e.Holds env ∧ Entry.HoldsAll env es := by
  simp [Entry.HoldsAll]

theorem holdsAll_append (env : Env) :
    ∀ (l₁ l₂ : List Entry), Entry.HoldsAll env (l₁ ++ l₂) ↔
      Entry.HoldsAll env l₁ ∧ Entry.HoldsAll env l₂
  | [], _ => by simp
  | e :: es, l₂ => by
    simp only [List.cons_append, holdsAll_cons, holdsAll_append env es l₂, and_assoc]

/-- **A program's specification**: in every environment its log holds in, from any counters,
`φ` holds of its result. -/
def Spec {α : Type} (prog : CircuitM α) (φ : α → Env → Prop) : Prop :=
  ∀ c env, Entry.HoldsAll env (prog.run c).2.2 → φ (prog.run c).1 env

theorem Spec.pure {α : Type} {a : α} {φ : α → Env → Prop} (h : ∀ env, φ a env) :
    Spec (Pure.pure a) φ :=
  fun _ env _ => h env

/-- **One step**: `m`, then `f` of its result, whose specification may assume `m`'s. -/
theorem Spec.seq {α β : Type} {m : CircuitM α} {f : α → CircuitM β}
    {φ : α → Env → Prop}
    {ψ : β → Env → Prop} (hm : Spec m φ)
    (hf : ∀ a, Spec (f a) fun b env => φ a env → ψ b env) :
    Spec (m >>= f) ψ := by
  intro c env h
  rw [run_bind, holdsAll_append] at h
  exact hf _ _ env h.2 (hm c env h.1)

theorem Spec.mono {α : Type} {prog : CircuitM α} {φ ψ : α → Env → Prop} (h : Spec prog φ)
    (himp : ∀ a env, φ a env → ψ a env) : Spec prog ψ :=
  fun c env hl => himp _ env (h c env hl)

/-- Any program says nothing, truly. -/
theorem Spec.true {α : Type} (prog : CircuitM α) : Spec prog fun _ _ => True :=
  fun _ _ _ => trivial

/-- A program run over a list, from an initial result: if each step moves the meaning `μ` of
its result by `next`, the run moves it by `next` over the list. -/
theorem Spec.foldlM {β γ δ : Type} {f : β → γ → CircuitM β} (μ : β → Env → δ)
    (next : Env → δ → γ → δ)
    (h : ∀ acc x, Spec (f acc x) fun r env => μ r env = next env (μ acc env) x) :
    ∀ (xs : List γ) (init : β),
      Spec (xs.foldlM f init) fun r env => μ r env = xs.foldl (next env) (μ init env)
  | [], _ => Spec.pure fun _ => rfl
  | x :: xs, init => by
    rw [List.foldlM_cons]
    exact Spec.seq (h init x) fun acc =>
      (Spec.foldlM μ next h xs acc).mono fun _ _ hr hacc => by
        rw [hr, hacc, List.foldl_cons]

/-- A fact of each entry of a vector with one more pushed, from the fact of each entry of the
vector and of the one pushed. -/
theorem forall_push {α : Type} {n : Nat} {P : Fin (n + 1) → α → Prop} {v : Vector α n} {a : α}
    (hfirst : ∀ j : Fin n, P j.castSucc v[j]) (hlast : P (Fin.last n) a) :
    ∀ i : Fin (n + 1), P i (v.push a)[i] := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hlast
  · have := hfirst j
    simp only [Fin.getElem_fin, Fin.val_castSucc] at this ⊢
    rw [Vector.getElem_push_lt j.isLt]; exact this

/-- **A chain of steps**: if each step moves the meaning `μ` of the state by `next` of what
`ρ` reads of its output, and shows `Q` of its output, the chain moves the state's meaning by
`next` over the outputs, in order, and shows `Q` of each. -/
theorem Spec.chainM {σ β γ δ : Type} (μ : σ → Env → δ) (next : δ → γ → δ) :
    ∀ {n : Nat} {step : Fin n → σ → CircuitM (β × σ)} (ρ : Fin n → β → Env → γ)
      (Q : Fin n → β → Env → Prop),
      (∀ i state, Spec (step i state) fun r env =>
        μ r.2 env = next (μ state env) (ρ i r.1 env) ∧ Q i r.1 env) →
      ∀ init, Spec (Arithmetization.chainM step init) fun r env =>
        μ r.2 env = (List.ofFn fun i : Fin n => ρ i r.1[i] env).foldl next (μ init env) ∧
          ∀ i : Fin n, Q i r.1[i] env
  | 0, _, _, _, _, _ => Spec.pure fun _ => ⟨rfl, fun i => i.elim0⟩
  | n + 1, step, ρ, Q, h, init => by
    rw [Arithmetization.chainM]
    refine Spec.seq (Spec.chainM μ next (fun i : Fin n => ρ i.castSucc)
      (fun i : Fin n => Q i.castSucc) (fun i state => h i.castSucc state) init)
      fun ⟨outs, state⟩ => Spec.seq (h (Fin.last n) state) fun ⟨out, last⟩ =>
        Spec.pure fun env hlast hfirst =>
          ⟨?_, forall_push (P := fun i b => Q i b env) hfirst.2 hlast.2⟩
    show μ last env = _
    rw [List.ofFn_succ_last, List.foldl_append, hlast.1, hfirst.1]
    simp [Vector.getElem_push_lt]

/-- A vector of results, each with its specification. -/
theorem Spec.ofFnM {α : Type} :
    ∀ {n : Nat} {f : Fin n → CircuitM α} {φ : Fin n → α → Env → Prop},
    (∀ i, Spec (f i) (φ i)) → Spec (Vector.ofFnM f) fun r env => ∀ i, φ i r[i] env
  | 0, _, _, _ => by rw [Vector.ofFnM_zero]; exact Spec.pure fun _ i => i.elim0
  | n + 1, f, φ, h => by
    rw [Vector.ofFnM_succ]
    exact Spec.seq (Spec.ofFnM fun i => h i.castSucc) fun first =>
      Spec.seq (h (Fin.last n)) fun last => Spec.pure fun env hlast hfirst =>
        forall_push (P := fun i a => φ i a env) hfirst hlast

/-! ## Vectors, stores, assertions and rows -/

/-- A committed vector reads only the program's own frame; it is otherwise unconstrained. -/
theorem commit_spec (w : Nat) (source : Source) :
    Spec (commit w source) fun r _ => r.term.IsOwn = true :=
  fun _ _ _ => rfl

/-- A stored value: a vector of the program's own frame equal to the value. -/
theorem store_spec {w : Nat} (value : Value w) :
    Spec (store value) fun r env =>
      r.term.IsOwn = true ∧ ∀ i < w, r.term.eval env i = value.term.eval env i :=
  fun c env h => ⟨rfl, fun i hi =>
    (Value.eval_whole env w (.vec 0 c.committed) hi).trans (((holdsAll_cons env _ _).mp h).1 i hi)⟩

/-- `own value` is `value`, reading only the program's own frame. -/
theorem own_spec {w : Nat} (value : Value w) :
    Spec (own value) fun r env =>
      r.term.IsOwn = true ∧ ∀ i < w, r.term.eval env i = value.term.eval env i := by
  unfold own
  split
  · rename_i h; exact Spec.pure fun _ => ⟨h, fun _ _ => rfl⟩
  · exact store_spec value

/-- **An assertion**: the value is zero below its width. -/
theorem assertZero_spec {w : Nat} (value : Value w) :
    Spec (assertZero value) fun _ env => ∀ i < w, value.term.eval env i = false :=
  fun _ env h => by
    have := ((holdsAll_cons env _ _).mp h).1
    simp only [Entry.Holds, value.width_eq] at this
    exact this

/-- **An equality**: the values are the same words. -/
theorem assertEqual_spec {w : Nat} (x y : Value w) :
    Spec (assertEqual x y) fun _ env => wordOf env x = wordOf env y :=
  (assertZero_spec (x.xor y)).mono fun _ env h => toWord_congr fun i hi => by
    have := h i hi
    rw [eval_xor] at this
    cases hx : x.term.eval env i <;> cases hy : y.term.eval env i <;> simp_all

/-- **Rows**: `a ∧ b = c` below the width, for values that read only the program's own frame. -/
theorem pushRow_spec {w : Nat} (a b c : Value w) :
    Spec (pushRow a b c) fun _ env =>
      a.term.IsOwn = true → b.term.IsOwn = true → c.term.IsOwn = true →
        ∀ i < w, (a.term.eval env i && b.term.eval env i) = c.term.eval env i :=
  fun _ env h ha hb hc => by
    have := ((holdsAll_cons env _ _).mp h).1
    simp only [Entry.Holds, eval_own env ha, eval_own env hb, eval_own env hc] at this
    exact this

/-- A layout request says nothing. -/
theorem align_spec (columns rows : Bool) : Spec (align columns rows) fun _ _ => True :=
  fun _ _ _ => trivial

/-- Values that agree below their width hold the same word. -/
theorem wordOf_congr {env : Env} {w : Nat} {a b : Value w}
    (h : ∀ i < w, a.term.eval env i = b.term.eval env i) : wordOf env a = wordOf env b :=
  toWord_congr h

/-- `and x y` is `x ∧ y`, bit by bit. -/
theorem and_spec {w : Nat} (x y : Value w) :
    Spec (and x y) fun r env => wordOf env r = wordOf env x &&& wordOf env y := by
  unfold and
  refine Spec.seq (own_spec x) fun x' => Spec.seq (own_spec y) fun y' =>
    Spec.seq (commit_spec w _) fun product => Spec.seq (pushRow_spec x' y' product) fun _ =>
      Spec.pure fun env hrow hproduct hy hx => ?_
  rw [← toWord_and]
  exact toWord_congr fun i hi => by rw [← hrow hx.1 hy.1 hproduct i hi, hx.2 i hi, hy.2 i hi]

/-- `assertAndZero x y`: no bit is set in both. -/
theorem assertAndZero_spec {w : Nat} (x y : Value w) :
    Spec (assertAndZero x y) fun _ env => wordOf env x &&& wordOf env y = 0 := by
  unfold assertAndZero
  refine Spec.seq (own_spec x) fun x' => Spec.seq (own_spec y) fun y' =>
    Spec.seq (pushRow_spec x' y' (Value.constant w 0)) fun _ =>
      Spec.pure fun env hrow hy hx => ?_
  rw [← toWord_and]
  refine (toWord_eq_iff _ _).mpr fun i hi => ?_
  have := hrow hx.1 hy.1 (isOwn_constant _ _) i hi
  rw [hx.2 i hi, hy.2 i hi, eval_constant] at this
  simpa using this

/-- `materialize value` is `value`, in a vector of the program's own frame. -/
theorem materialize_spec {w : Nat} (value : Value w) :
    Spec (materialize value) fun r env =>
      r.term.IsOwn = true ∧ wordOf env r = wordOf env value := by
  unfold materialize
  refine Spec.seq (own_spec value) fun value' => Spec.seq (commit_spec w _) fun out =>
    Spec.seq (pushRow_spec (Value.constant w (2 ^ w - 1)) (out.xor value')
      (Value.constant w 0)) fun _ => Spec.pure fun env hrow hout hvalue => ?_
  refine ⟨hout, wordOf_congr fun i hi => ?_⟩
  have r := hrow (isOwn_constant _ _) (by simp [hout, hvalue.1]) (isOwn_constant _ _) i hi
  simp only [eval_constant, eval_xor, hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit] at r
  rw [← hvalue.2 i hi]
  cases h₁ : out.term.eval env i <;> cases h₂ : value'.term.eval env i <;> simp_all

/-! ## Addition -/

/-- **The rows of `additionSides` hold exactly when the sum is the sum.** -/
theorem additionSides_iff (env : Env) {w : Nat} (hw : 2 ≤ w) (x y sum : Value w) :
    (∀ i < w, ((additionSides x y sum).1.term.eval env i &&
      (additionSides x y sum).2.1.term.eval env i) = (additionSides x y sum).2.2.term.eval env i) ↔
    wordOf env sum = wordOf env x + wordOf env y := by
  rw [wordOf, toWord_eq_iff, ← additionRows_iff hw]
  simp only [additionSides, eval_xor, Value.shiftLeft, eval_place, eval_constant, AdditionRows]
  have ht : ∀ i, Nat.testBit 1 (i + 1) = false := fun i => by rw [Nat.testBit_succ]; simp
  constructor
  · intro h
    refine ⟨by simpa [show 0 < w by omega] using h 0 (by omega), fun i hi => ?_⟩
    have r := h (i + 1) hi
    simp only [hi, ht, show i + 1 < 1 + (w - 1) by omega, Nat.add_comm 1 i, Nat.le_add_left,
      and_self, decide_true, Bool.true_and, Bool.and_false, Bool.xor_false, Nat.zero_add,
      Nat.add_sub_cancel, show ¬ (i + 1 < 0 + 1) by omega, and_false, decide_false,
      Bool.false_and] at r
    exact r
  · rintro ⟨h0, hs⟩ k hk
    cases k with
    | zero => simpa [show 0 < w by omega] using h0
    | succ i =>
      have r := hs i hk
      simp only [hk, ht, show i + 1 < 1 + (w - 1) by omega, Nat.add_comm 1 i, Nat.le_add_left,
        and_self, decide_true, Bool.true_and, Bool.and_false, Bool.xor_false, Nat.zero_add,
        Nat.add_sub_cancel, show ¬ (i + 1 < 0 + 1) by omega, and_false, decide_false,
        Bool.false_and]
      exact r
theorem isOwn_additionSides {w : Nat} {x y sum : Value w} (hx : x.term.IsOwn = true)
    (hy : y.term.IsOwn = true) (hsum : sum.term.IsOwn = true) :
    (additionSides x y sum).1.term.IsOwn = true ∧ (additionSides x y sum).2.1.term.IsOwn = true ∧
      (additionSides x y sum).2.2.term.IsOwn = true := by
  have hxy : (x.xor y).term.IsOwn = true := by simp [hx, hy]
  have hcarry : ((x.xor y).xor sum).term.IsOwn = true := by simp [hx, hy, hsum]
  have hys : (y.xor sum).term.IsOwn = true := by simp [hy, hsum]
  simp only [additionSides, isOwn_xor, Value.shiftLeft, isOwn_place hxy, isOwn_place hys,
    isOwn_place hx, isOwn_place hcarry, isOwn_constant, Bool.and_self, and_self]

/-- `wrappingAdd x y` is `x + y` modulo `2 ^ w`. -/
theorem wrappingAdd_spec {w : Nat} (x y : Value w) (hw : 2 ≤ w) :
    Spec (wrappingAdd x y) fun r env => wordOf env r = wordOf env x + wordOf env y := by
  unfold wrappingAdd
  refine Spec.seq (own_spec x) fun x' => Spec.seq (own_spec y) fun y' =>
    Spec.seq (commit_spec w _) fun sum => Spec.seq (pushRow_spec _ _ _) fun _ =>
      Spec.pure fun env hrow hsum hy hx => ?_
  obtain ⟨ha, hb, hc⟩ := isOwn_additionSides hx.1 hy.1 hsum
  rw [(additionSides_iff env hw x' y' sum).mp (hrow ha hb hc), wordOf_congr hx.2,
    wordOf_congr hy.2]

/-- `wrappingAddXor x y mask` is `x + y` modulo `2 ^ w`, and that XOR `mask`. -/
theorem wrappingAddXor_spec {w : Nat} (x y mask : Value w) (hw : 2 ≤ w) :
    Spec (wrappingAddXor x y mask) fun r env =>
      wordOf env r.1 = wordOf env x + wordOf env y ∧
        wordOf env r.2 = (wordOf env x + wordOf env y) ^^^ wordOf env mask := by
  unfold wrappingAddXor
  refine Spec.seq (own_spec x) fun x' => Spec.seq (own_spec y) fun y' =>
    Spec.seq (own_spec mask) fun mask' => Spec.seq (commit_spec w _) fun stored =>
      Spec.seq (pushRow_spec _ _ _) fun _ => Spec.pure fun env hrow hstored hmask hy hx => ?_
  obtain ⟨ha, hb, hc⟩ := isOwn_additionSides hx.1 hy.1
    (show (stored.xor mask').term.IsOwn = true by simp [hstored, hmask.1])
  have e := (additionSides_iff env hw x' y' _).mp (hrow ha hb hc)
  rw [wordOf_congr hx.2, wordOf_congr hy.2] at e
  refine ⟨e, ?_⟩
  show wordOf env stored = _
  rw [← e, wordOf_xor, wordOf_congr hmask.2, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ## Interfaces -/

/-- Each of `args` is the input it is the argument of, of the chip called at frame `k`: inputs
`first` onward, of widths `widths`. Witness generation takes such inputs from the private
inputs. -/
def OwnInputs (k : Nat) : Nat → List Nat → List Term → Prop
  | _, [], _ => True
  | _, _ :: _, [] => True
  | first, width :: widths, arg :: args =>
    isOwnInput arg k first width = true ∧ OwnInputs k (first + 1) widths args

/-- What `Wires` must satisfy for a chip's specification to carry to its calls. -/
class LawfulWires (α : Type) [Wires α] : Prop where
  /-- The values have one term for each width. -/
  terms_length : ∀ a : α, (Wires.terms a).length = (Wires.widths α).length
  /-- What a caller sees holds what the chip's values hold. -/
  read_shift : ∀ (env : Env) (k : Nat) (a : α),
    Wires.read env (Wires.shift k a) = Wires.read (env.shift k) a
  /-- A chip's inputs hold what the arguments they are bound to hold. -/
  read_inputs : ∀ (env : Env) (k first : Nat) (a : α),
    InputsBound env k first (Wires.widths α) (Wires.terms a) →
      Wires.read (env.shift k) (Wires.ofVectors 0 first : α) = Wires.read env a
  /-- A caller sees each of the chip's terms shifted. -/
  terms_shift : ∀ (k : Nat) (a : α),
    Wires.terms (Wires.shift k a) = (Wires.terms a).map (Term.shift k)
  /-- What values hold depends only on what their terms hold. -/
  read_congr : ∀ (env env' : Env) (a : α),
    (∀ t ∈ Wires.terms a, t.eval env = t.eval env') → Wires.read env a = Wires.read env' a
  /-- A chip's inputs read its committed vectors `first` onward, one for each width. -/
  terms_ofVectors : ∀ (first : Nat), ∀ t ∈ Wires.terms (Wires.ofVectors 0 first : α),
    ∀ p ∈ t.terms, ∃ j < (Wires.widths α).length, p.source = .vec 0 (first + j)
  /-- A chip's inputs, as a caller sees them, are each the input itself. -/
  inputs_own : ∀ (k first : Nat),
    OwnInputs k first (Wires.widths α) (Wires.terms (Wires.shift k (Wires.ofVectors 0 first : α)))
  /-- Constants mean what they are constants of. -/
  read_constant : ∀ (env : Env) (m : Wires.Meaning α), Wires.read env (Wires.constant m : α) = m
  /-- Constants read no variable. -/
  terms_constant : ∀ (m : Wires.Meaning α), ∀ t ∈ Wires.terms (Wires.constant m : α),
    t.terms = []
  /-- The private inputs of a meaning are what its constants hold, in any environment. -/
  bits_constant : ∀ (env : Env) (m : Wires.Meaning α),
    (Wires.terms (Wires.constant m : α)).map (fun t => t.eval env) = Wires.bits (α := α) m

theorem ownInputs_append (k : Nat) :
    ∀ (first : Nat) (ws₁ : List Nat) (ts₁ : List Term) (ws₂ : List Nat) (ts₂ : List Term),
      ts₁.length = ws₁.length →
      (OwnInputs k first (ws₁ ++ ws₂) (ts₁ ++ ts₂) ↔
        OwnInputs k first ws₁ ts₁ ∧ OwnInputs k (first + ws₁.length) ws₂ ts₂)
  | first, [], [], ws₂, ts₂, _ => by simp [OwnInputs]
  | first, w :: ws₁, t :: ts₁, ws₂, ts₂, h => by
    simp only [List.cons_append, OwnInputs, List.length_cons,
      ownInputs_append k (first + 1) ws₁ ts₁ ws₂ ts₂ (by simpa using h), and_assoc,
      show first + 1 + ws₁.length = first + (ws₁.length + 1) by omega]
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h

theorem inputsBound_append (env : Env) (k : Nat) :
    ∀ (first : Nat) (ws₁ : List Nat) (ts₁ : List Term) (ws₂ : List Nat) (ts₂ : List Term),
      ts₁.length = ws₁.length →
      (InputsBound env k first (ws₁ ++ ws₂) (ts₁ ++ ts₂) ↔
        InputsBound env k first ws₁ ts₁ ∧ InputsBound env k (first + ws₁.length) ws₂ ts₂)
  | first, [], [], ws₂, ts₂, _ => by simp [InputsBound]
  | first, w :: ws₁, t :: ts₁, ws₂, ts₂, h => by
    simp only [List.cons_append, InputsBound, List.length_cons,
      inputsBound_append env k (first + 1) ws₁ ts₁ ws₂ ts₂ (by simpa using h), and_assoc,
      show first + 1 + ws₁.length = first + (ws₁.length + 1) by omega]
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h

instance (w : Nat) : LawfulWires (Value w) where
  terms_length _ := rfl
  read_shift env k v := wordOf_shift env k v
  read_inputs env k first _ h := toWord_congr fun i hi =>
    (Value.eval_whole (env.shift k) w (.vec 0 first) hi).trans (h.1 i hi)
  terms_shift _ _ := rfl
  read_congr env env' v h := by
    show toWord w (v.term.eval env) = toWord w (v.term.eval env')
    rw [h v.term List.mem_cons_self]
  terms_ofVectors first t ht p hp := by
    obtain rfl := List.mem_singleton.mp ht
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨0, Nat.zero_lt_one, rfl⟩
  inputs_own k first := ⟨by
    simp [isOwnInput, Wires.shift, Wires.ofVectors, Value.shift, Value.whole,
      Linear.whole, Placement.whole, Term.shift, Linear.map, Var.shift], trivial⟩
  read_constant env m := by
    show wordOf env (Value.constant w m.toNat) = m
    rw [wordOf_constant]
    simp
  terms_constant m t ht := by
    obtain rfl := List.mem_singleton.mp ht
    rfl
  bits_constant env m := by
    show [(Value.constant w m.toNat).term.eval env] = [fun i => m.getLsbD i]
    congr 1
    funext j
    rw [eval_constant]
    by_cases hj : j < w
    · simp [hj, BitVec.getLsbD]
    · simp [hj, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hj)]

instance : LawfulWires Unit where
  terms_length _ := rfl
  read_shift _ _ _ := rfl
  read_inputs _ _ _ _ _ := rfl
  terms_shift _ _ := rfl
  read_congr _ _ _ _ := rfl
  terms_ofVectors _ _ ht := by cases ht
  inputs_own _ _ := trivial
  read_constant _ _ := rfl
  terms_constant _ _ ht := by cases ht
  bits_constant _ _ := rfl

instance {α β : Type} [Wires α] [Wires β] [LawfulWires α] [LawfulWires β] :
    LawfulWires (α × β) where
  terms_length p := by
    simp [Wires.terms, Wires.widths, LawfulWires.terms_length]
  read_shift env k p := by
    simp [Wires.read, Wires.shift, LawfulWires.read_shift]
  read_inputs env k first p h := by
    have h' := (inputsBound_append env k first _ _ _ _ (LawfulWires.terms_length p.1)).mp h
    simp only [Wires.read, Wires.ofVectors]
    rw [LawfulWires.read_inputs env k first p.1 h'.1,
      LawfulWires.read_inputs env k _ p.2 h'.2]
  terms_shift k p := by
    simp [Wires.terms, Wires.shift, LawfulWires.terms_shift]
  read_congr env env' p h := by
    show (Wires.read env p.1, Wires.read env p.2) = (Wires.read env' p.1, Wires.read env' p.2)
    rw [LawfulWires.read_congr env env' p.1 fun t ht => h t (List.mem_append_left _ ht),
      LawfulWires.read_congr env env' p.2 fun t ht => h t (List.mem_append_right _ ht)]
  terms_ofVectors first t ht p hp := by
    have hlen : (Wires.widths (α × β)).length =
        (Wires.widths α).length + (Wires.widths β).length := by simp [Wires.widths]
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨j, hj, e⟩ := LawfulWires.terms_ofVectors (α := α) first t h p hp
      exact ⟨j, by omega, e⟩
    · obtain ⟨j, hj, e⟩ := LawfulWires.terms_ofVectors (α := β) _ t h p hp
      exact ⟨(Wires.widths α).length + j, by omega, by rw [e, Nat.add_assoc]⟩
  inputs_own k first :=
    (ownInputs_append k first _ _ _ _ (LawfulWires.terms_length _)).mpr
      ⟨LawfulWires.inputs_own k first, LawfulWires.inputs_own k _⟩
  read_constant env m :=
    Prod.ext (LawfulWires.read_constant env m.1) (LawfulWires.read_constant env m.2)
  terms_constant m t ht :=
    (List.mem_append.mp ht).elim (LawfulWires.terms_constant m.1 t)
      (LawfulWires.terms_constant m.2 t)
  bits_constant env m := by
    show (Wires.terms (Wires.constant m.1 : α) ++ Wires.terms (Wires.constant m.2 : β)).map _ = _
    rw [List.map_append, LawfulWires.bits_constant, LawfulWires.bits_constant]
    rfl

theorem ownInputs_list {α : Type} [Wires α] [LawfulWires α] (k : Nat) :
    ∀ (l : List α) (first : Nat),
      (∀ (i : Nat) (h : i < l.length), OwnInputs k (first + i * (Wires.widths α).length)
        (Wires.widths α) (Wires.terms l[i])) →
      OwnInputs k first (List.replicate l.length (Wires.widths α)).flatten
        (l.flatMap Wires.terms)
  | [], _, _ => trivial
  | a :: l, first, h => by
    rw [List.length_cons, List.replicate_succ, List.flatten_cons, List.flatMap_cons]
    refine (ownInputs_append k first _ _ _ _ (LawfulWires.terms_length a)).mpr
      ⟨by
        have := h 0 (by simp)
        rwa [List.getElem_cons_zero, Nat.zero_mul, Nat.add_zero] at this,
       ownInputs_list k l _ fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    rw [List.getElem_cons_succ, Nat.succ_mul] at this
    rwa [Nat.add_assoc, Nat.add_comm (Wires.widths α).length]

/-- The inputs of a list of values, bound in turn, hold what the values hold. -/
theorem read_inputs_list {α : Type} [Wires α] [LawfulWires α] (env : Env) (k : Nat) :
    ∀ (l : List α) (first : Nat),
      InputsBound env k first (List.replicate l.length (Wires.widths α)).flatten
        (l.flatMap Wires.terms) →
      ∀ (i : Nat) (h : i < l.length),
        Wires.read (env.shift k)
          (Wires.ofVectors 0 (first + i * (Wires.widths α).length) : α) = Wires.read env l[i]
  | [], _, _, _, h => absurd h (by simp)
  | a :: l, first, hb, i, hi => by
    rw [List.length_cons, List.replicate_succ, List.flatten_cons, List.flatMap_cons] at hb
    have h' := (inputsBound_append env k first _ _ _ _ (LawfulWires.terms_length a)).mp hb
    cases i with
    | zero => simpa using LawfulWires.read_inputs env k first a h'.1
    | succ i =>
      have := read_inputs_list env k l _ h'.2 i (by simpa using hi)
      rw [List.getElem_cons_succ, ← this]
      congr 2
      rw [Nat.succ_mul]; omega

theorem length_flatMap_terms {α : Type} [Wires α] [LawfulWires α] :
    ∀ l : List α, (l.flatMap Wires.terms).length = l.length * (Wires.widths α).length
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_terms l,
      LawfulWires.terms_length, List.length_cons, Nat.succ_mul, Nat.add_comm]

instance {α : Type} [Wires α] [LawfulWires α] (n : Nat) : LawfulWires (Vector α n) where
  terms_length v := by
    show (v.toList.flatMap Wires.terms).length = (List.replicate n (Wires.widths α)).flatten.length
    rw [length_flatMap_terms]
    simp [List.length_flatten]
  read_shift env k v := by
    apply Vector.ext; intro i hi
    simp [Wires.read, Wires.shift, LawfulWires.read_shift]
  read_inputs env k first v h := by
    apply Vector.ext; intro i hi
    simp only [Wires.read, Wires.ofVectors, Vector.getElem_ofFn, Fin.getElem_fin]
    have hb : InputsBound env k first
        (List.replicate v.toList.length (Wires.widths α)).flatten
        (v.toList.flatMap Wires.terms) := by simpa [Wires.widths, Wires.terms] using h
    have := read_inputs_list env k v.toList first hb i (by simpa using hi)
    simpa using this
  terms_shift k v := by
    show (v.map (Wires.shift k)).toList.flatMap Wires.terms =
      (v.toList.flatMap Wires.terms).map (Term.shift k)
    rw [Vector.toList_map, List.flatMap_map, List.map_flatMap]
    congr 1
    funext a
    exact LawfulWires.terms_shift k a
  read_congr env env' v h := by
    apply Vector.ext; intro i hi
    simp only [Wires.read, Vector.getElem_ofFn, Fin.getElem_fin]
    exact LawfulWires.read_congr env env' _ fun t ht =>
      h t (List.mem_flatMap.mpr ⟨v[i], by simp, ht⟩)
  terms_ofVectors first t ht p hp := by
    have hlen : (Wires.widths (Vector α n)).length = n * (Wires.widths α).length := by
      simp [Wires.widths, List.length_flatten]
    obtain ⟨x, hx, htx⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, rfl⟩ : ∃ i : Fin n,
        (Wires.ofVectors 0 (first + i.val * (Wires.widths α).length) : α) = x := by
      simpa [Wires.ofVectors, Vector.toList_ofFn, List.mem_ofFn] using hx
    obtain ⟨j, hj, e⟩ := LawfulWires.terms_ofVectors (α := α) _ t htx p hp
    have := Nat.mul_le_mul_right (Wires.widths α).length (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    exact ⟨i.val * (Wires.widths α).length + j, by omega, by rw [e, Nat.add_assoc]⟩
  inputs_own k first := by
    have := ownInputs_list k
      ((Wires.ofVectors 0 first : Vector α n).map (Wires.shift k)).toList first fun i hi => by
        have hi' : i < n := by simpa using hi
        simpa [Wires.ofVectors, hi'] using LawfulWires.inputs_own (α := α) k
          (first + i * (Wires.widths α).length)
    simpa [Wires.widths, Wires.terms, Wires.shift] using this
  read_constant env m := by
    apply Vector.ext; intro i hi
    simp [Wires.read, Wires.constant, LawfulWires.read_constant]
  terms_constant (m : Vector (Wires.Meaning α) n) t ht := by
    obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hx)
    rw [show (Wires.constant m : Vector α n)[i] = Wires.constant m[i] from
      Vector.getElem_ofFn ..] at ht
    exact LawfulWires.terms_constant _ t ht
  bits_constant env (m : Vector (Wires.Meaning α) n) := by
    show ((Vector.ofFn fun i : Fin n => (Wires.constant m[i] : α)).toList.flatMap
      Wires.terms).map _ = (List.ofFn fun i : Fin n => Wires.bits (α := α) m[i]).flatten
    rw [Vector.toList_ofFn, List.flatMap_def, List.map_flatten, List.map_map, List.map_ofFn]
    exact congrArg (fun f => (List.ofFn f).flatten)
      (funext fun i => LawfulWires.bits_constant (α := α) env m[i])

/-! ## Calls -/

/-- **A call whose arguments may be the chip's inputs.** The inputs hold what the arguments
hold, and the relation of the program's specification holds between what the inputs mean and
what the result means. -/
theorem callWhere_spec {I O : Type} [Wires I] [Wires O] [LawfulWires I] [LawfulWires O]
    {program : I → CircuitM O} {R : Wires.Meaning I → Wires.Meaning O → Prop}
    (h : ∀ inputs, Spec (program inputs) fun out env =>
      R (Wires.read env inputs) (Wires.read env out))
    (name : String) (args : I → I) :
    Spec (callWhere (Template.of name program) args) fun r env =>
      Wires.read env r.1 = Wires.read env (args r.1) ∧
        R (Wires.read env r.1) (Wires.read env r.2) := by
  intro c env hl
  have hcall := ((holdsAll_cons env _ _).mp hl).1
  simp only [Entry.Holds] at hcall
  have this : R (Wires.read (env.shift c.frames) (Wires.ofVectors 0 0 : I))
      (Wires.read (env.shift c.frames) (Template.of name program).out) :=
    h (Wires.ofVectors 0 0) (Template.start I) (env.shift c.frames) hcall.2
  show Wires.read env (Wires.shift c.frames (Wires.ofVectors 0 0 : I)) = _ ∧
    R (Wires.read env (Wires.shift c.frames (Wires.ofVectors 0 0 : I)))
      (Wires.read env (Wires.shift c.frames (Template.of name program).out))
  rw [LawfulWires.read_shift, LawfulWires.read_shift]
  exact ⟨LawfulWires.read_inputs env c.frames 0 _ hcall.1, this⟩

/-- **A call whose arguments may be the chip's inputs, of its arguments.** The relation of the
program's specification holds between what the arguments mean and what the result means. -/
theorem callWhere_spec_args {I O : Type} [Wires I] [Wires O] [LawfulWires I] [LawfulWires O]
    {program : I → CircuitM O} {R : Wires.Meaning I → Wires.Meaning O → Prop}
    (h : ∀ inputs, Spec (program inputs) fun out env =>
      R (Wires.read env inputs) (Wires.read env out))
    (name : String) (args : I → I) :
    Spec (callWhere (Template.of name program) args) fun r env =>
      R (Wires.read env (args r.1)) (Wires.read env r.2) :=
  (callWhere_spec h name args).mono fun _ _ hr => hr.1 ▸ hr.2

/-- **A call of a chip.** A relation that a program's specification shows between what its
inputs mean and what its result means holds between what a call's arguments mean and what its
result means. -/
theorem call_spec {I O : Type} [Wires I] [Wires O] [LawfulWires I] [LawfulWires O]
    {program : I → CircuitM O} {R : Wires.Meaning I → Wires.Meaning O → Prop}
    (h : ∀ inputs, Spec (program inputs) fun out env =>
      R (Wires.read env inputs) (Wires.read env out))
    (name : String) (args : I) :
    Spec (call (Template.of name program) args) fun out env =>
      R (Wires.read env args) (Wires.read env out) :=
  Spec.seq (callWhere_spec h name fun _ => args) fun _ =>
    Spec.pure fun _ hr => hr.1 ▸ hr.2

end Arithmetization
