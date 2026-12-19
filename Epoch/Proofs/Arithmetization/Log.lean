import Epoch.Arithmetization.Log
import Epoch.Proofs.Arithmetization.Circuit
import Epoch.Proofs.Arithmetization.Lowering

/-!
# What a log means

An environment gives each variable its bits; a value's bits are its term's, and a log means that
each entry holds: a call's chip constraints hold on its vectors and its input vectors equal the
values passed, and an asserted value is zero. A program's specification says what its result means
in every environment its log holds in (`Spec`), so specifications compose by appending logs
(`Spec.seq`), with no state.

Assembly replays a log into the circuit builder. Its specifications say what the replay builds
(`ReplayInv`, `Entry.Placed`, `Entry.assertions`), which completeness reads, and that the circuit's
constraints make the log hold where the replay placed each call (`assemble_sound`).
-/

namespace Arithmetization

/-! ## The monad -/

@[simp] theorem run_pure {α : Type} (a : α) (c : Counters) :
    (pure a : CircuitM α) c = (a, c, []) := rfl

@[simp] theorem run_bind {α β : Type} (m : CircuitM α) (f : α → CircuitM β) (c : Counters) :
    (m >>= f) c =
      ((f (m c).1 (m c).2.1).1, (f (m c).1 (m c).2.1).2.1,
        (m c).2.2 ++ (f (m c).1 (m c).2.1).2.2) :=
  rfl

instance : LawfulMonad CircuitM := LawfulMonad.mk'
  (id_map := fun x => by
    funext c; show ((x c).1, (x c).2.1, (x c).2.2 ++ []) = x c; simp)
  (pure_bind := fun a f => by
    funext c; show ((f a c).1, (f a c).2.1, [] ++ (f a c).2.2) = f a c; simp)
  (bind_assoc := fun x f g => by
    funext c; simp only [run_bind, List.append_assoc])

/-! ## Meaning -/

/-- The input vectors of call `k` equal the values passed for `segments`, below their
widths. -/
def InputsAre (env : Env) (k : Nat) : (segments : List Segment) → Values segments → Prop
  | [], () => True
  | g :: _, (xs, rest) =>
    (∀ i : Fin g.count, ∀ row < g.width,
      env (.call k g.ids[i]) row = xs[i].term.eval env row) ∧
      InputsAre env k _ rest

mutual
/-- Entry `e` holds in `env`. -/
def Entry.Holds (env : Env) : Entry → Prop
  | .privateInput .. => True
  | .call T k inputs =>
    T.chip.Holds (fun id => env (.call k id)) ∧ InputsAre env k T.interface.inputs inputs
  | .assertZero value => ∀ row < value.width, value.eval env row = false
  | .composite _ entries => Entry.HoldsAll env entries

/-- Every entry of `entries` holds in `env`. -/
def Entry.HoldsAll (env : Env) : List Entry → Prop
  | [] => True
  | e :: es => e.Holds env ∧ Entry.HoldsAll env es
end

@[simp] theorem holdsAll_nil (env : Env) : Entry.HoldsAll env [] = True := by
  simp [Entry.HoldsAll]

theorem holdsAll_append (env : Env) :
    ∀ (l₁ l₂ : List Entry), Entry.HoldsAll env (l₁ ++ l₂) ↔
      Entry.HoldsAll env l₁ ∧ Entry.HoldsAll env l₂
  | [], _ => by simp
  | e :: es, l₂ => by
    simp only [List.cons_append, Entry.HoldsAll, holdsAll_append env es l₂, and_assoc]

/-- **A program's specification**: in every environment its log holds in, from any counters,
`φ` holds of its result. -/
def Spec {α : Type} (prog : CircuitM α) (φ : α → Env → Prop) : Prop :=
  ∀ c env, Entry.HoldsAll env (prog c).2.2 → φ (prog c).1 env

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

/-- **A call of a chip.** Its outputs are a call's output vectors, on which the chip's
constraints hold and whose input vectors equal the values passed. -/
theorem callTyped_spec (T : TypedChip) (inputs : Values T.interface.inputs) :
    Spec (callTyped T inputs) fun outs env => ∃ k, outs = Values.of T.interface.outputs k ∧
      T.chip.Holds (fun id => env (.call k id)) ∧ InputsAre env k T.interface.inputs inputs :=
  fun c _ h => ⟨c.calls, rfl, h.1.1, h.1.2⟩

/-- **An assertion**: the value is zero below its width. -/
theorem assertValueZero_spec {w : Nat} (value : Value w) :
    Spec (assertValueZero value) fun _ env => ∀ row < w, value.term.eval env row = false :=
  fun _ _ h => by have := h.1; simp only [Entry.Holds, value.width_eq] at this; exact this

/-- **A composite chip**: its specification is its body's. -/
theorem composite_spec {α : Type} {name : String} {body : CircuitM α} {φ : α → Env → Prop}
    (h : Spec body φ) : Spec (composite name body) φ :=
  fun c env hl => h c env hl.1

/-- A program run over a list, from an initial result: if each step moves the meaning `μ` of
its result by `next` and shows `Q` of its element, the run moves it by `next` over the list and
shows `Q` of every element. -/
theorem Spec.foldlM_facts {β γ δ : Type} {f : β → γ → CircuitM β} (μ : β → Env → δ)
    (next : Env → δ → γ → δ) (Q : γ → Env → Prop)
    (h : ∀ acc x, Spec (f acc x) fun r env => μ r env = next env (μ acc env) x ∧ Q x env) :
    ∀ (xs : List γ) (init : β), Spec (xs.foldlM f init)
      fun r env => μ r env = xs.foldl (next env) (μ init env) ∧ ∀ x ∈ xs, Q x env
  | [], _ => Spec.pure fun _ => ⟨rfl, fun _ h => absurd h (by simp)⟩
  | x :: xs, init => by
    rw [List.foldlM_cons]
    exact Spec.seq (h init x) fun acc =>
      (Spec.foldlM_facts μ next Q h xs acc).mono fun _ _ hr hacc =>
        ⟨by rw [hr.1, hacc.1, List.foldl_cons], fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hacc.2
          · exact hr.2 y hy⟩

/-- `Spec.foldlM_facts` with no facts: the run moves the meaning `μ` by `next` over the list. -/
theorem Spec.foldlM {β γ δ : Type} {f : β → γ → CircuitM β} (μ : β → Env → δ)
    (next : Env → δ → γ → δ)
    (h : ∀ acc x, Spec (f acc x) fun r env => μ r env = next env (μ acc env) x)
    (xs : List γ) (init : β) :
    Spec (xs.foldlM f init) fun r env => μ r env = xs.foldl (next env) (μ init env) :=
  (Spec.foldlM_facts μ next (fun _ _ => True)
    (fun acc x => (h acc x).mono fun _ _ hr => ⟨hr, trivial⟩) xs init).mono fun _ _ hr => hr.1

/-- A vector of results, each with its specification. -/
theorem Spec.ofFnM {α : Type} :
    ∀ {n : Nat} {f : Fin n → CircuitM α} {φ : Fin n → α → Env → Prop},
    (∀ i, Spec (f i) (φ i)) → Spec (Vector.ofFnM f) fun r env => ∀ i, φ i r[i] env
  | 0, _, _, _ => by rw [Vector.ofFnM_zero]; exact Spec.pure fun _ i => i.elim0
  | n + 1, f, φ, h => by
    rw [Vector.ofFnM_succ]
    refine Spec.seq (Spec.ofFnM fun i => h i.castSucc) fun first =>
      Spec.seq (h (Fin.last n)) fun last => Spec.pure fun env hlast hfirst i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hlast
    · have := hfirst j
      simp only [Fin.getElem_fin, Fin.val_castSucc] at this ⊢
      rw [Vector.getElem_push_lt j.isLt]; exact this

/-! ## Values as words -/

theorem eval_constant (env : Env) (w n row : Nat) :
    (Value.constant w n).term.eval env row = (decide (row < w) && n.testBit row) := by
  simp [Linear.eval, Value.constant, Nat.testBit_mod_two_pow]

theorem wordOf_constant (env : Env) (w n : Nat) :
    wordOf env (Value.constant w n) = BitVec.ofNat w n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  simp [wordOf, eval_constant, hi]

theorem Value.eval_whole (env : Env) (w : Nat) (v : Var) {row : Nat} (h : row < w) :
    (Value.whole w v).term.eval env row = env v row := by
  simp [Linear.eval, Value.whole, Linear.whole, bitAt_whole, h]

/-- Input vectors `ids k` equal to values `xs`: their words are the vectors'. -/
theorem wordsOf_of_inputs {env : Env} {k w n : Nat} {ids : Fin n → Nat} {xs : Vector (Value w) n}
    (h : ∀ i : Fin n, ∀ row < w,
      env (.call k (Vector.ofFn ids)[i]) row = xs[i].term.eval env row) :
    wordsOf env xs = Vector.ofFn fun i => toWord w (env (.call k (ids i))) := by
  apply Vector.ext; intro i hi
  have := h ⟨i, hi⟩
  simp only [Fin.getElem_fin, Vector.getElem_ofFn] at this
  simp only [wordsOf, wordOf, Vector.getElem_ofFn]
  exact toWord_congr fun j hj => (this j hj).symm

/-- An input vector `id` equal to `w`-bit value `x`: its word is the vector's. -/
theorem wordOf_of_input {env : Env} {k w id : Nat} {x : Value w}
    (h : ∀ i : Fin 1, ∀ row < w, env (.call k #v[id][i]) row = #v[x][i].term.eval env row) :
    wordOf env x = toWord w (env (.call k id)) :=
  toWord_congr fun j hj => (h 0 j hj).symm

/-- An input vector `id` equal to bit `x`: its bit is the vector's. -/
theorem bit_of_input {env : Env} {k id : Nat} {x : Value 1}
    (h : ∀ i : Fin 1, ∀ row < 1, env (.call k #v[id][i]) row = #v[x][i].term.eval env row) :
    x.term.eval env 0 = env (.call k id) 0 :=
  (h 0 0 (by decide)).symm

/-- The words of output vectors `ids k` of a call, as values: the vectors'. -/
theorem wordsOf_outputs (env : Env) (k w n : Nat) (ids : Fin n → Nat) :
    wordsOf env (Vector.ofFn fun i : Fin n => Value.whole w (.call k (Vector.ofFn ids)[i])) =
      Vector.ofFn fun i => toWord w (env (.call k (ids i))) := by
  apply Vector.ext; intro i hi
  simp only [wordsOf, wordOf, Vector.getElem_ofFn, Fin.getElem_fin]
  exact toWord_congr fun j hj => by rw [Value.eval_whole _ _ _ hj]


/-! ## Operations on values -/

/-- A placement's slice holds its bits at the sliced rows. -/
theorem Placement.bitAt_slice {S : Type} (val : S → Bits) {p q : Placement S} {low width : Nat}
    (h : p.slice low width = some q) (row : Nat) :
    q.bitAt val row = (decide (row < width) && p.bitAt val (low + row)) := by
  obtain ⟨source, sl, dl, len⟩ := p
  simp only [Placement.slice] at h
  generalize hstart : max dl low = start at h
  generalize hstop : min (dl + len) (low + width) = stop at h
  have hs₁ := Nat.le_max_left dl low
  have hs₂ := Nat.le_max_right dl low
  have hs₃ : max dl low = dl ∨ max dl low = low := by
    rw [Nat.max_def]; split <;> simp
  have ht₁ := Nat.min_le_left (dl + len) (low + width)
  have ht₂ := Nat.min_le_right (dl + len) (low + width)
  have ht₃ : min (dl + len) (low + width) = dl + len ∨ min (dl + len) (low + width) = low + width :=
    by rw [Nat.min_def]; split <;> simp
  rw [hstart] at hs₁ hs₂ hs₃
  rw [hstop] at ht₁ ht₂ ht₃
  split at h
  · cases h
    simp only [Placement.bitAt]
    by_cases hr : start - low ≤ row ∧ row < start - low + (stop - start)
    · have h₁ : row < width := by omega
      have h₂ : dl ≤ low + row ∧ low + row < dl + len := by omega
      simp only [hr, h₁, h₂, decide_true, Bool.true_and]
      rw [show sl + (start - dl) + (row - (start - low)) = sl + (low + row - dl) by omega]
    · simp only [hr, decide_false, Bool.false_and]
      by_cases h₁ : row < width
      · have h₂ : ¬ (dl ≤ low + row ∧ low + row < dl + len) := by omega
        simp [h₂]
      · simp [h₁]
  · cases h

/-- A placement with no slice has no bits at the sliced rows. -/
theorem Placement.bitAt_of_slice_none {S : Type} (val : S → Bits) {p : Placement S}
    {low width : Nat} (h : p.slice low width = none) {row : Nat} (hr : row < width) :
    p.bitAt val (low + row) = false := by
  obtain ⟨source, sl, dl, len⟩ := p
  simp only [Placement.slice] at h
  split at h
  · cases h
  · have : ¬ (dl ≤ low + row ∧ low + row < dl + len) := by omega
    simp [Placement.bitAt, this]

/-- The terms of a slice hold the terms' bits at the sliced rows. -/
theorem termsAt_slice {S : Type} (val : S → Bits) (terms : List (Placement S))
    (low width row : Nat) :
    termsAt val (terms.filterMap (·.slice low width)) row =
      (decide (row < width) && termsAt val terms (low + row)) := by
  induction terms with
  | nil => simp
  | cons p ps ih =>
    rw [List.filterMap_cons, termsAt_cons]
    cases h : p.slice low width with
    | none =>
      simp only [ih]
      by_cases hr : row < width
      · simp [hr, Placement.bitAt_of_slice_none val h hr]
      · simp [hr]
    | some q =>
      rw [termsAt_cons, ih, Placement.bitAt_slice val h]
      cases decide (row < width) <;> simp

/-- A slice holds its value's bits from `low`. -/
theorem eval_slice (env : Env) {w : Nat} (v : Value w) (low width row : Nat) :
    (v.slice low width).term.eval env row =
      (decide (row < width) && v.term.eval env (low + row)) := by
  simp only [Linear.eval, Value.slice, termsAt_slice, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.add_comm row low]
  cases decide (row < width) <;> simp

/-- A slice's word is its value's word's bits from `low`. -/
theorem wordOf_slice (env : Env) {w : Nat} (v : Value w) {low width : Nat}
    (h : low + width ≤ w) :
    wordOf env (v.slice low width) = (wordOf env v).extractLsb' low width := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [wordOf, getLsbD_toWord, eval_slice, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and, show low + i < w by omega]

/-- A XOR of values holds the XOR of their bits. -/
theorem eval_xor (env : Env) {w : Nat} (a b : Value w) (row : Nat) :
    (a.xor b).term.eval env row = (a.term.eval env row ^^ b.term.eval env row) := by
  simp only [Value.xor, Linear.eval, termsAt_append, Nat.testBit_xor]
  cases termsAt env a.term.terms row <;> cases termsAt env b.term.terms row <;>
    cases a.term.constant.testBit row <;> cases b.term.constant.testBit row <;> rfl

theorem wordOf_xor (env : Env) {w : Nat} (a b : Value w) :
    wordOf env (a.xor b) = wordOf env a ^^^ wordOf env b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [wordOf, eval_xor, hi]

/-- A broadcast holds bit 0 of its bit on each of its rows. -/
theorem eval_broadcast (env : Env) (bit : Value 1) (w row : Nat) :
    (bit.broadcast w).term.eval env row = (decide (row < w) && bit.term.eval env 0) := by
  have hterms : ∀ terms : List (Placement Var),
      termsAt env (terms.flatMap fun p =>
        if p.destinationLow = 0 ∧ 0 < p.length then
          (List.range w).map fun r => (⟨p.source, p.sourceLow, r, 1⟩ : Placement Var)
        else []) row = (decide (row < w) && termsAt env terms 0) := by
    intro terms
    induction terms with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, termsAt_append, ih, termsAt_cons]
      obtain ⟨source, sl, dl, len⟩ := p
      by_cases h : dl = 0 ∧ 0 < len
      · simp only [h, and_self, ↓reduceIte]
        have hr : termsAt env ((List.range w).map fun r =>
            (⟨source, sl, r, 1⟩ : Placement Var)) row =
            (decide (row < w) && env source sl) := by
          simp only [termsAt, List.map_map]
          have := xorList_range w 0 row (fun _ => env source sl)
          simp only [Nat.zero_add, Nat.zero_le, true_and] at this
          rw [← this]
          congr 1
          apply List.map_congr_left; intro r _
          simp only [Function.comp, Placement.bitAt]
          by_cases hrr : r = row
          · subst hrr; simp
          · have : ¬ (r ≤ row ∧ row < r + 1) := by omega
            simp [hrr, this]
        rw [hr]
        simp only [Placement.bitAt, Nat.le_refl, Nat.zero_add, h.2, and_self, decide_true,
          Bool.true_and, Nat.sub_zero, Nat.add_zero]
        cases decide (row < w) <;> simp
      · have h' : ¬ (dl ≤ 0 ∧ 0 < dl + len) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        simp only [termsAt_nil, Placement.bitAt, h', decide_false, Bool.false_and,
          Bool.false_xor]
  simp only [Value.broadcast, Linear.eval, hterms]
  by_cases hc : bit.term.constant.testBit 0
  · simp only [hc, ↓reduceIte, Nat.testBit_two_pow_sub_one]
    cases decide (row < w) <;> simp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
    cases decide (row < w) <;> simp

/-! ## Assembling: the log holds in the circuit's witness

`assemble` replays the log through the circuit builder. Its circuit's constraints holding make
every entry hold, in the environment that reads each variable where the replay placed it
(`assemble_sound`). This is proved once, for every program. -/


theorem termsAt_rename {S T : Type} (val : T → Bits) (f : S → T) (ps : List (Placement S))
    (row : Nat) :
    termsAt val (ps.map fun p => { p with source := f p.source }) row =
      termsAt (fun s => val (f s)) ps row := by
  simp only [termsAt, List.map_map]; rfl

/-- Two valuations that agree on the bits each placement reads give the same terms. -/
theorem termsAt_congr {S : Type} {val val' : S → Bits} {ps : List (Placement S)}
    (h : ∀ p ∈ ps, ∀ b < p.sourceLow + p.length, val p.source b = val' p.source b)
    (row : Nat) : termsAt val ps row = termsAt val' ps row := by
  simp only [termsAt]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Placement.bitAt]
  by_cases hw : p.destinationLow ≤ row ∧ row < p.destinationLow + p.length
  · simp only [hw]
    exact h p hp _ (by omega)
  · simp [hw]

/-- A value with its sources read through `f`, evaluated, is the value read through `f`. -/
theorem eval_rename {S T : Type} (val : T → Bits) (f : S → T) (t : Linear S) (row : Nat) :
    (t.map f).eval val row = t.eval (fun v => val (f v)) row := by
  simp only [Linear.eval, Linear.map, termsAt_rename]

/-- Homes that extend `homes` place every call `homes` places as it does. -/
theorem origin_of_prefix {homes H : Homes} (h : homes.toList <+: H.toList) {k id : Nat}
    (hk : k < homes.size) : H.origin (.call k id) = homes.origin (.call k id) := by
  have hx : homes.toList[k]? = some homes[k] := by simp [hk]
  have := getElem?_of_prefix h hx
  simp only [Array.getElem?_toList] at this
  simp [Homes.origin, hk, Array.getElem?_eq_some_iff.mp this |>.1,
    (Array.getElem?_eq_some_iff.mp this).2]

/-- A term that reads only calls `homes` places means the same with homes that extend it. -/
theorem eval_of_prefix (F : CircuitBuilder) (a : Assignment) {homes H : Homes}
    (h : homes.toList <+: H.toList) {t : Term} {privates : Nat}
    (hr : t.Reads homes.size privates = true) (row : Nat) :
    (t.map homes.origin).eval (F.val a) row = t.eval (envOf F a H) row := by
  rw [eval_rename]
  simp only [Linear.eval]
  congr 1
  refine termsAt_congr (fun p hp b _ => congrFun ?_ b) row
  have := List.all_eq_true.mp hr p hp
  simp only [envOf]
  cases hs : p.source with
  | call k id =>
    rw [hs] at this
    rw [origin_of_prefix h (by simpa using this)]
  | privateInput id | publicValue id => rfl

/-- Values for segments have the segments' widths, flattened. -/
theorem widths_terms : ∀ {segments : List Segment} (inputs : Values segments),
    inputs.terms.map (·.width) = (Segment.flatten segments).map Prod.snd
  | [], () => rfl
  | g :: _, (xs, rest) => by
    have ih := widths_terms rest
    simp only [Values.terms, Segment.flatten, List.flatMap_cons, List.map_append,
      List.map_map] at ih ⊢
    rw [ih]
    congr 1
    apply List.ext_getElem (by simp)
    intro k _ _
    simp [Value.width_eq]

/-- Values related one by one to segments' vectors, flattened, are related segment by
segment. -/
theorem inputsAre_of_flatten (env : Env) (k : Nat) :
    ∀ {segments : List Segment} (inputs : Values segments),
      Forall₂ (fun (p : Nat × Nat) (t : Term) =>
          ∀ row < p.2, env (.call k p.1) row = t.eval env row)
        (Segment.flatten segments) inputs.terms → InputsAre env k segments inputs
  | [], (), _ => trivial
  | g :: _, (xs, rest), h => by
    simp only [Segment.flatten, List.flatMap_cons, Values.terms] at h
    obtain ⟨h₁, h₂⟩ := h.split (by simp)
    refine ⟨fun i => ?_, inputsAre_of_flatten env k rest h₂⟩
    have := h₁.getElem i (by simp) (by simp)
    simpa using this

/-- A typed chip's inputs, with their widths, are its interface's, in order. -/
theorem TypedChip.inputs_flatten (T : TypedChip) :
    T.chip.inputs.map (fun n => (n.id, T.chip.committedWidth n.id)) =
      Segment.flatten T.interface.inputs := T.sound.1

/-- The number of inputs of a typed chip is its interface's. -/
theorem terms_length (T : TypedChip) (inputs : Values T.interface.inputs) :
    inputs.terms.length = T.chip.inputs.length := by
  have := congrArg List.length (widths_terms inputs)
  simp only [List.length_map] at this
  rw [this]
  simpa using (congrArg List.length T.inputs_flatten).symm

/-- Input `i` of a typed chip, in its interface: its vector and the vector's width. -/
theorem flatten_inputs (T : TypedChip) {i : Nat} (hi : i < T.chip.inputs.length) :
    (Segment.flatten T.interface.inputs)[i]'(by
        rw [← (congrArg List.length T.inputs_flatten)]; simpa using hi) =
      (T.chip.inputs[i].id, T.chip.committedWidth T.chip.inputs[i].id) := by
  simp only [← T.inputs_flatten, List.getElem_map]

/-- What a call input's term is: input `i` of a call takes term `i`, of its vector's width. -/
theorem input_term_width (T : TypedChip) (inputs : Values T.interface.inputs) {i : Nat}
    (hi : i < T.chip.inputs.length) :
    (inputs.terms[i]'(by rw [terms_length]; exact hi)).width =
      T.chip.committedWidth T.chip.inputs[i].id := by
  have := congrArg (·[i]?) (widths_terms inputs)
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by rw [terms_length]; exact hi), List.getElem?_eq_getElem
    (by rw [← (congrArg List.length T.inputs_flatten)]; simpa using hi),
    flatten_inputs T hi] at this
  simpa using this

/-- A term that reads only calls `homes` places is renamed alike by homes that extend it. -/
theorem rename_of_prefix {homes H : Homes} (h : homes.toList <+: H.toList) {t : Term}
    {privates : Nat} (hr : t.Reads homes.size privates = true) :
    t.map H.origin = t.map homes.origin := by
  simp only [Linear.map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have := List.all_eq_true.mp hr p hp
  cases hsrc : p.source with
  | call k id =>
    rw [hsrc] at this; simp only [decide_eq_true_eq] at this
    simp [origin_of_prefix h this]
  | privateInput id | publicValue id => simp [Homes.origin]

/-- A committed vector of a typed chip is at most 64 bits. -/
theorem committedWidth_le (T : TypedChip) (id : Nat) : T.chip.committedWidth id ≤ 64 := by
  unfold Chip.committedWidth
  rcases Nat.lt_or_ge id T.chip.committedWidths.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact of_decide_eq_true (List.all_eq_true.mp T.sound.2.2 _ (List.getElem_mem h))
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; simp

/-! ## What the replay builds

Beside what the circuit means, the replay's specifications say what it builds, which
completeness (`Epoch/Proofs/Arithmetization/AssemblyCompleteness.lean`) reads: each call's
invocation, in its chip's region, with its inputs' sources; every invocation some call's, in call
order; and every private input living in an input of a call that takes it whole. -/

/-- What the circuit builder holds while a log is replayed into it, with `homes` where each call
so far lives: its invocations are the calls', in call order, each once, every region's chip is
`P`, and every private input lives in a call input whose source is that private input. Soundness
takes `P` true of every chip; completeness takes it to be well-formedness. -/
structure ReplayInv (P : Chip → Prop) (s : CircuitBuilder) (homes : Homes) : Prop where
  wf      : s.WF
  order   : s.invocationOrder.toList = homes.toList
  inRange : ∀ p ∈ homes.toList, p.1 < s.regions.size ∧ p.2 < (s.regions[p.1]!).invocations
  covered : ∀ r inv, r < s.regions.size → inv < (s.regions[r]!).invocations →
    (r, inv) ∈ homes.toList
  nodup   : homes.toList.Nodup
  chips   : ∀ r < s.regions.size, P (s.regions[r]!).chip
  homeOK  : ∀ id home, s.home? id = some home → home.region < s.regions.size ∧
    ∃ i, ∃ (hi : i < (s.regions[home.region]!).chip.inputs.length),
      home.committed = (s.regions[home.region]!).chip.inputs[i].id ∧
      (s.regions[home.region]!).inputSources[home.invocation *
        (s.regions[home.region]!).chip.inputs.length + i]? = some (.privateInput id)

theorem replayInv_empty (P : Chip → Prop) : ReplayInv P {} #[] where
  wf := fun _ h => absurd h (by simp)
  order := rfl
  inRange := fun _ h => absurd h (by simp)
  covered := fun _ _ h => absurd h (by simp)
  nodup := List.nodup_nil
  chips := fun _ h => absurd h (by simp)
  homeOK := fun id _ h => by simp [CircuitBuilder.home?] at h

/-- The replay's invariant holds in a state with the same regions and call order, where private
inputs live only where they did. -/
theorem ReplayInv.congr {P : Chip → Prop} {s t : CircuitBuilder} {homes : Homes}
    (h : ReplayInv P s homes)
    (hr : t.regions = s.regions) (hio : t.invocationOrder = s.invocationOrder)
    (hhome : ∀ id home, t.home? id = some home → s.home? id = some home) :
    ReplayInv P t homes := by
  refine ⟨fun r hr' => ?_, by rw [hio]; exact h.order, fun p hp => ?_, fun r inv hr' hinv => ?_,
    h.nodup, fun r hr' => ?_, fun id home hh => ?_⟩
  · rw [hr] at hr' ⊢; exact h.wf r hr'
  · rw [hr]; exact h.inRange p hp
  · rw [hr] at hr' hinv; exact h.covered r inv hr' hinv
  · rw [hr] at hr' ⊢; exact h.chips r hr'
  · rw [hr]; exact h.homeOK id home (hhome id home hh)

/-- A home's input source, in a state the builder grows into. -/
theorem homeOK_grow {s t : CircuitBuilder} (hG : s.Grows t) {id : Nat} {home : InvocationVector}
    (h : home.region < s.regions.size ∧
      ∃ i, ∃ (hi : i < (s.regions[home.region]!).chip.inputs.length),
        home.committed = (s.regions[home.region]!).chip.inputs[i].id ∧
        (s.regions[home.region]!).inputSources[home.invocation *
          (s.regions[home.region]!).chip.inputs.length + i]? = some (.privateInput id)) :
    home.region < t.regions.size ∧
      ∃ i, ∃ (hi : i < (t.regions[home.region]!).chip.inputs.length),
        home.committed = (t.regions[home.region]!).chip.inputs[i].id ∧
        (t.regions[home.region]!).inputSources[home.invocation *
          (t.regions[home.region]!).chip.inputs.length + i]? = some (.privateInput id) := by
  obtain ⟨hr, i, hi, hc, hsrc⟩ := h
  obtain ⟨hchip, -, hpre⟩ := hG.region _ hr
  refine ⟨Nat.lt_of_lt_of_le hr hG.regions, i, by rw [hchip]; exact hi, by simp [hchip, hc], ?_⟩
  rw [hchip, ← Array.getElem?_toList]
  exact getElem?_of_prefix hpre (by rw [Array.getElem?_toList]; exact hsrc)

/-- Call `k` of chip `T` with `inputs` lives, under any homes extending `H`, in an invocation of a
region of its chip whose input sources are what it passes. -/
def CallPlaced (t : CircuitBuilder) (H : Homes) (T : TypedChip) (k : Nat)
    (inputs : Values T.interface.inputs) : Prop :=
  ∀ H' : Homes, H.toList <+: H'.toList → ∃ r inv, H'.toList[k]? = some (r, inv) ∧
    r < t.regions.size ∧ (t.regions[r]!).chip = T.chip ∧
    ∀ i (h₁ : i < T.chip.inputs.length) (h₂ : i < inputs.terms.length), ∃ src,
      (t.regions[r]!).inputSources[inv * T.chip.inputs.length + i]? = some src ∧
      SourceOf t ⟨r, inv, T.chip.inputs[i].id⟩ (inputs.terms[i].map H'.origin) src

theorem CallPlaced.grow {t F : CircuitBuilder} {H H₂ : Homes} {T : TypedChip} {k : Nat}
    {inputs : Values T.interface.inputs} (h : CallPlaced t H T k inputs) (hG : t.Grows F)
    (hH : H.toList <+: H₂.toList) : CallPlaced F H₂ T k inputs := by
  intro H' hH'
  obtain ⟨r, inv, hk, hr, hchip, hsrc⟩ := h H' (hH.trans hH')
  obtain ⟨hc, -, hpre⟩ := hG.region r hr
  refine ⟨r, inv, hk, Nat.lt_of_lt_of_le hr hG.regions, by rw [hc]; exact hchip,
    fun i h₁ h₂ => ?_⟩
  obtain ⟨src, hidx, hs⟩ := hsrc i h₁ h₂
  refine ⟨src, ?_, SourceOf.grow hG.homes hs⟩
  rw [← Array.getElem?_toList]
  exact getElem?_of_prefix hpre (by rw [Array.getElem?_toList]; exact hidx)

mutual
/-- Every call of entry `e` lives as `CallPlaced` says. -/
def Entry.Placed (t : CircuitBuilder) (H : Homes) : Entry → Prop
  | .privateInput .. => True
  | .call T k inputs => CallPlaced t H T k inputs
  | .assertZero _ => True
  | .composite _ entries => Entry.PlacedAll t H entries

/-- Every call of `entries` lives as `CallPlaced` says. -/
def Entry.PlacedAll (t : CircuitBuilder) (H : Homes) : List Entry → Prop
  | [] => True
  | e :: es => e.Placed t H ∧ Entry.PlacedAll t H es
end

mutual
theorem Entry.Placed.grow {t F : CircuitBuilder} {H H₂ : Homes} (hG : t.Grows F)
    (hH : H.toList <+: H₂.toList) : ∀ e : Entry, e.Placed t H → e.Placed F H₂
  | .privateInput .., _ => trivial
  | .call .., h => CallPlaced.grow h hG hH
  | .assertZero _, _ => trivial
  | .composite _ entries, h => Entry.PlacedAll.grow hG hH entries h

theorem Entry.PlacedAll.grow {t F : CircuitBuilder} {H H₂ : Homes} (hG : t.Grows F)
    (hH : H.toList <+: H₂.toList) : ∀ es : List Entry, Entry.PlacedAll t H es →
      Entry.PlacedAll F H₂ es
  | [], _ => trivial
  | e :: es, h => ⟨Entry.Placed.grow hG hH e h.1, Entry.PlacedAll.grow hG hH es h.2⟩
end

mutual
/-- The values entry `e` asserts are zero. -/
def Entry.assertions : Entry → List Term
  | .privateInput .. | .call .. => []
  | .assertZero value => [value]
  | .composite _ entries => Entry.assertionsAll entries

/-- `Entry.assertions`, over a list. -/
def Entry.assertionsAll : List Entry → List Term
  | [] => []
  | e :: es => e.assertions ++ Entry.assertionsAll es
end

/-! ## Replaying a log -/

/-- **A replayed call**, after calls living as `homes` says: its home is the next invocation of
its chip's region, whose inputs' sources are what it passes, and the replay's invariant holds
with it added. The chip's constraints hold on that invocation, whose input vectors equal
`inputs`. -/
theorem replayCall_spec (P : Chip → Prop) (homes : Homes) (T : TypedChip) (hT : P T.chip)
    (inputs : List LinearExpression) (hlen : inputs.length = T.chip.inputs.length)
    (hw : ∀ k (h₁ : k < T.chip.inputs.length) (h₂ : k < inputs.length),
      inputs[k].width = T.chip.committedWidth T.chip.inputs[k].id) :
    AssemblySpec (ReplayInv P · homes) (replayCall T inputs)
      (fun s home t => ReplayInv P t (homes.push home) ∧ t.publicOutputs = s.publicOutputs ∧
        t.publicWidths = s.publicWidths ∧ t.assertions = s.assertions ∧
        t.privateInputs.size = s.privateInputs.size ∧
        home.1 < t.regions.size ∧ (t.regions[home.1]!).chip = T.chip ∧
        ∀ k (h₁ : k < T.chip.inputs.length) (h₂ : k < inputs.length), ∃ src,
          (t.regions[home.1]!).inputSources[home.2 * T.chip.inputs.length + k]? = some src ∧
          SourceOf t ⟨home.1, home.2, T.chip.inputs[k].id⟩ inputs[k] src)
      (fun home F a => T.chip.Holds (fun id => a.vec ⟨home.1, home.2, id⟩) ∧
        ∀ k (h₁ : k < T.chip.inputs.length) (h₂ : k < inputs.length), ∀ row < 64,
          row < T.chip.committedWidth T.chip.inputs[k].id →
          a.vec ⟨home.1, home.2, T.chip.inputs[k].id⟩ row = F.eval a inputs[k] row) := by
  refine Logic.Spec.intro fun s wf h => ?_
  unfold replayCall
  refine Logic.step (regionOf_spec T) wf trivial
    fun region t wf hG₁ ⟨hr, hchip, hpi₁, hpw₁, hpo₁, hio₁, ha₁, hold, hnew⟩ => ?_
  -- The invariant holds with the region found or added, which has no invocations if added.
  have h₁ : ReplayInv P t homes := by
    refine ⟨wf, by rw [hio₁]; exact h.order, fun p hp => ?_, fun r inv hr' hinv => ?_, h.nodup,
      fun r hr' => ?_, fun id home hh => ?_⟩
    · obtain ⟨h1, h2⟩ := h.inRange p hp
      exact ⟨Nat.lt_of_lt_of_le h1 hG₁.regions, by rw [hold _ h1]; exact h2⟩
    · by_cases hlt : r < s.regions.size
      · rw [hold r hlt] at hinv; exact h.covered r inv hlt hinv
      · rw [(hnew r (by omega) hr').2] at hinv; omega
    · by_cases hlt : r < s.regions.size
      · rw [hold r hlt]; exact h.chips r hlt
      · rw [(hnew r (by omega) hr').1]; exact hT
    · simp only [CircuitBuilder.home?, hpi₁] at hh
      obtain ⟨hr', rest⟩ := h.homeOK id home hh
      exact ⟨Nat.lt_of_lt_of_le hr' hG₁.regions, by rw [hold _ hr']; exact rest⟩
  have hget : t.regions.getD region default = t.regions[region]! := by
    rw [getElem!_pos t.regions region hr]; simp [Array.getD, hr]
  show circuitLogic.Post t _ _ _ ((Internal.callRegion region inputs >>= fun _ =>
      pure (region, (t.regions.getD region default).invocations)).run t)
  rw [hget]
  refine Logic.step (call_spec t region T.chip inputs hr hchip _ rfl hlen hw) wf rfl
    fun _ u wf hG ⟨hsize, hcount, hio, hpo, hpw, ha, hpi, hsrc, hback⟩ => ?_
  have hchip' : ∀ r < t.regions.size, (u.regions[r]!).chip = (t.regions[r]!).chip :=
    fun r hr' => (hG.region r hr').1
  have hmono : ∀ r : Nat, (t.regions[r]!).invocations ≤ (u.regions[r]!).invocations :=
      fun r => by
    rw [hcount r]
    by_cases hre : r = region
    · subst hre; simp
    · simp [hre]
  refine Logic.done wf ⟨⟨wf, ?_, fun p hp => ?_, fun r i hr' hi => ?_, ?_, fun r hr' => ?_,
    fun id home hh => ?_⟩, hpo.trans hpo₁, hpw.trans hpw₁, ha.trans ha₁, by rw [hpi, hpi₁],
    by rw [hsize]; exact hr, by rw [hchip' _ hr]; exact hchip, hsrc⟩
    fun _ _ _ _ _ ⟨hholds, hinputs⟩ => ⟨hholds, hinputs⟩
  · rw [hio, Array.toList_push, h₁.order, Array.toList_push]
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨h1, h2⟩ := h₁.inRange p hp
      exact ⟨by rw [hsize]; exact h1, Nat.lt_of_lt_of_le h2 (hmono _)⟩
    · refine ⟨by rw [hsize]; exact hr, ?_⟩
      rw [hcount region]; simp
  · rw [Array.toList_push, List.mem_append, List.mem_singleton]
    rw [hsize] at hr'
    rw [hcount r] at hi
    by_cases hre : r = region
    · subst hre
      simp only [↓reduceIte] at hi
      rcases Nat.lt_or_ge i (t.regions[r]!).invocations with hlt | hge
      · exact .inl (h₁.covered r i hr' hlt)
      · exact .inr (by rw [show i = (t.regions[r]!).invocations by omega])
    · simp only [hre, ↓reduceIte] at hi
      exact .inl (h₁.covered r i hr' hi)
  · rw [Array.toList_push, List.nodup_append]
    refine ⟨h₁.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    intro hxy
    subst hxy
    have := (h₁.inRange _ hx).2
    simp only at this
    omega
  · rw [hsize] at hr'; rw [hchip' r hr']; exact h₁.chips r hr'
  · rcases hback id home hh with hold | ⟨k, hk, rfl, hsrc⟩
    · exact homeOK_grow hG (h₁.homeOK id home hold)
    · refine ⟨by rw [hsize]; exact hr, k, by rw [hchip' _ hr, hchip]; exact hk, by
        simp only [hchip' _ hr, hchip], ?_⟩
      simp only [hchip' _ hr, hchip]; exact hsrc

mutual
/-- Every chip entry `e` calls satisfies `P`. -/
def Entry.ChipsSatisfy (P : Chip → Prop) : Entry → Prop
  | .privateInput .. => True
  | .call T _ _ => P T.chip
  | .assertZero _ => True
  | .composite _ entries => Entry.ChipsSatisfyAll P entries

/-- Every chip `entries` call satisfies `P`. -/
def Entry.ChipsSatisfyAll (P : Chip → Prop) : List Entry → Prop
  | [] => True
  | e :: es => e.ChipsSatisfy P ∧ Entry.ChipsSatisfyAll P es
end

mutual
/-- Every chip satisfies what is true of every chip. -/
theorem Entry.chipsSatisfy_true : ∀ e : Entry, e.ChipsSatisfy fun _ => True
  | .privateInput .. => trivial
  | .call .. => trivial
  | .assertZero _ => trivial
  | .composite _ entries => Entry.chipsSatisfyAll_true entries

theorem Entry.chipsSatisfyAll_true : ∀ es : List Entry, Entry.ChipsSatisfyAll (fun _ => True) es
  | [] => trivial
  | e :: es => ⟨Entry.chipsSatisfy_true e, Entry.chipsSatisfyAll_true es⟩
end

mutual
/-- **Replaying an entry.** From counters `c`, an entry numbered as it comes is made in the
circuit builder so that, with every later placement of calls, it holds; the replay's invariant
holds after it, each call it makes lives as `CallPlaced` says, and the values it asserts are the
next assertions. -/
theorem replay_spec (P : Chip → Prop) : ∀ (entry : Entry) (homes : Homes) (c c' : Counters),
    entry.numbered c = some c' → entry.ChipsSatisfy P →
    AssemblySpec (fun s => c.calls = homes.size ∧ c.privateInputs = s.privateInputs.size ∧
        ReplayInv P s homes)
      (entry.replay homes)
      (fun s homes' t => c'.calls = homes'.size ∧ c'.privateInputs = t.privateInputs.size ∧
        homes.toList <+: homes'.toList ∧ t.publicWidths = s.publicWidths ∧
        ReplayInv P t homes' ∧ t.publicOutputs = s.publicOutputs ∧ entry.Placed t homes' ∧
        ∀ H : Homes, homes'.toList <+: H.toList → t.assertions.toList =
          s.assertions.toList ++ entry.assertions.map (·.map H.origin))
      (fun homes' F a => ∀ H : Homes, homes'.toList <+: H.toList → entry.Holds (envOf F a H))
  | .privateInput id w _, homes, c, c', h, _ => by
    simp only [Entry.numbered] at h
    split at h
    case isFalse => cases h
    case isTrue hid =>
    cases h
    refine Logic.Spec.intro fun s wf ⟨hc, hp, hinv⟩ => ?_
    simp only [Entry.replay]
    refine Logic.step (Internal.privateInput_spec w) wf trivial
      fun _ t wf _ ⟨hr, hio, hpo, hpw, ha, ht, hback⟩ => ?_
    exact Logic.done wf ⟨hc, by rw [ht, hid, hp], List.prefix_refl _, hpw,
      hinv.congr hr hio hback, hpo, trivial, fun _ _ => by simp [ha, Entry.assertions]⟩
      fun _ _ _ _ _ _ _ => trivial
  | .call T k inputs, homes, c, c', h, hT => by
    simp only [Entry.numbered] at h
    split at h
    case isFalse => cases h
    case isTrue hk =>
    cases h
    obtain ⟨hk, hreads⟩ := hk
    refine Logic.Spec.intro fun s wf ⟨hc, hp, hinv⟩ => ?_
    simp only [Entry.replay]
    have hlen := terms_length T inputs
    have hcall := replayCall_spec P homes T hT (inputs.terms.map (·.map homes.origin))
      (by rw [List.length_map, hlen]) fun i h₁ _ => by
        rw [List.getElem_map]; exact input_term_width T inputs h₁
    refine Logic.step hcall wf hinv
      fun home t wf _ ⟨hinv', hpo, hP, ha, hS, hr, hchip, hsrc⟩ => ?_
    refine Logic.done wf ⟨by simp [hk, hc], by rw [hS, hp], by simp, hP, hinv', hpo,
      fun H' hH' => ?_, fun _ _ => by simp [ha, Entry.assertions]⟩
      fun F a _ _ ⟨hholds, hinputs⟩ H hH => ?_
    · -- Call `k` lives in the invocation the replay made, whose sources are what it passes.
      have hkH : H'.toList[k]? = some home := getElem?_of_prefix hH' (by simp [hk, hc])
      refine ⟨home.1, home.2, hkH, hr, hchip, fun i h₁ h₂ => ?_⟩
      obtain ⟨src, hidx, hs⟩ := hsrc i h₁ (by simpa using h₂)
      refine ⟨src, hidx, ?_⟩
      have hpre : homes.toList <+: H'.toList :=
        (List.prefix_append _ _).trans (by simpa using hH')
      have hr' := List.all_eq_true.mp hreads _ (List.getElem_mem h₂)
      rw [hc] at hr'
      rw [rename_of_prefix hpre hr']
      simpa using hs
    -- Call `k` lives where the replay placed it.
    have hhome : ∀ id, envOf F a H (.call k id) = a.vec ⟨home.1, home.2, id⟩ := by
      intro id
      have hpush : (homes.push home).toList[homes.size]? = some home := by simp
      have := getElem?_of_prefix hH hpush
      simp only [Array.getElem?_toList] at this
      simp only [envOf, Homes.origin, Array.getD_eq_getD_getElem?, hk, hc, this, Option.getD_some]
      rfl
    have hpre : homes.toList <+: H.toList :=
      (List.prefix_append _ _).trans (by simpa using hH)
    refine ⟨by simpa only [hhome] using hholds, inputsAre_of_flatten _ k inputs
      (forall₂_of_getElem (by simpa [hlen] using (congrArg List.length T.inputs_flatten).symm)
        fun i h₁ h₂ => ?_)⟩
    intro row hrow
    have hi : i < T.chip.inputs.length := by rw [← hlen]; exact h₂
    rw [flatten_inputs T hi] at hrow ⊢
    rw [hhome, hinputs i hi (by simpa using h₂) row (by
      have := committedWidth_le T T.chip.inputs[i].id; omega) hrow]
    simp only [List.getElem_map]
    have hr := List.all_eq_true.mp hreads _
      (List.getElem_mem (l := inputs.terms) (by simpa using h₂))
    rw [hc] at hr
    exact eval_of_prefix F a hpre hr row
  | .assertZero value, homes, c, c', h, _ => by
    simp only [Entry.numbered] at h
    split at h
    case isFalse => cases h
    case isTrue hr =>
    cases h
    refine Logic.Spec.intro fun s wf ⟨hc, hp, hinv⟩ => ?_
    simp only [Entry.replay]
    refine Logic.step (Internal.assertValueZero_spec _) wf trivial fun _ t wf _ ht => ?_
    subst ht
    refine Logic.done wf ⟨hc, hp, List.prefix_refl _, rfl, hinv.congr rfl rfl fun _ _ h => h, rfl,
      trivial, fun H hH => ?_⟩ fun F a _ _ hz H hH row hrow => ?_
    · simp [Entry.assertions, rename_of_prefix hH (by rw [← hc]; exact hr.2)]
    rw [← eval_of_prefix F a hH (by rw [← hc]; exact hr.2) row]
    exact hz row (by omega)
  | .composite _ entries, homes, c, c', h, hT => by
    simp only [Entry.numbered] at h
    simp only [Entry.replay]
    exact replayAll_spec P entries homes c c' h hT

/-- `replay_spec`, over a list. -/
theorem replayAll_spec (P : Chip → Prop) : ∀ (entries : List Entry) (homes : Homes)
    (c c' : Counters), Entry.numberedAll c entries = some c' → Entry.ChipsSatisfyAll P entries →
    AssemblySpec (fun s => c.calls = homes.size ∧ c.privateInputs = s.privateInputs.size ∧
        ReplayInv P s homes)
      (Entry.replayAll homes entries)
      (fun s homes' t => c'.calls = homes'.size ∧ c'.privateInputs = t.privateInputs.size ∧
        homes.toList <+: homes'.toList ∧ t.publicWidths = s.publicWidths ∧
        ReplayInv P t homes' ∧ t.publicOutputs = s.publicOutputs ∧
        Entry.PlacedAll t homes' entries ∧
        ∀ H : Homes, homes'.toList <+: H.toList → t.assertions.toList =
          s.assertions.toList ++ (Entry.assertionsAll entries).map (·.map H.origin))
      (fun homes' F a => ∀ H : Homes, homes'.toList <+: H.toList →
        Entry.HoldsAll (envOf F a H) entries)
  | [], homes, c, c', h, _ => by
    simp only [Entry.numberedAll, Option.some.injEq] at h
    subst h
    refine Logic.Spec.intro fun s wf ⟨hc, hp, hinv⟩ => ?_
    exact Logic.done wf ⟨hc, hp, List.prefix_refl _, rfl, hinv, rfl, trivial,
      fun _ _ => by simp [Entry.assertionsAll]⟩ fun _ _ _ _ _ _ => trivial
  | entry :: entries, homes, c, c', h, hT => by
    simp only [Entry.numberedAll] at h
    cases h₁ : entry.numbered c with
    | none => rw [h₁] at h; cases h
    | some c₁ =>
    rw [h₁] at h
    simp only [Option.bind_some] at h
    refine Logic.Spec.intro fun s wf hp => ?_
    simp only [Entry.replayAll]
    refine Logic.step (replay_spec P entry homes c c₁ h₁ hT.1) wf hp
      fun homes₁ t wf _ ⟨hc₁, hp₁, hpre₁, hpw₁, hinv₁, hpo₁, hpl₁, ha₁⟩ => ?_
    refine Logic.last (replayAll_spec P entries homes₁ c₁ c' h hT.2) wf ⟨hc₁, hp₁, hinv₁⟩
      fun homes' u wf hG ⟨hc', hp', hpre', hpw', hinv', hpo', hpl', ha'⟩ =>
        ⟨⟨hc', hp', hpre₁.trans hpre', hpw'.trans hpw₁, hinv', hpo'.trans hpo₁,
          ⟨Entry.Placed.grow hG hpre' entry hpl₁, hpl'⟩, fun H hH => by
            simp [ha' H hH, ha₁ H (hpre'.trans hH), Entry.assertionsAll]⟩,
        fun F a _ _ hfirst hrest H hH => ⟨hfirst H (hpre'.trans hH), hrest H hH⟩⟩
end

/-- **Publishing**, after `n` public values: each term becomes the next public value, whose word
is its value's, and nothing else changes. -/
theorem publishAll_spec (homes : Homes) :
    ∀ (ts : List Term) (n : Nat), (∀ t ∈ ts, t.width ≤ 64) →
      AssemblySpec (·.publicWidths.size = n) (publishAll homes ts)
        (fun s _ t => t.publicWidths = s.publicWidths ++ (ts.map (·.width)).toArray ∧
          t.publicOutputs.toList = s.publicOutputs.toList ++
            ts.zipIdx.map (fun (x, j) => (n + j, x.map homes.origin)) ∧
          t.regions = s.regions ∧ t.invocationOrder = s.invocationOrder ∧
          t.privateInputs = s.privateInputs ∧ t.assertions = s.assertions)
        (fun _ F a => ∀ j (h : j < ts.length), toWord ts[j].width (a.pubBits (n + j)) =
          toWord ts[j].width (F.eval a (ts[j].map homes.origin)))
  | [], n, _ => by
    refine Logic.Spec.intro fun s wf _ => ?_
    exact Logic.done wf ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩
      fun _ _ _ _ j h => absurd h (by simp)
  | t :: ts, n, hw => by
    refine Logic.Spec.intro fun s wf hn => ?_
    simp only [publishAll]
    refine Logic.step (Internal.publish_spec n (t.map homes.origin) (hw t (by simp))) wf hn
      fun _ u wf _ ⟨hpw, hpo, hr, hio, hpi, ha⟩ => ?_
    refine Logic.last (publishAll_spec homes ts (n + 1) fun t' h => hw t' (by simp [h])) wf
      (by rw [hpw, Array.size_push, hn]) fun _ v wf _ ⟨hpw', hpo', hr', hio', hpi', ha'⟩ =>
        ⟨⟨by apply Array.toList_inj.mp; simp [hpw', hpw]; rfl, ?_, hr'.trans hr, hio'.trans hio,
          hpi'.trans hpi, ha'.trans ha⟩, fun F a _ _ hfirst hrest j hj => ?_⟩
    · rw [hpo', hpo]
      simp only [Array.toList_push, List.append_assoc, List.zipIdx_cons, List.map_cons,
        List.cons_append, List.nil_append, Nat.add_zero]
      congr 2
      rw [List.zipIdx_succ, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1]
    · cases j with
      | zero => exact hfirst
      | succ j =>
        have := hrest j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem errors_of_lower {S : Circuit} {C : R1CS.ChipSystem} (h : S.lower = some C) :
    S.errors = [] := by
  unfold Circuit.lower at h
  by_cases hfit : S.privatesHomed = true ∧ S.errors.isEmpty = true ∧
      S.regions.all (·.chip.RowsFit) = true
  · exact List.isEmpty_iff.mp hfit.2.1
  · simp only [hfit, ↓reduceIte, reduceCtorEq] at h

theorem privatesHomed_of_lower {S : Circuit} {C : R1CS.ChipSystem} (h : S.lower = some C) :
    S.privatesHomed = true := by
  unfold Circuit.lower at h
  by_cases hfit : S.privatesHomed = true ∧ S.errors.isEmpty = true ∧
      S.regions.all (·.chip.RowsFit) = true
  · exact hfit.1
  · simp only [hfit, ↓reduceIte, reduceCtorEq] at h

/-- A log whose circuit lowers is numbered as it comes, its public values fit and read only what
the log makes, and its terms read only public values that are public inputs. -/
theorem log_of_lower {α : Type} {program : CircuitM α} {publics : α → List Term}
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C) :
    ∃ c, Entry.numberedAll {} (program {}).2.2 = some c ∧
      (∀ t ∈ publics (program {}).1, t.width ≤ 64 ∧ t.Reads c.calls c.privateInputs = true) ∧
      ∀ t ∈ Entry.termsAll (program {}).2.2 ++ publics (program {}).1,
        t.ReadsPublicInputs (publics (program {}).1) = true := by
  have herr := errors_of_lower hC
  simp only [assemble, List.append_eq_nil_iff] at herr
  obtain ⟨hlog, -⟩ := herr
  unfold logErrors at hlog
  cases hnum : Entry.numberedAll {} (program {}).2.2 with
  | none => simp [hnum] at hlog
  | some c =>
  simp only [hnum] at hlog
  split at hlog
  case isFalse => simp at hlog
  case isTrue hpub =>
  split at hlog
  case isFalse => simp at hlog
  case isTrue hin =>
  refine ⟨c, rfl, fun t ht => ?_, fun t ht => List.all_eq_true.mp hin t ht⟩
  have := List.all_eq_true.mp hpub t ht
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

/-- **The replay, then the publishing**, from the empty circuit: the circuit's public outputs are
the terms, renamed to where calls live, and it is built as the replay builds. -/
theorem replayProgram_spec (P : Chip → Prop) (log : List Entry) (ts : List Term) {c : Counters}
    (hnum : Entry.numberedAll {} log = some c) (hchips : Entry.ChipsSatisfyAll P log)
    (hw : ∀ t ∈ ts, t.width ≤ 64) :
    AssemblySpec (· = {}) (replayProgram log ts)
      (fun _ homes t => t.publicWidths = (ts.map (·.width)).toArray ∧
        t.publicOutputs.toList = ts.zipIdx.map (fun (x, j) => (j, x.map homes.origin)) ∧
        c.calls = homes.size ∧ c.privateInputs = t.privateInputs.size ∧ ReplayInv P t homes ∧
        Entry.PlacedAll t homes log ∧
        t.assertions.toList = (Entry.assertionsAll log).map (·.map homes.origin))
      (fun homes F a => (∀ H : Homes, homes.toList <+: H.toList →
          Entry.HoldsAll (envOf F a H) log) ∧
        ∀ j (h : j < ts.length), toWord ts[j].width (a.pubBits j) =
          toWord ts[j].width (F.eval a (ts[j].map homes.origin))) := by
  unfold replayProgram
  refine Logic.Spec.intro fun s wf hs => ?_
  subst hs
  refine Logic.step (replayAll_spec P log #[] {} c hnum hchips) wf ⟨rfl, rfl, replayInv_empty P⟩
    fun homes t wf _ ⟨hc, hp, _, hpw, hinv, hpo, hpl, ha⟩ => ?_
  refine Logic.step (publishAll_spec homes ts 0 hw) wf (by rw [hpw]; rfl)
    fun _ u wf hG ⟨hpw', hpo', hr, hio, hpi, ha'⟩ => ?_
  refine Logic.done wf ⟨by rw [hpw', hpw]; simp, by rw [hpo', hpo]; simp, hc,
    by rw [hpi]; exact hp, hinv.congr hr hio fun id home h => ?_,
    Entry.PlacedAll.grow hG (List.prefix_refl _) log hpl,
    by rw [ha', ha _ (List.prefix_refl _)]; simp⟩ fun _ _ _ _ hlog hpubs =>
    ⟨hlog, fun j h => by simpa using hpubs j h⟩
  simpa only [CircuitBuilder.home?, hpi] using h

/-- The public widths of an assembled circuit: its public values' widths. -/
theorem assembled_publicWidths {α : Type} {program : CircuitM α} {publics : α → List Term}
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C) :
    (assembled program publics).1.publicWidths =
      ((publics (program {}).1).map (·.width)).toArray := by
  obtain ⟨c, hnum, hpub, -⟩ := log_of_lower hC
  exact (replayProgram_spec (fun _ => True) _ _ hnum (Entry.chipsSatisfyAll_true _)
    (fun t ht => (hpub t ht).1) {}
    (fun _ h => absurd h (by simp)) rfl).2.2.1.1

/-- **Assembling is sound.** If the circuit a program assembles lowers to `C`, every witness
that satisfies `C` gives an environment in which the program's log holds, and in which each
public value's word is the public input's. -/
theorem assemble_sound {α : Type} (program : CircuitM α) (publics : α → List Term)
    {C : R1CS.ChipSystem} (hC : (assemble program publics).lower = some C)
    (pub : R1CS.PublicInput C.publicWords) (W : R1CS.Witness C.wordLog)
    (hsat : C.Satisfies pub W) :
    let env := assembledVal program publics
      ⟨vectorBits (assemble program publics) C W, publicBits C pub⟩
    Entry.HoldsAll env (program {}).2.2 ∧
      ∀ j (h : j < (publics (program {}).1).length),
        toWord (publics (program {}).1)[j].width (publicBits C pub j) =
          toWord (publics (program {}).1)[j].width ((publics (program {}).1)[j].eval env) := by
  intro env
  obtain ⟨c, hnum, hpub, -⟩ := log_of_lower hC
  obtain ⟨hchips, hcopies, -⟩ := Circuit.lower_sound _ hC pub W hsat
  let a : Assignment := ⟨vectorBits (assemble program publics) C W, publicBits C pub⟩
  obtain ⟨-, -, -, sem⟩ :=
    replayProgram_spec (fun _ => True) _ _ hnum (Entry.chipsSatisfyAll_true _)
      (fun t ht => (hpub t ht).1) {} (fun _ h => absurd h (by simp)) rfl
  obtain ⟨hl, hp⟩ := sem _ a (CircuitBuilder.Grows.refl _) ⟨hchips, hcopies⟩
  refine ⟨hl _ (List.prefix_refl _), fun j h => ?_⟩
  rw [show publicBits C pub j = a.pubBits j from rfl, hp j h]
  exact toWord_congr fun i _ => eval_rename _ _ _ i

end Arithmetization
