import Epoch.Proofs.Arithmetization.Builder

/-!
# Chip completeness

A chip built with the builder's operations means what its witness sources compute: its
constraints hold on committed vectors `v` exactly when every committed vector holds what its
witness source computes (`Chip.Computes`) and its assertions hold.
Each operation that commits a vector adds the constraints that pin it to its source and no more:
`and` its product, `wrappingAdd` and `wrappingAddXor` the addition rows, which hold exactly when
the sum is right (`additionRows_iff`), and `output` the rows equating a stored output with its
value. The rest are assertions (`assertAndZero`), which the builder lists.

`CompleteSpec A prog` says a run of `prog` keeps that equivalence, and when `A`, adds no
assertions. It is a specification of the program logic, so it composes as chip specifications
do, and a chip's completeness (`CompleteSpec.holds_iff`, and `holds_iff_computes` with no
assertions) comes from its program's, with nothing evaluated.

Such an assignment exists for any inputs: a well-formed chip's sources each read only positions
before their vector (`sourcesReadEarlierFrom`), so computing the positions in order, as witness
generation does, gives one (`Chip.compute`, `Chip.computes_compute`), and a chip with no
assertions holds on it (`CompleteSpec.holds_compute`), and a chip with assertions where they
hold on it (`CompleteSpec.holds_iff`). That it is the only satisfying assignment below each
vector's width is not proved: the expressions and constraints read only bits below widths
(`Chip.WidthsFit`, `Chip.holds_congr`), but a witness source's relation reads its operands below
its own vector's width, and well-formedness does not check that those are no wider.
-/

namespace Arithmetization

open Builder

/-! ## The invariant -/

/-- Constraint `c` holds in state `F` on committed vectors `v`. -/
def BuildState.RowHolds (F : BuildState) (v : Nat → Bits) (c : AndConstraint) : Prop :=
  ∀ i < c.width, (F.val v c.a i && F.val v c.b i) = F.val v c.c i

/-- The committed vectors of widths `ws` and sources `sources`, both last first, hold in `F`
what their sources compute. -/
def BuildState.ComputesRev (F : BuildState) (v : Nat → Bits) :
    List Nat → List WitnessSource → Prop
  | w :: ws, source :: sources =>
    source.Holds (F.val v) w (v ws.length) ∧ F.ComputesRev v ws sources
  | _, _ => True

/-- State `s` is complete: each committed vector has a source, and in every state `F` it grows
into that reads only earlier positions, its constraints hold exactly when its committed vectors
hold what their sources compute and its assertions hold. -/
def BuildState.Complete (s : BuildState) : Prop :=
  s.sources.length = s.committed.length ∧
    ∀ F v, Grows s F → F.ReadsEarlier →
      ((∀ c ∈ s.constraints, F.RowHolds v c) ↔
        F.ComputesRev v s.committed s.sources ∧ ∀ c ∈ s.assertions, F.RowHolds v c)

/-- State `s` is complete, and has no assertions when `A`. -/
def BuildState.CompleteWhen (A : Prop) (s : BuildState) : Prop :=
  s.Complete ∧ (A → s.assertions = [])

/-- A run of `prog` keeps a state complete, and adds no assertions when `A`. -/
abbrev CompleteSpec {α : Type} (A : Prop) (prog : BuilderM α) : Prop :=
  chipLogic.Spec (BuildState.CompleteWhen A) prog (fun _ _ t => t.CompleteWhen A)
    (fun _ _ _ => True)

variable {A : Prop} {α β γ : Type}

namespace CompleteSpec

/-- A completeness specification from a proof about one run. -/
theorem ofRun {prog : BuilderM α} (hg : ∀ s : BuildState, Grows s (prog.run s).2)
    (h : ∀ s : BuildState, s.WF → s.CompleteWhen A → Grows s (prog.run s).2 →
      (prog.run s).2.CompleteWhen A) :
    CompleteSpec A prog := fun s hs hc =>
  ⟨(hg s).wf hs, hg s, h s hs hc (hg s), fun _ _ _ _ => trivial⟩

theorem pure (a : α) : CompleteSpec A (Pure.pure a : BuilderM α) := fun s hs hc =>
  ⟨hs, Grows.refl s, hc, fun _ _ _ _ => trivial⟩

theorem bind {x : BuilderM α} {f : α → BuilderM β} (hx : CompleteSpec A x)
    (hf : ∀ a, CompleteSpec A (f a)) : CompleteSpec A (x >>= f) := fun s hs hc => by
  obtain ⟨w₁, g₁, c₁, -⟩ := hx s hs hc
  obtain ⟨w₂, g₂, c₂, -⟩ := hf (x.run s).1 (x.run s).2 w₁ c₁
  exact ⟨w₂, Grows.trans g₁ g₂, c₂, fun _ _ _ _ => trivial⟩

/-- A vector of programs, run in order. -/
theorem ofFnM {n : Nat} {f : Fin n → BuilderM α} (h : ∀ i, CompleteSpec A (f i)) :
    CompleteSpec A (Vector.ofFnM f) :=
  Logic.mono (Logic.ofFnM (L := chipLogic) (BuildState.CompleteWhen A) h)
    (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ => trivial)

/-- A program run over a list. -/
theorem foldlM {f : β → γ → BuilderM β} (h : ∀ acc x, CompleteSpec A (f acc x)) :
    ∀ (xs : List γ) (init : β), CompleteSpec A (xs.foldlM f init) := fun xs init =>
  Logic.mono (Logic.foldlM (L := chipLogic) (BuildState.CompleteWhen A) xs
      (fun _ _ _ => ()) (fun _ _ _ _ => ())
      (fun acc i _ => Logic.mono (h acc xs[i]) (fun _ h => h) (fun _ _ _ h => h)
        (fun _ _ _ _ => rfl)) init)
    (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ => trivial)

end CompleteSpec

/-- One step keeps a state complete: from `s` to `t` it adds constraints `cs`, assertions `as`
(none when `A`), and committed vectors that hold what their sources compute when `P`, and the
new constraints hold exactly when `P` and the new assertions hold. -/
theorem completeWhen_of_parts {s t : BuildState} (hs : s.CompleteWhen A) (hG : Grows s t)
    (hlen : t.sources.length = t.committed.length) (cs as : List AndConstraint)
    (hcs : t.constraints = cs ++ s.constraints) (has : t.assertions = as ++ s.assertions)
    (hA : A → as = []) (P : BuildState → (Nat → Bits) → Prop)
    (hsplit : ∀ F v, F.ComputesRev v t.committed t.sources ↔
      P F v ∧ F.ComputesRev v s.committed s.sources)
    (hlocal : ∀ F v, Grows t F → F.ReadsEarlier →
      ((∀ c ∈ cs, F.RowHolds v c) ↔ P F v ∧ ∀ c ∈ as, F.RowHolds v c)) :
    t.CompleteWhen A := by
  refine ⟨⟨hlen, fun F v hF hR => ?_⟩, fun a => by rw [has, hA a, hs.2 a]; rfl⟩
  have old := hs.1.2 F v (Grows.trans hG hF) hR
  have new := hlocal F v hF hR
  rw [hcs, has, hsplit]
  simp only [List.mem_append]
  constructor
  · intro h
    obtain ⟨hp, ha⟩ := new.mp fun c hc => h c (Or.inl hc)
    obtain ⟨hc, hsa⟩ := old.mp fun c hc => h c (Or.inr hc)
    exact ⟨⟨hp, hc⟩, fun c hc' => hc'.elim (ha c) (hsa c)⟩
  · rintro ⟨⟨hp, hc⟩, ha⟩
    have h₁ := new.mpr ⟨hp, fun c h => ha c (Or.inl h)⟩
    have h₂ := old.mpr ⟨hc, fun c h => ha c (Or.inr h)⟩
    exact fun c hc' => hc'.elim (h₁ c) (h₂ c)

/-- A step that adds no committed vector, constraint or assertion. -/
theorem completeWhen_of_same {s t : BuildState} (hs : s.CompleteWhen A) (hG : Grows s t)
    (hc : t.committed = s.committed) (hsrc : t.sources = s.sources)
    (hcs : t.constraints = s.constraints) (has : t.assertions = s.assertions) :
    t.CompleteWhen A :=
  completeWhen_of_parts hs hG (by rw [hc, hsrc]; exact hs.1.1) [] [] hcs has (fun _ => rfl)
    (fun _ _ => True) (fun _ _ => by rw [hc, hsrc]; simp) (fun _ _ _ _ => by simp)

/-! ## Operations -/

section Operations

variable {w : Nat}

theorem addExpression_complete (op : Op) (w : Nat) : CompleteSpec A (addExpression op w) :=
  CompleteSpec.ofRun
    (fun s => by
      rw [run_addExpression]
      exact ⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], h.2⟩⟩)
    fun s _ hc g => by
      rw [run_addExpression] at g ⊢
      exact completeWhen_of_same hc g rfl rfl rfl rfl

theorem xor_complete (a b : Vec w) : CompleteSpec A (xor a b) := addExpression_complete _ _
theorem rotateRight_complete (a : Vec w) (n : Nat) : CompleteSpec A (rotateRight a n) :=
  addExpression_complete _ _
theorem constant_complete (w c : Nat) : CompleteSpec A (constant w c) :=
  addExpression_complete _ _
theorem broadcast_complete (a : Vec 1) (w : Nat) : CompleteSpec A (broadcast a w) :=
  addExpression_complete _ _

theorem input_complete (name : String) (w : Nat) : CompleteSpec A (input name w) :=
  CompleteSpec.ofRun
    (fun s => by
      rw [run_input]
      exact ⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩,
        fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩)
    fun s _ hc g => by
      rw [run_input] at g ⊢
      exact completeWhen_of_parts hc g (by simp [hc.1.1]) [] [] rfl rfl (fun _ => rfl)
        (fun _ _ => True) (fun _ _ => by simp [BuildState.ComputesRev, WitnessSource.Holds])
        (fun _ _ _ _ => by simp)

theorem hint_complete (w : Nat) (op : HintOp) (arguments : List (List (Nat × Nat)))
    (low : Nat) : CompleteSpec A (hint w op arguments low) :=
  CompleteSpec.ofRun
    (fun s => by
      rw [hint, run_addCommitted]
      exact ⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
        fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩)
    fun s _ hc g => by
      rw [hint, run_addCommitted] at g ⊢
      exact completeWhen_of_parts hc g (by simp [hc.1.1]) [] [] rfl rfl (fun _ => rfl)
        (fun _ _ => True) (fun _ _ => by simp [BuildState.ComputesRev, WitnessSource.Holds])
        (fun _ _ _ _ => by simp)

theorem inputs_complete (name : String) (n w : Nat) : CompleteSpec A (inputs name n w) :=
  CompleteSpec.ofFnM fun _ => input_complete _ _

theorem and_complete (x y : Vec w) : CompleteSpec A (and x y) :=
  CompleteSpec.ofRun
    (fun s => by
      rw [run_and]
      exact ⟨⟨[_], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩,
        fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩)
    fun s hs hc g => by
    rw [run_and] at g ⊢
    refine completeWhen_of_parts hc g (by simp [hc.1.1]) [⟨x.expr, y.expr, s.numExpressions, w⟩]
      [] rfl rfl (fun _ => rfl)
      (fun F v => (WitnessSource.and x.expr y.expr).Holds (F.val v) w (v s.committed.length))
      (fun _ _ => Iff.rfl) fun F v hF hR => ?_
    have hat := val_at (v := v) hR
      (at_block (ys := [⟨w, .committed s.numCommitted⟩]) hs rfl hF (k := 0) (by simp))
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.getElem_cons_zero,
      Nat.add_zero, Op.eval] at hat
    rw [hs.2] at hat
    simp only [List.mem_singleton, forall_eq, BuildState.RowHolds, WitnessSource.Holds,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, hat]
    exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

/-- `output` adds, for a value that is not a committed vector, a committed copy and the rows
that make it equal the value: what its source computes. -/
theorem output_complete (name : String) (value : Vec w) : CompleteSpec A (output name value) :=
  CompleteSpec.ofRun
    (fun s => by
      cases hc : committedId? s value with
      | some id =>
        rw [run_output_committed name value s hc]
        exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩, fun h => h⟩
      | none =>
        rw [run_output_new name value s hc]
        exact ⟨⟨[_, _, _, _], rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[_], rfl⟩,
          fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩)
    fun s hs hcomp g => by
      cases hc : committedId? s value with
      | some id =>
        rw [run_output_committed name value s hc] at g ⊢
        exact completeWhen_of_same hcomp g rfl rfl rfl rfl
      | none =>
        rw [run_output_new name value s hc] at g ⊢
        refine completeWhen_of_parts hcomp g (by simp [hcomp.1.1])
          [⟨s.numExpressions + 1, s.numExpressions + 2, s.numExpressions + 3, w⟩] [] rfl rfl
          (fun _ => rfl)
          (fun F v => (WitnessSource.expression value.expr).Holds (F.val v) w
            (v s.committed.length))
          (fun _ _ => Iff.rfl) fun F v hF hR => ?_
        have hat := fun k (hk : k < 4) =>
          at_block (ys := [⟨w, .constant 0⟩, ⟨w, .constant (2 ^ w - 1)⟩,
            ⟨w, .xor s.numExpressions value.expr⟩, ⟨w, .committed s.numCommitted⟩]) hs rfl hF
            (k := k) (by simpa using hk)
        have v₀ := val_at (v := v) hR (hat 0 (by omega))
        have v₁ := val_at (v := v) hR (hat 1 (by omega))
        have v₂ := val_at (v := v) hR (hat 2 (by omega))
        have v₃ := val_at (v := v) hR (hat 3 (by omega))
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero, Op.eval]
          at v₀ v₁ v₂ v₃
        simp only [List.mem_singleton, forall_eq, BuildState.RowHolds, WitnessSource.Holds,
          List.not_mem_nil, false_imp_iff, implies_true, and_true]
        rw [v₁, v₂, v₃, v₀, ← hs.2]
        constructor
        · intro h i hi
          have := h i hi
          simp only [Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true,
            Nat.zero_testBit] at this
          cases h₁ : v s.numCommitted i <;> cases h₂ : F.val v value.expr i <;> simp_all
        · intro h i hi
          simp [Nat.testBit_two_pow_sub_one, hi, h i hi]

/-! ### Addition -/

theorem grows_addCommitted (w : Nat) (source : WitnessSource) (s : BuildState) :
    Grows s ((addCommitted w source).run s).2 := by
  rw [run_addCommitted]
  exact ⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], by simp [h.2]⟩⟩

theorem grows_addExpression (op : Op) (w : Nat) (s : BuildState) :
    Grows s ((addExpression op w).run s).2 := by
  rw [run_addExpression]
  exact ⟨⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], h.2⟩⟩

theorem grows_pushAdditionRows (x y sum : Vec w) (s : BuildState) :
    Grows s ((pushAdditionRows x y sum).run s).2 := by
  rw [run_pushAdditionRows]
  exact ⟨⟨_, rfl⟩, ⟨[_], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩, fun h => ⟨by simp [h.1], h.2⟩⟩

/-- The row `pushAdditionRows` adds holds exactly when the addition rows do. -/
theorem additionRow_iff {s F : BuildState} {v : Nat → Bits} (x y sum : Vec w) (hs : s.WF)
    (hG : Grows ((pushAdditionRows x y sum).run s).2 F) (hR : F.ReadsEarlier) :
    F.RowHolds v ⟨s.numExpressions, s.numExpressions + 4, s.numExpressions + 8, w⟩ ↔
      AdditionRows w (F.val v x.expr) (F.val v y.expr) (F.val v sum.expr) := by
  rw [run_pushAdditionRows] at hG
  have hat := fun k (hk : k < 9) => at_block (F := F) hs rfl hG (k := k) (by simpa using hk)
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hat
  have v0 := val_at (v := v) hR (hat 0 (by omega))
  have v1 := val_at (v := v) hR (hat 1 (by omega))
  have v2 := val_at (v := v) hR (hat 2 (by omega))
  have v3 := val_at (v := v) hR (hat 3 (by omega))
  have v4 := val_at (v := v) hR (hat 4 (by omega))
  have v5 := val_at (v := v) hR (hat 5 (by omega))
  have v6 := val_at (v := v) hR (hat 6 (by omega))
  have v7 := val_at (v := v) hR (hat 7 (by omega))
  have v8 := val_at (v := v) hR (hat 8 (by omega))
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, Op.eval]
    at v0 v1 v2 v3 v4 v5 v6 v7 v8
  unfold BuildState.RowHolds AdditionRows
  refine forall_congr' fun i => imp_congr_right fun (hi : i < w) => ?_
  simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  by_cases htop : i < w - 1
  · have hm : (i + 1) % w = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm, htop, ite_true, Nat.le_add_left, Nat.add_sub_cancel]
    try (constructor <;> intro r <;> simpa [Bool.xor_assoc] using r)
  · have hm : (i + 1) % w = 0 := by
      rw [show i + 1 = w from by omega, Nat.mod_self]
    simp only [hm, htop, ite_false, Nat.le_zero, Nat.one_ne_zero]
    try (constructor <;> intro r <;> simpa [Bool.xor_assoc] using r)

theorem run_wrappingAdd (x y : Vec w) (s : BuildState) :
    (wrappingAdd x y).run s =
      (⟨s.numExpressions⟩, ((pushAdditionRows x y ⟨s.numExpressions⟩).run
        ((addCommitted w (.sum x.expr y.expr none)).run s).2).2) := rfl

/-- `wrappingAdd` commits the sum, and adds the rows that hold exactly when it is the sum. -/
theorem wrappingAdd_complete (x y : Vec w) (hw : 2 ≤ w) : CompleteSpec A (wrappingAdd x y) :=
  CompleteSpec.ofRun
    (fun s => by
      rw [run_wrappingAdd]
      exact Grows.trans (grows_addCommitted _ _ s) (grows_pushAdditionRows _ _ _ _))
    fun s hs hc g => by
      rw [run_wrappingAdd] at g ⊢
      have hs' : ((addCommitted w (.sum x.expr y.expr none)).run s).2.WF :=
        (grows_addCommitted _ _ s).wf hs
      refine completeWhen_of_parts hc g ?_
        [⟨s.numExpressions + 1, s.numExpressions + 1 + 4, s.numExpressions + 1 + 8, w⟩] []
        (by rw [run_pushAdditionRows, run_addCommitted]; rfl)
        (by rw [run_pushAdditionRows, run_addCommitted]; rfl) (fun _ => rfl)
        (fun F v => (WitnessSource.sum x.expr y.expr none).Holds (F.val v) w
          (v s.committed.length))
        (fun _ _ => by rw [run_pushAdditionRows, run_addCommitted]; rfl) fun F v hF hR => ?_
      · rw [run_pushAdditionRows, run_addCommitted]; simp [hc.1.1]
      have hrow : F.RowHolds v
          ⟨s.numExpressions + 1, s.numExpressions + 1 + 4, s.numExpressions + 1 + 8, w⟩ ↔ _ :=
        additionRow_iff (v := v) x y ⟨s.numExpressions⟩ hs' hF hR
      have hG₁ : Grows ((addCommitted w (.sum x.expr y.expr none)).run s).2 F :=
        Grows.trans (grows_pushAdditionRows _ _ _ _) hF
      have hat := val_at (v := v) hR (at_block (ys := [⟨w, .committed s.numCommitted⟩]) hs
        (by rw [run_addCommitted]; rfl) hG₁ (k := 0) (by simp))
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.getElem_cons_zero,
        Nat.add_zero, Op.eval] at hat
      simp only [List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true,
        and_true, WitnessSource.Holds, Option.map_none, Option.getD_none]
      rw [hrow, additionRows_iff hw, hat, hs.2, toWord_eq_iff]
      simp

theorem run_wrappingAddXor (x y mask : Vec w) (s : BuildState) :
    (wrappingAddXor x y mask).run s =
      ((⟨s.numExpressions + 1⟩, ⟨s.numExpressions⟩),
        ((pushAdditionRows x y ⟨s.numExpressions + 1⟩).run
          ((xor (⟨s.numExpressions⟩ : Vec w) mask).run
            ((addCommitted w (.sum x.expr y.expr (some mask.expr))).run s).2).2).2) := rfl

/-- `wrappingAddXor` commits the sum XOR the mask, and adds the rows that hold exactly when the
committed vector XOR the mask is the sum. -/
theorem wrappingAddXor_complete (x y mask : Vec w) (hw : 2 ≤ w) :
    CompleteSpec A (wrappingAddXor x y mask) :=
  CompleteSpec.ofRun
    (fun s => by
      rw [run_wrappingAddXor]
      exact Grows.trans (grows_addCommitted _ _ s)
        (Grows.trans (grows_addExpression _ _ _) (grows_pushAdditionRows _ _ _ _)))
    fun s hs hc g => by
      rw [run_wrappingAddXor] at g ⊢
      have hs₁ : ((addCommitted w (.sum x.expr y.expr (some mask.expr))).run s).2.WF :=
        (grows_addCommitted _ _ s).wf hs
      have hs₂ : ((xor (⟨s.numExpressions⟩ : Vec w) mask).run
          ((addCommitted w (.sum x.expr y.expr (some mask.expr))).run s).2).2.WF :=
        (grows_addExpression _ _ _).wf hs₁
      refine completeWhen_of_parts hc g ?_
        [⟨s.numExpressions + 1 + 1, s.numExpressions + 1 + 1 + 4, s.numExpressions + 1 + 1 + 8,
          w⟩] [] rfl rfl (fun _ => rfl)
        (fun F v => (WitnessSource.sum x.expr y.expr (some mask.expr)).Holds (F.val v) w
          (v s.committed.length))
        (fun _ _ => Iff.rfl) fun F v hF hR => ?_
      · show (WitnessSource.sum x.expr y.expr (some mask.expr) :: s.sources).length =
          (w :: s.committed).length
        simp [hc.1.1]
      have hrow : F.RowHolds v ⟨s.numExpressions + 1 + 1, s.numExpressions + 1 + 1 + 4,
          s.numExpressions + 1 + 1 + 8, w⟩ ↔ _ :=
        additionRow_iff (v := v) x y ⟨s.numExpressions + 1⟩ hs₂ hF hR
      have hG₂ : Grows ((xor (⟨s.numExpressions⟩ : Vec w) mask).run
          ((addCommitted w (.sum x.expr y.expr (some mask.expr))).run s).2).2 F :=
        Grows.trans (grows_pushAdditionRows _ _ _ _) hF
      have hat := fun k (hk : k < 2) => at_block (F := F)
        (ys := [⟨w, .xor s.numExpressions mask.expr⟩, ⟨w, .committed s.numCommitted⟩]) hs rfl hG₂
        (k := k) (by simpa using hk)
      have v₀ := val_at (v := v) hR (hat 0 (by omega))
      have v₁ := val_at (v := v) hR (hat 1 (by omega))
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero, Op.eval] at v₀ v₁
      simp only [List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true,
        and_true, WitnessSource.Holds, Option.map_some, Option.getD_some]
      rw [hrow, additionRows_iff hw, v₁, toWord_eq_iff]
      refine forall_congr' fun i => imp_congr_right fun (hi : i < w) => ?_
      simp only [v₀, ← hs.2, BitVec.getLsbD_xor, getLsbD_toWord, hi, decide_true, Bool.true_and]
      cases v s.numCommitted i <;> cases F.val v mask.expr i <;> simp

end Operations

/-! ## A chip's completeness -/

/-- Constraint `c` of `chip` holds on committed vectors `v`. -/
def Chip.RowHolds (chip : Chip) (v : Nat → Bits) (c : AndConstraint) : Prop :=
  ∀ i < c.width,
    (value v chip.expressions c.a i && value v chip.expressions c.b i) =
      value v chip.expressions c.c i

/-- `ComputesRev` over lists last first is `Computes` over them first first. -/
theorem computesRev_iff (F : BuildState) (v : Nat → Bits) :
    ∀ (ws : List Nat) (sources : List WitnessSource), sources.length = ws.length →
      (F.ComputesRev v ws sources ↔ ∀ (id : Nat) (source : WitnessSource),
        sources.reverse[id]? = some source →
          source.Holds (F.val v) (ws.reverse.getD id 0) (v id))
  | [], [], _ => by simp [BuildState.ComputesRev]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, source :: sources, h => by
    have hlen : sources.length = ws.length := by simpa using h
    rw [BuildState.ComputesRev, computesRev_iff F v ws sources hlen]
    -- Position `id` of the reversed lists: an old vector below `sources.length`, the new one at
    -- it, and nothing above.
    have hsrcAt : ∀ id, (source :: sources).reverse[id]? =
        if id < sources.length then sources.reverse[id]?
        else if id = sources.length then some source else none := by
      intro id
      simp only [List.reverse_cons]
      split
      · next hid => exact List.getElem?_append_left (by simpa using hid)
      · next hid =>
        rw [List.getElem?_append_right (by simpa using hid)]
        split
        · next he => subst he; simp
        · next he =>
          have : [source].length ≤ id - sources.reverse.length := by simp; omega
          rw [List.getElem?_eq_none this]
    have hwAt : ∀ id, id < sources.length →
        (w :: ws).reverse.getD id 0 = ws.reverse.getD id 0 := by
      intro id hid
      rw [List.reverse_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa [← hlen] using hid), ← List.getD_eq_getElem?_getD]
    have hwNew : (w :: ws).reverse.getD sources.length 0 = w := by
      rw [List.reverse_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [hlen])]
      simp [hlen]
    constructor
    · rintro ⟨hnew, hold⟩ id src hsrc
      rw [hsrcAt] at hsrc
      split at hsrc
      · next hid => rw [hwAt id hid]; exact hold id src hsrc
      · split at hsrc
        · next he =>
          subst he
          simp only [Option.some.injEq] at hsrc
          subst hsrc
          rw [hwNew, hlen]; exact hnew
        · cases hsrc
    · intro hall
      refine ⟨?_, fun id src hsrc => ?_⟩
      · have := hall sources.length source (by rw [hsrcAt]; simp)
        rwa [hwNew, hlen] at this
      · have hid : id < sources.length := by
          have := (List.getElem?_eq_some_iff.mp hsrc).1
          simpa using this
        have := hall id src
          (by rw [hsrcAt, ite_eq_left_iff.mpr (fun h => absurd hid h)]; exact hsrc)
        rwa [hwAt id hid] at this

/-- **A chip means what its sources compute.** If its program keeps states complete, the chip's
constraints hold on committed vectors `v` exactly when every committed vector holds what its witness
source computes and the program's assertions hold. -/
theorem CompleteSpec.holds_iff {prog : BuilderM Unit} (h : CompleteSpec A prog)
    (hwf : (build prog).WellFormed = true) (v : Nat → Bits) :
    (build prog).Holds v ↔
      (build prog).Computes v ∧ ∀ c ∈ (prog.run {}).2.assertions, (build prog).RowHolds v c := by
  obtain ⟨-, -, hc, -⟩ := h {} ⟨rfl, rfl⟩
    ⟨⟨rfl, fun _ _ _ _ => by simp [BuildState.ComputesRev]⟩, fun _ => rfl⟩
  have hbuild : build prog = (prog.run {}).2.finish.checked (prog.run {}).2.finish := rfl
  rw [hbuild] at hwf ⊢
  -- The final state, kept opaque so that nothing evaluates the builder program.
  generalize (prog.run {}).2 = F at hc hwf ⊢
  -- A well-formed chip passed its check, so it is the state's.
  have hpass := Chip.checked_of_wellFormed hwf
  rw [hpass] at hwf ⊢
  have key := hc.1.2 F v (Grows.refl F) (readsEarlier_of_sound F (Chip.WellFormed.sound hwf))
  have hval : value v F.expressions.reverse = F.val v := by
    funext j; simp [value, BuildState.val]
  have hcomp : F.finish.Computes v ↔ F.ComputesRev v F.committed F.sources := by
    rw [computesRev_iff F v _ _ hc.1.1]
    simp only [Chip.Computes, BuildState.finish, List.getD_eq_getElem?_getD, hval]
  rw [holds_finish, hcomp]
  simp only [Chip.RowHolds, BuildState.finish, hval]
  exact key

/-- A chip whose program adds no assertions: its constraints hold exactly when every committed
vector holds what its witness source computes. -/
theorem CompleteSpec.holds_iff_computes {prog : BuilderM Unit} (h : CompleteSpec True prog)
    (hwf : (build prog).WellFormed = true) (v : Nat → Bits) :
    (build prog).Holds v ↔ (build prog).Computes v := by
  rw [h.holds_iff hwf v]
  obtain ⟨-, -, hc, -⟩ := h {} ⟨rfl, rfl⟩
    ⟨⟨rfl, fun _ _ _ _ => by simp [BuildState.ComputesRev]⟩, fun _ => rfl⟩
  rw [hc.2 trivial]
  simp

/-! ## Existence

Witness generation computes, from any inputs, committed vectors a well-formed chip's sources
hold of: each source reads only positions before its vector, so computing the positions in order
gives each vector from positions already computed. -/

theorem WitnessSource.holds_compute (val : Nat → Bits) (w : Nat) (input : Bits) :
    ∀ source : WitnessSource, source.Holds val w (source.compute val w input)
  | .input => trivial
  | .and _ _ => fun _ _ => rfl
  | .sum _ _ _ => (toWord_eq_iff _ _).mpr fun _ _ => rfl
  | .sumWithCarry _ _ _ => (toWord_eq_iff _ _).mpr fun _ _ => rfl
  | .carryOut _ _ _ _ => fun _ _ => rfl
  | .expression _ => fun _ _ => rfl
  | .andXor _ _ _ => fun _ _ => rfl
  | .hint _ _ _ => trivial

theorem limbsValue_congr {j : Nat} {val val' : Nat → Bits} (hv : ∀ a < j, val a = val' a) :
    ∀ {limbs : List (Nat × Nat)}, (limbs.all fun limb => limb.1 < j) = true →
      limbsValue val limbs = limbsValue val' limbs
  | [], _ => rfl
  | (x, w) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [limbsValue, hv x h.1, limbsValue_congr hv h.2]

theorem WitnessSource.compute_congr {j : Nat} {source : WitnessSource}
    (h : source.readsBelow j = true) {val val' : Nat → Bits} (hv : ∀ a < j, val a = val' a)
    (w : Nat) (input : Bits) : source.compute val w input = source.compute val' w input := by
  cases source with
  | input => rfl
  | and x y =>
    simp only [WitnessSource.readsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [WitnessSource.compute, hv x h.1, hv y h.2]
  | sum x y mask =>
    simp only [WitnessSource.readsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    cases mask with
    | none => simp only [WitnessSource.compute, hv x h.1.1, hv y h.1.2, Option.map_none]
    | some m =>
      simp only [Option.all_some, decide_eq_true_eq] at h
      simp only [WitnessSource.compute, hv x h.1.1, hv y h.1.2, Option.map_some, hv m h.2]
  | sumWithCarry x y c | carryOut x y c _ =>
    simp only [WitnessSource.readsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [WitnessSource.compute, hv x h.1.1, hv y h.1.2, hv c h.2]
  | expression x =>
    simp only [WitnessSource.readsBelow, decide_eq_true_eq] at h
    simp only [WitnessSource.compute, hv x h]
  | andXor x y z =>
    simp only [WitnessSource.readsBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [WitnessSource.compute, hv x h.1.1, hv y h.1.2, hv z h.2]
  | hint op args low =>
    simp only [WitnessSource.readsBelow, List.all_eq_true] at h
    have : args.map (limbsValue val) = args.map (limbsValue val') :=
      List.map_congr_left fun limbs hl =>
        limbsValue_congr hv (List.all_eq_true.mpr (h limbs hl))
    simp only [WitnessSource.compute, hintValue, this]

theorem computeRev_of_ge (sources : List WitnessSource) (widths : List Nat)
    (inputs : Nat → Bits) : ∀ (l : List Expression) {j : Nat}, l.length ≤ j →
      computeRev sources widths inputs l j = fun _ => false
  | [], _, _ => rfl
  | e :: rest, j, h => by
    simp only [List.length_cons] at h
    simp only [computeRev, show ¬ (j = rest.length) from by omega, ↓reduceIte]
    exact computeRev_of_ge sources widths inputs rest (by omega)

theorem valueRev_of_ge (v : Nat → Bits) : ∀ (l : List Expression) {j : Nat}, l.length ≤ j →
    valueRev v l j = fun _ => false
  | [], _, _ => rfl
  | e :: rest, j, h => by
    simp only [List.length_cons] at h
    simp only [valueRev, show ¬ (j = rest.length) from by omega, ↓reduceIte]
    exact valueRev_of_ge v rest (by omega)

theorem readsEarlierFrom_getElem? : ∀ {j : Nat} {es : List Expression},
    readsEarlierFrom j es = true → ∀ {k : Nat} {e : Expression}, es[k]? = some e →
      e.op.readsBelow (j + k) = true
  | _, [], _, _, _, h => by simp at h
  | j, e' :: es, hr, k, e, h => by
    simp only [readsEarlierFrom, Bool.and_eq_true] at hr
    cases k with
    | zero => simp at h; subst h; simpa using hr.1
    | succ k =>
      have := readsEarlierFrom_getElem? hr.2 (k := k) (by simpa using h)
      rwa [show j + 1 + k = j + (k + 1) from by omega] at this

/-- An expression that reads a committed vector comes after every position the vector's source
reads: the sources are taken in step with those expressions, so from `next` on they are the
sources after the first `next`. -/
theorem sourcesReadEarlierFrom_getElem? (sources : List WitnessSource) :
    ∀ {es : List Expression} {next j : Nat},
      sourcesReadEarlierFrom (sources.drop next) j next es = true →
      ∀ {k : Nat} {e : Expression} {id : Nat}, es[k]? = some e → e.op = .committed id →
        (sources.getD id .input).readsBelow (j + k) = true
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | e' :: es, next, j, hr, k, e, id, h, hop => by
    unfold sourcesReadEarlierFrom at hr
    split at hr
    · next id' hop' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.tail_drop, List.head?_drop] at hr
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        rw [hop] at hop'
        cases hop'
        rw [hr.1.1]
        simpa [List.getD_eq_getElem?_getD] using hr.1.2
      | succ k =>
        have := sourcesReadEarlierFrom_getElem? sources hr.2 (k := k) (by simpa using h) hop
        rwa [show j + 1 + k = j + (k + 1) from by omega] at this
    · next hno =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact absurd hop (hno id)
      | succ k =>
        have := sourcesReadEarlierFrom_getElem? sources hr (k := k) (by simpa using h) hop
        rwa [show j + 1 + k = j + (k + 1) from by omega] at this

/-- On a suffix `rest` of the reversed expressions, the positions computed in order are the
values of the committed vectors computed from all of them. -/
theorem valueRev_eq_computeRev (sources : List WitnessSource) (widths : List Nat)
    (inputs : Nat → Bits) (pos : Nat → Bits)
    (v : Nat → Bits) (hv : ∀ id, v id = (sources.getD id .input).compute pos (widths.getD id 0)
      (inputs id)) :
    ∀ (rest : List Expression),
      (∀ (k : Nat) (e : Expression), rest.reverse[k]? = some e → e.op.readsBelow k = true) →
      (∀ (k : Nat) (e : Expression) (id : Nat), rest.reverse[k]? = some e →
        e.op = .committed id → (sources.getD id .input).readsBelow k = true) →
      (∀ k < rest.length, pos k = computeRev sources widths inputs rest k) →
      ∀ k < rest.length, valueRev v rest k = computeRev sources widths inputs rest k
  | [], _, _, _, k, hk => by simp at hk
  | e :: rest, hR, hS, hpos, k, hk => by
    have hR' : ∀ (k : Nat) (e' : Expression), rest.reverse[k]? = some e' →
        e'.op.readsBelow k = true :=
      fun k e' h => hR k e' (by
        rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
        exact h)
    have hS' : ∀ (k : Nat) (e' : Expression) (id : Nat), rest.reverse[k]? = some e' →
        e'.op = .committed id →
        (sources.getD id .input).readsBelow k = true :=
      fun k e' id h hop => hS k e' id (by
        rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
        exact h) hop
    have hpos' : ∀ k < rest.length, pos k = computeRev sources widths inputs rest k := by
      intro k hk'
      rw [hpos k (by simp; omega)]
      simp only [computeRev, show ¬ (k = rest.length) from by omega, ↓reduceIte]
    have ih := valueRev_eq_computeRev sources widths inputs pos v hv rest hR' hS' hpos'
    have hlast : (e :: rest).reverse[rest.length]? = some e := by
      rw [List.reverse_cons, List.getElem?_append_right (by simp)]; simp
    simp only [valueRev, computeRev]
    split
    · next hj =>
      subst hj
      have hprior : ∀ a < rest.length,
          valueRev v rest a = computeRev sources widths inputs rest a := ih
      rw [Op.eval_congr (hR _ e hlast) v hprior]
      cases hop : e.op with
      | committed id =>
        simp only [Op.eval]
        rw [hv id]
        exact WitnessSource.compute_congr (hS _ e id hlast hop) hpos' _ _
      | constant _ | xor _ _ | rotateRight _ _ | shiftLeft _ _ | broadcast _ | slice _ _
        | place _ _ _ | linear _ _ => rfl
    · next hj =>
      exact ih k (by simp at hk; omega)

/-- **Witness generation computes a chip's sources.** For any inputs, the committed vectors
`Chip.compute` gives hold what a well-formed chip's sources compute. -/
theorem Chip.computes_compute (chip : Chip) (hwf : chip.WellFormed = true)
    (inputs : Nat → Bits) : chip.Computes (chip.compute inputs) := by
  let pos := computeRev chip.witnessSources chip.committedWidths inputs chip.expressions.reverse
  have heq : value (chip.compute inputs) chip.expressions = pos := by
    funext k
    unfold value
    by_cases hk : k < chip.expressions.reverse.length
    · refine valueRev_eq_computeRev chip.witnessSources chip.committedWidths inputs pos _
        (fun _ => rfl) _ (fun k e h => ?_) (fun k e id h hop => ?_) (fun _ _ => rfl) k hk
      · simpa using readsEarlierFrom_getElem? (Chip.WellFormed.readsEarlier hwf) (by simpa using h)
      · have := sourcesReadEarlierFrom_getElem? chip.witnessSources (next := 0) (j := 0)
          (by simpa using Chip.WellFormed.sourcesReadEarlier hwf) (k := k) (e := e) (id := id)
          (by simpa using h) hop
        simpa using this
    · rw [valueRev_of_ge _ _ (by omega)]
      exact (computeRev_of_ge _ _ _ _ (by omega)).symm
  intro id source hsource
  rw [heq]
  have hget : chip.witnessSources.getD id .input = source := by
    simp [List.getD_eq_getElem?_getD, hsource]
  show source.Holds pos _ ((chip.witnessSources.getD id .input).compute pos _ _)
  rw [hget]
  exact WitnessSource.holds_compute _ _ _ _

/-- An input `Chip.compute` gives is what the call passes. -/
theorem Chip.compute_input (chip : Chip) (inputs : Nat → Bits) {id : Nat}
    (h : chip.witnessSources.getD id .input = .input) : chip.compute inputs id = inputs id := by
  simp only [Chip.compute, h, WitnessSource.compute]

/-- **A chip with no assertions has a satisfying assignment for any inputs**: the one witness
generation computes. -/
theorem CompleteSpec.holds_compute {prog : BuilderM Unit} (h : CompleteSpec True prog)
    (hwf : (build prog).WellFormed = true) (inputs : Nat → Bits) :
    (build prog).Holds ((build prog).compute inputs) :=
  (h.holds_iff_computes hwf _).mpr ((build prog).computes_compute hwf inputs)

end Arithmetization
