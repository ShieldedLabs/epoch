import Epoch.Gadgets.Swap
import Epoch.Proofs.Arithmetization.Honest

/-!
# The conditional swap is a conditional swap, and an honest prover can run it
-/

namespace Gadgets

open Arithmetization

/-! ## The swap -/

/-- What a swap's rows say of one bit: the left result is `y` if `b` and `x` otherwise, and the
right result the other. -/
theorem mux_of_row (b x y left : Bool) (h : (b && (x ^^ y)) = (left ^^ x)) :
    left = (if b then y else x) ∧ ((x ^^ y) ^^ left) = (if b then x else y) := by
  revert h
  cases b <;> cases x <;> cases y <;> cases left <;> decide

/-- **A conditional swap.** The results are `x` and `y` if the bit is 0, and `y` and `x` if it
is 1. -/
theorem swap_spec {w n : Nat} (bit : Value 1) (x y : Vector (Value w) n) :
    Spec (swap bit x y) fun r env => ∀ i : Fin n,
      wordOf env r.1[i] =
          (if bit.term.eval env 0 then wordOf env y[i] else wordOf env x[i]) ∧
        wordOf env r.2[i] =
          (if bit.term.eval env 0 then wordOf env x[i] else wordOf env y[i]) := by
  unfold swap
  refine Spec.seq (own_spec bit) fun bit' => Spec.seq (align_spec _ _) fun _ =>
    Spec.seq (Spec.ofFnM fun i : Fin n => own_spec x[i]) fun x' =>
    Spec.seq (align_spec _ _) fun _ =>
    Spec.seq (Spec.ofFnM fun i : Fin n => own_spec y[i]) fun y' =>
    Spec.seq (align_spec _ _) fun _ =>
      Spec.seq (Spec.ofFnM fun i : Fin n =>
        commit_spec w (.mux bit'.term x'[i].term y'[i].term)) fun left =>
      Spec.seq (Spec.ofFnM fun i : Fin n =>
        pushRow_spec (bit'.broadcast w) (x'[i].xor y'[i]) (left[i].xor x'[i])) fun _ =>
      Spec.pure fun env hrows hleft _ hy _ hx _ hbit i => ?_
  have hleft' : left[i].term.IsOwn = true := hleft i
  have rows := hrows i (isOwn_broadcast hbit.1 w) (by rw [isOwn_xor, (hx i).1, (hy i).1]; rfl)
    (by rw [isOwn_xor, hleft', (hx i).1]; rfl)
  have bits : ∀ k < w,
      left[i].term.eval env k =
          (if bit.term.eval env 0 then y[i].term.eval env k else x[i].term.eval env k) ∧
        ((x'[i].xor y'[i]).xor left[i]).term.eval env k =
          (if bit.term.eval env 0 then x[i].term.eval env k else y[i].term.eval env k) := by
    intro k hk
    have row := rows k hk
    simp only [eval_broadcast, eval_xor, hk, decide_true, Bool.true_and,
      hbit.2 0 Nat.zero_lt_one, (hx i).2 k hk, (hy i).2 k hk] at row
    simpa only [eval_xor, (hx i).2 k hk, (hy i).2 k hk] using mux_of_row _ _ _ _ row
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  cases hb : bit.term.eval env 0
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at bits ⊢
    exact ⟨wordOf_congr fun k hk => (bits k hk).1, wordOf_congr fun k hk => (bits k hk).2⟩
  · simp only [hb, ↓reduceIte] at bits ⊢
    exact ⟨wordOf_congr fun k hk => (bits k hk).1, wordOf_congr fun k hk => (bits k hk).2⟩

/-- **An honest prover can run a conditional swap**, of values in scope. -/
theorem swap_honest {w n : Nat} (bit : Value 1) (x y : Vector (Value w) n) {c : Counters}
    {pre : Env → Prop} (hb : bit.term.Below c) (hx : Wires.Below c x) (hy : Wires.Below c y) :
    Honest (swap bit x y) c pre (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      fun _ _ => True := by
  unfold swap
  refine Honest.seq (own_honest bit hb) fun bit' c₀ _ hbit =>
    Honest.seq (align_honest _ false) fun _ c₁ h₁ _ =>
    Honest.seq (Honest.ofFnM (fun (r : Value w) c' => r.term.Below c' ∧ r.term.IsOwn = true)
      (fun _ _ _ hle h => ⟨h.1.mono hle, h.2⟩) (Q := fun _ _ _ => True) c₁ fun i c' hle =>
        own_honest x[i] (by scope))
      fun x' c₂' h₂' hx' =>
    Honest.seq (align_honest _ false) fun _ c₂ h₂'' _ =>
    Honest.seq (Honest.ofFnM (fun (r : Value w) c' => r.term.Below c' ∧ r.term.IsOwn = true)
      (fun _ _ _ hle h => ⟨h.1.mono hle, h.2⟩) (Q := fun _ _ _ => True) c₂ fun i c' hle =>
        own_honest y[i] (by scope))
      fun y' c₃ h₃ hy' =>
    Honest.seq (align_honest true true) fun _ c₄ h₄ _ =>
    Honest.seq (Honest.ofFnM (fun (r : Value w) c' => r.term.Below c' ∧ r.term.IsOwn = true)
      (fun _ _ _ hle h => ⟨h.1.mono hle, h.2⟩) c₄ fun i c₅ h₅ =>
        commit_honest w (.mux bit'.term x'[i].term y'[i].term)
          (fun e => if bit'.term.eval e 0 then wordOf e y'[i] else wordOf e x'[i])
          (fun e e' he => ?_) fun _ => rfl) fun left c₆ h₆ hleft =>
    Honest.seq (Honest.ofFnM (fun (_ : Unit) _ => True) (fun _ _ _ _ _ => trivial)
      (Q := fun _ _ _ => True) c₆ fun i c₇ h₇ =>
        pushRow_honest (bit'.broadcast w) (x'[i].xor y'[i]) (left[i].xor x'[i])
          (isOwn_broadcast hbit.2 w) (by rw [isOwn_xor, (hx' i).2, (hy' i).2]; rfl)
          (by rw [isOwn_xor, (hleft i).2, (hx' i).2]; rfl) fun e he k hk => ?_) fun _ c₈ h₈ _ =>
    Honest.pure ⟨below_of_getElem fun i hi => (hleft ⟨i, hi⟩).1.mono h₈,
      below_ofFn fun i => below_xor (below_xor
        ((hx' i).1.mono (Counters.le_trans h₂''
          (Counters.le_trans h₃ (Counters.le_trans h₄ (Counters.le_trans h₆ h₈)))))
        ((hy' i).1.mono (Counters.le_trans h₄ (Counters.le_trans h₆ h₈))))
        ((hleft i).1.mono h₈)⟩ fun _ _ => trivial
  · have l₃ := Counters.le_trans h₃ (Counters.le_trans h₄ h₅)
    rw [eval_agree he (hbit.1.mono
        (Counters.le_trans h₁ (Counters.le_trans h₂' (Counters.le_trans h₂'' l₃)))),
      wordOf_agree he ((hx' i).1.mono (Counters.le_trans h₂'' l₃)),
      wordOf_agree he ((hy' i).1.mono (Counters.le_trans h₄ h₅))]
  · have word := he.1 i
    have bit_ : left[i].term.eval e k =
        (if bit'.term.eval e 0 then y'[i].term.eval e k else x'[i].term.eval e k) := by
      have := congrArg (·.getLsbD k) word
      cases hb : bit'.term.eval e 0 <;> simpa [hb, hk] using this
    simp only [eval_broadcast, eval_xor, hk, decide_true, Bool.true_and, bit_]
    cases bit'.term.eval e 0 <;> cases x'[i].term.eval e k <;> cases y'[i].term.eval e k <;> rfl

end Gadgets
