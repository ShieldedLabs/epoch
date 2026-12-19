import EpochCurve.CompleteAddition
import EpochCurve.CurvePoint
import EpochCurve.DoubleAddition
import EpochCurve.ScalarSplit
import EpochCurve.Pallas.SignedSum
import Epoch.Proofs.Gadgets.ScalarMultiplication

/-!
# The scalar multiplication is the curve's

`scalarMultiply_sound`: where the multiplication's constraints hold, its point is a point of the
Pallas curve that is not the point at infinity, and its result is that point's multiple by the
scalar.

Each part of the program is read in the curve's group: a value holds an element of the group
when it holds its point (`Holds`).
-/

namespace Gadgets.ScalarMultiplication

open Arithmetization Gadgets.FieldProduct Gadgets.Chord Gadgets.ChordAddition
  Gadgets.CurvePoint Gadgets.DoubleAddition Gadgets.MaskedPair Gadgets.ScalarSplit
  Gadgets.SignedDigit Pallas Pallas.Addition Pallas.Group Pallas.Group.ScalarSplit
  Pallas.Group.SignedSum

/-- The values hold the group's element `g`: its point's coordinates, or `(0, 0)` for zero. -/
def Holds (env : Env) (value : PointValue) (g : G) : Prop := Encodes env value (forget g)

/-- The negation of an element of the group has the same `x` and the opposite `y`. -/
theorem coordinates_neg (g : G) : coordinates (forget (-g)) =
    ((coordinates (forget g)).1, -(coordinates (forget g)).2) := by
  cases g with
  | zero => exact Prod.ext rfl neg_zero.symm
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    show ((x, curve.negY x y) : F × F) = (x, -y)
    simp [curve, WeierstrassCurve.Affine.negY]

/-- The image of an element of the group has `ζ x` and the same `y`. -/
theorem coordinates_image (g : G) : coordinates (forget (image g)) =
    ((zeta : F) * (coordinates (forget g)).1, (coordinates (forget g)).2) := by
  unfold image
  rw [forget_lift]
  cases forget g with
  | identity => exact Prod.ext (mul_zero _).symm rfl
  | affine x y => rfl

/-- **The chord addition** adds the group's elements. -/
theorem chordAdd_holds (left right : PointValue) :
    Spec (chordAdd left right) (fun r env => ∀ a b : G,
      Holds env left a → Holds env right b → Holds env r (a + b)) :=
  (chordAdd_sound left right).mono fun r env h a b ha hb => by
    unfold Holds
    rw [forget_add]
    exact h _ _ (forget_onCurve a) (forget_onCurve b) ha hb

/-- **The complete addition** adds the group's elements. -/
theorem completeAdd_holds (left right : PointValue) :
    Spec (CompleteAddition.completeAdd left right) (fun r env => ∀ a b : G,
      Holds env left a → Holds env right b → Holds env r (a + b)) :=
  (CompleteAddition.completeAdd_sound left right).mono fun r env h a b ha hb => by
    unfold Holds
    rw [forget_add]
    exact h _ _ (forget_onCurve a) (forget_onCurve b) ha hb

/-- **The double-and-add step** doubles an element and adds another. -/
theorem doubleAndAdd_holds (point entry : PointValue) (tangent : FieldValue) :
    Spec (DoubleAddStep.doubleAndAddOnce point entry tangent) (fun r env => ∀ a t : G,
      Holds env point a → Holds env entry t →
      ((tangent.value env : Nat) : F) = (coordinates (forget t)).1 * (coordinates (forget t)).1 +
        ((coordinates (forget t)).1 * (coordinates (forget t)).1 +
          (coordinates (forget t)).1 * (coordinates (forget t)).1) →
      Holds env r ((a + t) + a)) :=
  (doubleAndAdd_sound point entry tangent).mono fun r env h a t ha ht htangent => by
    unfold Holds
    rw [forget_add, forget_add]
    exact h _ _ (forget_onCurve a) (forget_onCurve t) ha ht htangent

/-- **The check of a curve point** gives an element of the group that is not zero, with its
negation and the square of its `x`. -/
theorem checkPoint_holds (point : PointValue) :
    Spec (checkPoint point) (fun r env => ∃ g : G, g ≠ 0 ∧ Holds env point g ∧
      Holds env ⟨point.x, r.negatedY⟩ (-g)) :=
  (checkPoint_sound point).mono fun r env ⟨x, y, hcurve, hpoint, hnegated, _⟩ => by
    refine ⟨lift (.affine x y) hcurve, (by intro h; cases h), ?_, ?_⟩
    · unfold Holds; rw [forget_lift]; exact hpoint
    · unfold Holds Encodes
      rw [coordinates_neg, forget_lift]
      exact hnegated

/-- A value with `ζ` times the `x` of a value holding `g`, and the same `y`, holds the image of
`g`. -/
theorem holds_image {env : Env} {value r : PointValue} {g : G}
    (hx : r.x.value env = zeta % 2 ^ 255 * value.x.value env % prime)
    (hy : r.y = value.y) (h : Holds env value g) :
    Holds env r (image g) := by
  unfold Holds Encodes at h ⊢
  rw [coordinates_image]
  refine ⟨?_, by rw [hy]; exact h.2⟩
  have hzeta : zeta % 2 ^ 255 = zeta := by decide
  have hprime : prime = baseModulus := rfl
  rw [hzeta, hprime] at hx
  refine eq_val_of_cast (by rw [hx]; exact Nat.mod_lt _ (by decide)) ?_
  rw [hx, ZMod.natCast_mod, Nat.cast_mul, h.1, ZMod.natCast_zmod_val]

/-- **A table's entry** holds the sum, with the square of its `x`. -/
theorem tableEntry_holds (left right : PointValue) :
    Spec (tableEntry left right) (fun r env => ∀ a b : G,
      Holds env left a → Holds env right b → Holds env r.point (a + b) ∧
        r.square.value env = r.point.x.value env * r.point.x.value env % prime) := by
  unfold tableEntry
  refine Spec.seq (completeAdd_holds left right) fun point => ?_
  refine Spec.seq (Spec.true _) fun square => ?_
  refine Spec.seq (assertProduct_spec point.x point.x square) fun _ => ?_
  exact Spec.pure fun env hsquare _ hpoint a b ha hb => ⟨hpoint a b ha hb, hsquare⟩

/-! ## A digit from the table -/

/-- The table holds, at each entry, the digit of a first sign of `1` and the other three signs
its number names, with the square of its `x`. -/
def TableHolds (env : Env) (table : Table) (p n : G) : Prop :=
  ∀ b₂ b₃ b₄ : Bool,
    Holds env (entryOf table.e0 table.e1 table.e2 table.e3 table.e4 table.e5 table.e6 table.e7
      b₂ b₃ b₄).point (digitSum p n true b₂ b₃ b₄) ∧
    (entryOf table.e0 table.e1 table.e2 table.e3 table.e4 table.e5 table.e6 table.e7
        b₂ b₃ b₄).square.value env =
      (entryOf table.e0 table.e1 table.e2 table.e3 table.e4 table.e5 table.e6 table.e7
          b₂ b₃ b₄).point.x.value env *
        (entryOf table.e0 table.e1 table.e2 table.e3 table.e4 table.e5 table.e6 table.e7
          b₂ b₃ b₄).point.x.value env % prime

/-- What an entry's values hold, of the entry three bits name. -/
theorem entryOf_apply {α β : Type} (f : α → β) (v0 v1 v2 v3 v4 v5 v6 v7 : α)
    (high middle low : Bool) :
    entryOf (f v0) (f v1) (f v2) (f v3) (f v4) (f v5) (f v6) (f v7) high middle low =
      f (entryOf v0 v1 v2 v3 v4 v5 v6 v7 high middle low) := by
  cases high <;> cases middle <;> cases low <;> rfl

/-- Three times a square, as the chip adds it, in the field. -/
theorem cast_tripled {x : F} {X square : Nat} (hX : X = x.val)
    (hsquare : square = X * X % baseModulus) :
    ((tripled baseModulus square : Nat) : F) = x * x + (x * x + x * x) := by
  subst hX hsquare
  unfold tripled
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- **A digit from the table** holds the digit of the four signs, with three times the square
of its `x`. -/
theorem signedDigit_holds (s₁ s₂ s₃ s₄ : Value 1) (table : Table) :
    Spec (signedDigit s₁ s₂ s₃ s₄ table) (fun r env => ∀ p n : G, TableHolds env table p n →
      Holds env r.1 (digitSum p n (s₁.term.eval env 0) (s₂.term.eval env 0)
        (s₃.term.eval env 0) (s₄.term.eval env 0)) ∧
      ∀ t : G, Holds env r.1 t → ((r.2.value env : Nat) : F) =
        (coordinates (forget t)).1 * (coordinates (forget t)).1 +
          ((coordinates (forget t)).1 * (coordinates (forget t)).1 +
            (coordinates (forget t)).1 * (coordinates (forget t)).1)) :=
  (signedDigit_spec s₁ s₂ s₃ s₄ table).mono fun r env h p n htable => by
    have hprime : prime = baseModulus := rfl
    have hpos : 0 < baseModulus := by decide
    have hlt : ∀ z : F, z.val < prime := fun z => by rw [hprime]; exact ZMod.val_lt z
    have hY : ∀ i, (table.entry i).point.y.value env < prime :=
      forall_fin8 (lt_of_eq_of_lt (htable false false false).1.2 (hlt _))
        (lt_of_eq_of_lt (htable false false true).1.2 (hlt _))
        (lt_of_eq_of_lt (htable false true false).1.2 (hlt _))
        (lt_of_eq_of_lt (htable false true true).1.2 (hlt _))
        (lt_of_eq_of_lt (htable true false false).1.2 (hlt _))
        (lt_of_eq_of_lt (htable true false true).1.2 (hlt _))
        (lt_of_eq_of_lt (htable true true false).1.2 (hlt _))
        (lt_of_eq_of_lt (htable true true true).1.2 (hlt _))
    have hmod : ∀ {m : Nat}, m % prime < prime := Nat.mod_lt _ (hprime ▸ hpos)
    have hS : ∀ i, (table.entry i).square.value env < prime :=
      forall_fin8 (lt_of_eq_of_lt (htable false false false).2 hmod)
        (lt_of_eq_of_lt (htable false false true).2 hmod)
        (lt_of_eq_of_lt (htable false true false).2 hmod)
        (lt_of_eq_of_lt (htable false true true).2 hmod)
        (lt_of_eq_of_lt (htable true false false).2 hmod)
        (lt_of_eq_of_lt (htable true false true).2 hmod)
        (lt_of_eq_of_lt (htable true true false).2 hmod)
        (lt_of_eq_of_lt (htable true true true).2 hmod)
    obtain ⟨hx, ht, hy⟩ := h hY hS
    generalize s₁.term.eval env 0 = b₁ at hx ht hy ⊢
    generalize s₂.term.eval env 0 = b₂ at hx ht hy ⊢
    generalize s₃.term.eval env 0 = b₃ at hx ht hy ⊢
    generalize s₄.term.eval env 0 = b₄ at hx ht hy ⊢
    -- The same for whichever entry the signs name.
    have final : ∀ (b₁ : Bool) (e : TableEntry) (T : G),
        e.point.x.value env = (coordinates (forget T)).1.val →
        e.point.y.value env = (coordinates (forget T)).2.val →
        e.square.value env = e.point.x.value env * e.point.x.value env % prime →
        r.1.x.value env = e.point.x.value env →
        r.2.value env = tripled prime (e.square.value env) →
        (r.1.y.value env = if b₁ then e.point.y.value env
          else (0 + prime - e.point.y.value env) % prime) →
        Holds env r.1 (if b₁ then T else -T) ∧
          ∀ t : G, Holds env r.1 t → ((r.2.value env : Nat) : F) =
            (coordinates (forget t)).1 * (coordinates (forget t)).1 +
              ((coordinates (forget t)).1 * (coordinates (forget t)).1 +
                (coordinates (forget t)).1 * (coordinates (forget t)).1) := by
      intro b₁ e T ex ey hsquare hx ht hy
      rw [hprime] at hy ht hsquare
      refine ⟨?_, fun t ⟨htx, _⟩ => ?_⟩
      · cases b₁ with
        | true =>
          simp only [↓reduceIte] at hy ⊢
          exact ⟨hx.trans ex, hy.trans ey⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
          refine ⟨by rw [coordinates_neg]; exact hx.trans ex, ?_⟩
          rw [coordinates_neg]
          refine eq_val_of_cast (by rw [hy]; exact Nat.mod_lt _ hpos) ?_
          rw [hy, cast_sub_mod _ _ (by rw [ey]; exact ZMod.val_lt _), Nat.cast_zero, zero_sub,
            ey, ZMod.natCast_zmod_val]
      · rw [ht]
        exact cast_tripled (hx.symm.trans htx) hsquare
    rw [← selected p n b₁ b₂ b₃ b₄]
    generalize (b₂ ^^ !b₁) = high at hx ht hy ⊢
    generalize (b₃ ^^ !b₁) = middle at hx ht hy ⊢
    generalize (b₄ ^^ !b₁) = low at hx ht hy ⊢
    obtain ⟨⟨ex, ey⟩, hsquare⟩ := htable high middle low
    cases high <;> cases middle <;> cases low <;> exact final b₁ _ _ ex ey hsquare hx ht hy

/-- **The digit of a weight** holds the group's digit of that weight. -/
theorem digitAt_holds (sub : SubScalars) (table : Table) {j : Nat} (hj : j ≤ 64) :
    Spec (digitAt sub table j) (fun r env => ∀ p n : G, TableHolds env table p n →
      Holds env r.1 (SignedSum.digitAt p n (sub.big env) j) ∧
      ∀ t : G, Holds env r.1 t → ((r.2.value env : Nat) : F) =
        (coordinates (forget t)).1 * (coordinates (forget t)).1 +
          ((coordinates (forget t)).1 * (coordinates (forget t)).1 +
            (coordinates (forget t)).1 * (coordinates (forget t)).1)) :=
  (signedDigit_holds _ _ _ _ table).mono fun r env h p n htable => by
    have := h p n htable
    rw [signBit_eval env sub 0 hj, signBit_eval env sub 1 hj, signBit_eval env sub 2 hj,
      signBit_eval env sub 3 hj] at this
    exact this

/-- **The steps of the sum**: from the sum of the digits of weight `2^k` and above, the sum of
them all. -/
theorem steps_holds (sub : SubScalars) (table : Table) :
    ∀ (k : Nat), k ≤ 64 → ∀ sum : PointValue,
      Spec (steps sub table sum (List.range k).reverse) (fun r env => ∀ p n : G,
        TableHolds env table p n → Holds env sum (partialSum p n (sub.big env) k) →
        Holds env r (partialSum p n (sub.big env) 0))
  | 0, _, sum => Spec.pure fun _ _ _ _ h => h
  | k + 1, hk, sum => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    unfold steps
    refine Spec.seq (digitAt_holds sub table (Nat.le_of_succ_le hk)) fun r => ?_
    obtain ⟨digit, tangent⟩ := r
    dsimp only
    refine Spec.seq (doubleAndAdd_holds sum digit tangent) fun next => ?_
    refine (steps_holds sub table k (Nat.le_of_succ_le hk) next).mono
      fun r env h hnext hdigit p n htable hsum => ?_
    obtain ⟨hd, htangent⟩ := hdigit p n htable
    refine h p n htable ?_
    rw [partialSum_step p n (sub.big env) (show k < 65 by omega)]
    exact hnext _ _ hsum hd (htangent _ hd)

/-! ## The multiplication -/

/-- Values hold at most one element of the group. -/
theorem holds_unique {env : Env} {value : PointValue} {a b : G} (ha : Holds env value a)
    (hb : Holds env value b) : a = b := by
  have hx : (coordinates (forget a)).1 = (coordinates (forget b)).1 :=
    ZMod.val_injective _ (ha.1.symm.trans hb.1)
  have hy : (coordinates (forget a)).2 = (coordinates (forget b)).2 :=
    ZMod.val_injective _ (ha.2.symm.trans hb.2)
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | some u v hv => exact absurd hy.symm (affine_y_ne_zero ((nonsingular u v).mp hv))
  | some x y hxy =>
    cases b with
    | zero => exact absurd hy (affine_y_ne_zero ((nonsingular x y).mp hxy))
    | some u v hv =>
      have hx' : x = u := hx
      have hy' : y = v := hy
      subst hx' hy'
      rfl

/-- **The masked pair** holds `a g + c h`, for the two bits. -/
theorem maskedPair_holds (a c : Value 1) (first second both : PointValue) :
    Spec (maskedPair a c first second both) (fun r env => ∀ g h : G,
      Holds env first g → Holds env second h → Holds env both (g + h) →
      Holds env r (combine ((a.term.eval env 0).toNat : Int) 0 g +
        combine ((c.term.eval env 0).toNat : Int) 0 h)) :=
  (maskedPair_spec a c first second both).mono fun r env ⟨hx, hy⟩ g h hg hh hboth => by
    generalize a.term.eval env 0 = ba at hx hy ⊢
    generalize c.term.eval env 0 = bc at hx hy ⊢
    cases ba <;> cases bc <;> simp only [picked, Bool.false_eq_true, ↓reduceIte] at hx hy
    · rw [show combine ((false.toNat : Nat) : Int) 0 g + combine ((false.toNat : Nat) : Int) 0 h =
        0 by simp [combine]]
      exact ⟨hx.trans ZMod.val_zero.symm, hy.trans ZMod.val_zero.symm⟩
    · rw [show combine ((false.toNat : Nat) : Int) 0 g + combine ((true.toNat : Nat) : Int) 0 h =
        h by simp [combine]]
      exact ⟨hx.trans hh.1, hy.trans hh.2⟩
    · rw [show combine ((true.toNat : Nat) : Int) 0 g + combine ((false.toNat : Nat) : Int) 0 h =
        g by simp [combine]]
      exact ⟨hx.trans hg.1, hy.trans hg.2⟩
    · rw [show combine ((true.toNat : Nat) : Int) 0 g + combine ((true.toNat : Nat) : Int) 0 h =
        g + h by simp [combine]]
      exact ⟨hx.trans hboth.1, hy.trans hboth.2⟩

/-- The signed digits of a sub-scalar's `E` come to the sub-scalar plus its `e`. -/
theorem partialValue_zero {E e : Nat} (hE : E < 2 ^ 65) :
    partialValue E 0 = subInteger E e + e := by
  unfold partialValue subInteger
  rw [Nat.pow_zero, Nat.div_one, signedValue_eq, Nat.mod_eq_of_lt hE]
  ring

/-- **The scalar multiplication is sound.** Where its constraints hold, the point's values hold
an element `p` of the curve's group that is not zero, and the result holds `k p`, for `k` the
number the scalar's values hold. -/
theorem scalarMultiply_sound (point : PointValue) (k : FieldValue) :
    Spec (scalarMultiply point k) (fun r env => ∃ p : G, p ≠ 0 ∧ Holds env point p ∧
      Holds env r ((k.value env : Int) • p)) := by
  unfold scalarMultiply
  refine composite_spec ?_
  refine Spec.seq (Spec.true _) fun x => ?_
  refine Spec.seq (Spec.true _) fun y => ?_
  refine Spec.seq (checkPoint_holds point) fun cp => ?_
  refine Spec.seq (checkPoint_holds ⟨x, y⟩) fun cq => ?_
  dsimp only
  refine Spec.seq (endomorphism_spec point) fun image => ?_
  refine Spec.seq (endomorphism_spec ⟨x, y⟩) fun imageQ => ?_
  refine Spec.seq (chordAdd_holds point image) fun plus => ?_
  refine Spec.seq (chordAdd_holds point ⟨image.x, cp.negatedY⟩) fun minus => ?_
  refine Spec.seq (chordAdd_holds ⟨x, y⟩ imageQ) fun r0 => ?_
  refine Spec.seq (chordAdd_holds ⟨x, y⟩ ⟨imageQ.x, cq.negatedY⟩) fun r1 => ?_
  refine Spec.seq (chordAdd_holds ⟨x, cq.negatedY⟩ imageQ) fun r2 => ?_
  refine Spec.seq (chordAdd_holds ⟨x, cq.negatedY⟩ ⟨imageQ.x, cq.negatedY⟩) fun r3 => ?_
  refine Spec.seq (tableEntry_holds minus r0) fun e0 => ?_
  refine Spec.seq (tableEntry_holds minus r1) fun e1 => ?_
  refine Spec.seq (tableEntry_holds minus r2) fun e2 => ?_
  refine Spec.seq (tableEntry_holds minus r3) fun e3 => ?_
  refine Spec.seq (tableEntry_holds plus r0) fun e4 => ?_
  refine Spec.seq (tableEntry_holds plus r1) fun e5 => ?_
  refine Spec.seq (tableEntry_holds plus r2) fun e6 => ?_
  refine Spec.seq (tableEntry_holds plus r3) fun e7 => ?_
  refine Spec.seq (splitScalar_spec k) fun sub => ?_
  refine Spec.seq (digitAt_holds sub ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ (Nat.le_refl 64))
    fun first => ?_
  obtain ⟨first, firstTangent⟩ := first
  dsimp only
  refine Spec.seq (steps_holds sub ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ 64 (Nat.le_refl 64) first)
    fun sum => ?_
  refine Spec.seq (maskedPair_holds (lowBit sub 0) (lowBit sub 1) point image plus)
    fun left => ?_
  refine Spec.seq (maskedPair_holds (lowBit sub 2) (lowBit sub 3) ⟨x, cq.negatedY⟩
    ⟨imageQ.x, cq.negatedY⟩ r3) fun right => ?_
  refine Spec.seq (completeAdd_holds left right) fun correction => ?_
  refine Spec.seq (assertFieldEqual_spec sum.x correction.x) fun _ => ?_
  refine Spec.seq (assertFieldEqual_spec sum.y correction.y) fun _ => ?_
  refine Spec.pure fun env hsameY hsameX hcorrection hright hleft hsum hfirst hsplit he7 he6 he5
    he4 he3 he2 he1 he0 hr3 hr2 hr1 hr0 hminus hplus himageQ himage hcq hcp _ _ => ?_
  obtain ⟨p, hp, hP, hNegP⟩ := hcp
  obtain ⟨q, -, hQ, hNegQ⟩ := hcq
  refine ⟨p, hp, hP, ?_⟩
  -- The images.
  have hImage : Holds env image (ScalarSplit.image p) :=
    holds_image (value := point) (r := image) himage.1 himage.2 hP
  have hImageNeg : Holds env ⟨image.x, cp.negatedY⟩ (ScalarSplit.image (-p)) :=
    holds_image (value := ⟨point.x, cp.negatedY⟩) (r := ⟨image.x, cp.negatedY⟩) himage.1 rfl
      hNegP
  have hImageQ : Holds env imageQ (ScalarSplit.image q) :=
    holds_image (value := ⟨x, y⟩) (r := imageQ) himageQ.1 himageQ.2 hQ
  have hImageNegQ : Holds env ⟨imageQ.x, cq.negatedY⟩ (ScalarSplit.image (-q)) :=
    holds_image (value := ⟨x, cq.negatedY⟩) (r := ⟨imageQ.x, cq.negatedY⟩) himageQ.1 rfl
      hNegQ
  -- The table.
  have hPlus := hplus _ _ hP hImage
  have hMinus := hminus _ _ hP hImageNeg
  have h0 := hr0 _ _ hQ hImageQ
  have h1 := hr1 _ _ hQ hImageNegQ
  have h2 := hr2 _ _ hNegQ hImageQ
  have h3 := hr3 _ _ hNegQ hImageNegQ
  have htable : TableHolds env ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ p (-q) := by
    intro b₂ b₃ b₄
    rw [entry_eq]
    cases b₂ <;> cases b₃ <;> cases b₄
    · exact he0 _ _ hMinus h0
    · exact he1 _ _ hMinus h1
    · exact he2 _ _ hMinus h2
    · exact he3 _ _ hMinus h3
    · exact he4 _ _ hPlus h0
    · exact he5 _ _ hPlus h1
    · exact he6 _ _ hPlus h2
    · exact he7 _ _ hPlus h3
  -- The sum of the digits, and what it is compared with.
  have hSum := hsum p (-q) htable (by
    rw [partialSum_start]; exact (hfirst p (-q) htable).1)
  have hLeft := hleft _ _ hP hImage hPlus
  have hRight := hright _ _ hNegQ hImageNegQ h3
  have hCorrection := hcorrection _ _ hLeft hRight
  rw [lowBit_eval, lowBit_eval] at hLeft hRight hCorrection
  rw [lowBit_eval, lowBit_eval] at hCorrection
  have hcheck := holds_unique hSum
    ⟨hsameX.trans hCorrection.1, hsameY.trans hCorrection.2⟩
  -- The split, as integers.
  have hE : ∀ i, sub.big env i < 2 ^ 65 := fun i => SubScalars.big_lt env sub i
  have he : ∀ i, (sub.low env i).toNat ≤ 1 := fun i => toNat_bit_le _
  obtain ⟨hcongruence, hnonzero⟩ := splitHolds_integers (E := sub.big env)
    (e := fun i => (sub.low env i).toNat) hE he hsplit
  have hmultiple := SignedSum.multiple p q (k.value env) (sub.big env)
    (fun i => ((sub.low env i).toNat : Int))
    (fun i => subInteger (sub.big env i) (sub.low env i).toNat)
    (fun i => partialValue_zero (hE i)) (subInteger_range (hE 2) (he 2))
    (subInteger_range (hE 3) (he 3)) hnonzero hcongruence (by
      rw [hcheck]
      simp only [combine, image_neg]
      abel)
  rw [← hmultiple]
  exact hQ

/-- A multiple in the group is the specification's multiple of its point. -/
theorem forget_nsmul (g : G) : ∀ n : Nat, forget (n • g) = (forget g).multiple n
  | 0 => by rw [zero_nsmul]; rfl
  | n + 1 => by rw [succ_nsmul, forget_add, forget_nsmul g n]; rfl

/-- **The scalar multiplication is the specification's.** Where its constraints hold, the
point's values hold a point `P` of the curve that is not the point at infinity, and the result
holds `[k] P`, for `k` the number the scalar's values hold. -/
theorem scalarMultiply_multiple (point : PointValue) (k : FieldValue) :
    Spec (scalarMultiply point k) (fun r env => ∃ P : Point, P.onCurve ∧ P ≠ .identity ∧
      Encodes env point P ∧ Encodes env r (P.multiple (k.value env))) :=
  (scalarMultiply_sound point k).mono fun r env ⟨p, hp, hpoint, hresult⟩ => by
    refine ⟨forget p, forget_onCurve p, fun h => hp ?_, hpoint, ?_⟩
    · cases p with
      | zero => rfl
      | some x y hxy => cases h
    · rw [← forget_nsmul, ← natCast_zsmul]
      exact hresult

end Gadgets.ScalarMultiplication
