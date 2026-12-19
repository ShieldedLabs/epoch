import Epoch.Gadgets.SignedDigit
import Epoch.Proofs.Gadgets.Chord

/-!
# The signed digit chip, proved

Where the signed digit chip's constraints hold, what it gives out is the table's entry its signs
name, with `y` negated for a negative first sign (`digit_sound`).
-/

namespace Gadgets.SignedDigit

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord

/-- One of eight, by three bits: number `4 high + 2 middle + low`. -/
def entryOf {α : Type} (v0 v1 v2 v3 v4 v5 v6 v7 : α) (high middle low : Bool) : α :=
  if high then (if middle then (if low then v7 else v6) else (if low then v5 else v4))
  else (if middle then (if low then v3 else v2) else (if low then v1 else v0))

theorem entryOf_lt {p v0 v1 v2 v3 v4 v5 v6 v7 : Nat} (h0 : v0 < p) (h1 : v1 < p) (h2 : v2 < p)
    (h3 : v3 < p) (h4 : v4 < p) (h5 : v5 < p) (h6 : v6 < p) (h7 : v7 < p)
    (high middle low : Bool) : entryOf v0 v1 v2 v3 v4 v5 v6 v7 high middle low < p := by
  cases high <;> cases middle <;> cases low <;> assumption

theorem pick_spec (high middle low : Vec 1) (e0 e1 e2 e3 e4 e5 e6 e7 : Limbs) :
    ChipSpec (pick high middle low e0 e1 e2 e3 e4 e5 e6 e7) (fun r F v =>
      r.value F v = entryOf (e0.value F v) (e1.value F v) (e2.value F v) (e3.value F v)
        (e4.value F v) (e5.value F v) (e6.value F v) (e7.value F v) (F.val v high.expr 0)
        (F.val v middle.expr 0) (F.val v low.expr 0)) := by
  unfold pick
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (select_spec low e1 e0) wf fun p0 s wf => ?_
  refine ChipSpec.step (select_spec low e3 e2) wf fun p1 s wf => ?_
  refine ChipSpec.step (select_spec low e5 e4) wf fun p2 s wf => ?_
  refine ChipSpec.step (select_spec low e7 e6) wf fun p3 s wf => ?_
  refine ChipSpec.step (select_spec middle p1 p0) wf fun q0 s wf => ?_
  refine ChipSpec.step (select_spec middle p3 p2) wf fun q1 s wf => ?_
  refine ChipSpec.last (select_spec high q1 q0) wf fun r F v h0 h1 h2 h3 h4 h5 h6 => ?_
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  rw [h6, h5, h4, h3, h2, h1, h0]
  rfl

/-- The entry's limbs are the inputs of the three names. -/
def Entry.Named (e : Entry) (x y square : String) (F : BuildState) (v : Nat → Bits) : Prop :=
  e.x.Named x F v ∧ e.y.Named y F v ∧ e.square.Named square F v

theorem entry_spec (x y t : String) :
    ChipSpec (entry x y t) (fun e F v => e.Named x y t F v) := by
  unfold entry
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec x) wf fun ex s wf => ?_
  refine ChipSpec.step (limbs_spec y) wf fun ey s wf => ?_
  refine ChipSpec.step (limbs_spec t) wf fun et s wf => ?_
  exact ChipSpec.done wf fun F v hx hy ht => ⟨hx, hy, ht⟩

/-- Three times a square, modulo `p`, as the chip adds it. -/
def tripled (p square : Nat) : Nat := (square + (square + square) % p) % p

/-- What the chip gives out, for the four signs' bits and the entries' values: the entry the
other three signs name, each flipped for a negative first sign; with `y` negated for one, and
with three times the square of its `x`. -/
def DigitRelation (p : Nat) (s₁ s₂ s₃ s₄ : Bool) (x y t : Fin 8 → Nat) (outX outY outT : Nat) :
    Prop :=
  outX = entryOf (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (s₂ ^^ !s₁) (s₃ ^^ !s₁)
      (s₄ ^^ !s₁) ∧
    outT = tripled p (entryOf (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (s₂ ^^ !s₁)
      (s₃ ^^ !s₁) (s₄ ^^ !s₁)) ∧
    outY = if s₁ then entryOf (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (s₂ ^^ !s₁)
        (s₃ ^^ !s₁) (s₄ ^^ !s₁)
      else (0 + p - entryOf (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (s₂ ^^ !s₁)
        (s₃ ^^ !s₁) (s₄ ^^ !s₁)) % p

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The signed digit chip's program.** For entries with `y` and the square below the prime,
what it gives out satisfies `DigitRelation`. -/
theorem program_spec :
    ChipSpec program (fun _ F v => ∃ (s₁ s₂ s₃ s₄ : Vec 1) (e : Fin 8 → Entry) (outX outY outT : Limbs),
      F.Input v "sign1" s₁ ∧ F.Input v "sign2" s₂ ∧ F.Input v "sign3" s₃ ∧
        F.Input v "sign4" s₄ ∧ (e 0).Named "x0" "y0" "s0" F v ∧ (e 1).Named "x1" "y1" "s1" F v ∧
        (e 2).Named "x2" "y2" "s2" F v ∧ (e 3).Named "x3" "y3" "s3" F v ∧
        (e 4).Named "x4" "y4" "s4" F v ∧ (e 5).Named "x5" "y5" "s5" F v ∧
        (e 6).Named "x6" "y6" "s6" F v ∧ (e 7).Named "x7" "y7" "s7" F v ∧
        outX.NamedOutput "x" F v ∧ outY.NamedOutput "y" F v ∧ outT.NamedOutput "t" F v ∧
        ((∀ i, (e i).y.value F v < prime) → (∀ i, (e i).square.value F v < prime) →
          DigitRelation prime (F.val v s₁.expr 0) (F.val v s₂.expr 0)
            (F.val v s₃.expr 0) (F.val v s₄.expr 0) (fun i => (e i).x.value F v)
            (fun i => (e i).y.value F v) (fun i => (e i).square.value F v) (outX.value F v)
            (outY.value F v) (outT.value F v))) := by
  unfold program inputs checks
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (input_spec "sign1" 1) wf fun positive s wf => ?_
  refine ChipSpec.step (input_spec "sign2" 1) wf fun b₂ s wf => ?_
  refine ChipSpec.step (input_spec "sign3" 1) wf fun b₃ s wf => ?_
  refine ChipSpec.step (input_spec "sign4" 1) wf fun b₄ s wf => ?_
  refine ChipSpec.step (entry_spec "x0" "y0" "s0") wf fun e0 s wf => ?_
  refine ChipSpec.step (entry_spec "x1" "y1" "s1") wf fun e1 s wf => ?_
  refine ChipSpec.step (entry_spec "x2" "y2" "s2") wf fun e2 s wf => ?_
  refine ChipSpec.step (entry_spec "x3" "y3" "s3") wf fun e3 s wf => ?_
  refine ChipSpec.step (entry_spec "x4" "y4" "s4") wf fun e4 s wf => ?_
  refine ChipSpec.step (entry_spec "x5" "y5" "s5") wf fun e5 s wf => ?_
  refine ChipSpec.step (entry_spec "x6" "y6" "s6") wf fun e6 s wf => ?_
  refine ChipSpec.step (entry_spec "x7" "y7" "s7") wf fun e7 s wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
  refine ChipSpec.step (xor_spec positive one) wf fun flip s wf => ?_
  refine ChipSpec.step (xor_spec b₂ flip) wf fun high s wf => ?_
  refine ChipSpec.step (xor_spec b₃ flip) wf fun middle s wf => ?_
  refine ChipSpec.step (xor_spec b₄ flip) wf fun low s wf => ?_
  refine ChipSpec.step (pick_spec high middle low e0.x e1.x e2.x e3.x e4.x e5.x e6.x e7.x) wf
    fun x s wf => ?_
  refine ChipSpec.step (pick_spec high middle low e0.y e1.y e2.y e3.y e4.y e5.y e6.y e7.y) wf
    fun y s wf => ?_
  refine ChipSpec.step (pick_spec high middle low e0.square e1.square e2.square e3.square
    e4.square e5.square e6.square e7.square) wf fun square s wf => ?_
  refine ChipSpec.step (addField_spec square square) wf fun twice s wf => ?_
  refine ChipSpec.step (addField_spec square twice) wf fun tangent s wf => ?_
  refine ChipSpec.step (constant_spec 64 0) wf fun z0 s wf => ?_
  refine ChipSpec.step (constant_spec 64 0) wf fun z1 s wf => ?_
  refine ChipSpec.step (constant_spec 64 0) wf fun z2 s wf => ?_
  refine ChipSpec.step (constant_spec 63 0) wf fun z3 s wf => ?_
  refine ChipSpec.step (subtract_spec ⟨z0, z1, z2, z3⟩ y) wf fun negated s wf => ?_
  refine ChipSpec.step (choose_spec positive y negated) wf fun signed s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "x" x) wf fun _ s wf => ?_
  refine ChipSpec.step (Limbs.output_spec "y" signed) wf fun _ s wf => ?_
  refine ChipSpec.last (Limbs.output_spec "t" tangent) wf
    fun _ F v hs₁ hs₂ hs₃ hs₄ h0 h1 h2 h3 h4 h5 h6 h7 hone hflip hhigh hmiddle hlow
      hx hy ht htwice htangent hz0 hz1 hz2 hz3 hnegated hsigned ox oy ot => ?_
  refine ⟨positive, b₂, b₃, b₄, fun i => [e0, e1, e2, e3, e4, e5, e6, e7][i], x, signed, tangent,
    hs₁, hs₂, hs₃, hs₄, h0, h1, h2, h3, h4, h5, h6, h7, ox, oy, ot, fun hY hS => ?_⟩
  dsimp only at hone hflip hhigh hmiddle hlow hx hy ht hnegated hsigned
  dsimp only at htwice htangent
  have hone0 : F.val v one.expr 0 = true := by rw [hone]; decide
  have hflip0 : F.val v flip.expr 0 = !F.val v positive.expr 0 := by
    rw [hflip]; dsimp only; rw [hone0, Bool.xor_true]
  have hhigh0 : F.val v high.expr 0 = (F.val v b₂.expr 0 ^^ !F.val v positive.expr 0) := by
    rw [hhigh]; dsimp only; rw [hflip0]
  have hmiddle0 : F.val v middle.expr 0 = (F.val v b₃.expr 0 ^^ !F.val v positive.expr 0) := by
    rw [hmiddle]; dsimp only; rw [hflip0]
  have hlow0 : F.val v low.expr 0 = (F.val v b₄.expr 0 ^^ !F.val v positive.expr 0) := by
    rw [hlow]; dsimp only; rw [hflip0]
  rw [hhigh0, hmiddle0, hlow0] at hx hy ht
  have hzero : Limbs.value ⟨z0, z1, z2, z3⟩ F v = 0 := by
    have h64 : ∀ z : Vec 64, (F.val v z.expr = fun i => (0 : Nat).testBit i) →
        valueOf F v z = 0 := fun z hz => by
      rw [valueOf, hz]; exact number_zero 64 fun i _ => Nat.zero_testBit i
    have h63 : valueOf F v z3 = 0 := by
      rw [valueOf, hz3]; exact number_zero 63 fun i _ => Nat.zero_testBit i
    rw [Limbs.value_words, toNat_word, toNat_word, toNat_word, toNat_word, h64 z0 hz0,
      h64 z1 hz1, h64 z2 hz2, h63]
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) (hY 0)
  have hylt : y.value F v < prime := by
    rw [hy]
    exact entryOf_lt (hY 0) (hY 1) (hY 2) (hY 3) (hY 4) (hY 5) (hY 6) (hY 7) _ _ _
  have hneg := hnegated (by rw [hzero]; exact hpos) hylt
  rw [hzero, hy] at hneg
  have hslt : square.value F v < prime := by
    rw [ht]
    exact entryOf_lt (hS 0) (hS 1) (hS 2) (hS 3) (hS 4) (hS 5) (hS 6) (hS 7) _ _ _
  have htwice' := htwice hslt hslt
  have htangent' := htangent hslt (htwice' ▸ Nat.mod_lt _ hpos)
  rw [htwice', ht] at htangent'
  refine ⟨hx, htangent', ?_⟩
  rw [hsigned, hneg, hy]
  rfl

/-! ## The chip -/

theorem digitChip_sound : digitChip.Sound = true := digit.sound.2.1

/-- A statement of each of eight, from each one's. -/
theorem forall_fin8 {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6 | 7 => h7

/-- The name of entry `i`'s `x`, `y` or square, for `value` one of `"x"`, `"y"` and `"s"`. -/
def entryName (value : String) (i : Fin 8) : String := value ++ toString i.val

/-- **Soundness of the signed digit chip.** If its constraints hold on committed vectors `v`,
then for entries with `y` and the square below the prime, what it gives out is the entry its
signs name, with `y` negated for a negative first sign and three times the square. -/
theorem digit_sound (v : Nat → Bits) (h : digitChip.Holds v) :
    (∀ i, chipValue v digitChip.input (entryName "y" i) < prime) →
    (∀ i, chipValue v digitChip.input (entryName "s" i) < prime) →
      DigitRelation prime (v (digitChip.input "sign1") 0) (v (digitChip.input "sign2") 0)
        (v (digitChip.input "sign3") 0) (v (digitChip.input "sign4") 0)
        (fun i => chipValue v digitChip.input (entryName "x" i))
        (fun i => chipValue v digitChip.input (entryName "y" i))
        (fun i => chipValue v digitChip.input (entryName "s" i))
        (chipValue v digitChip.output "x") (chipValue v digitChip.output "y")
        (chipValue v digitChip.output "t") := by
  obtain ⟨-, F, hF, s₁, s₂, s₃, s₄, e, outX, outY, outT, hs₁, hs₂, hs₃, hs₄, h0, h1, h2, h3, h4, h5, h6, h7, ox, oy,
    ot, hrelation⟩ := program_spec.holds_declared digitChip_eq.symm digitChip_sound v h
  have hsound := digitChip_sound
  have hx : (fun i => (e i).x.value F v) =
      fun i => chipValue v digitChip.input (entryName "x" i) :=
    funext (forall_fin8 (h0.1.value hF hsound) (h1.1.value hF hsound) (h2.1.value hF hsound)
      (h3.1.value hF hsound) (h4.1.value hF hsound) (h5.1.value hF hsound)
      (h6.1.value hF hsound) (h7.1.value hF hsound))
  have hy : (fun i => (e i).y.value F v) =
      fun i => chipValue v digitChip.input (entryName "y" i) :=
    funext (forall_fin8 (h0.2.1.value hF hsound) (h1.2.1.value hF hsound)
      (h2.2.1.value hF hsound) (h3.2.1.value hF hsound) (h4.2.1.value hF hsound)
      (h5.2.1.value hF hsound) (h6.2.1.value hF hsound) (h7.2.1.value hF hsound))
  have ht : (fun i => (e i).square.value F v) =
      fun i => chipValue v digitChip.input (entryName "s" i) :=
    funext (forall_fin8 (h0.2.2.value hF hsound) (h1.2.2.value hF hsound)
      (h2.2.2.value hF hsound) (h3.2.2.value hF hsound) (h4.2.2.value hF hsound)
      (h5.2.2.value hF hsound) (h6.2.2.value hF hsound) (h7.2.2.value hF hsound))
  intro hY hS
  have hrel := hrelation (fun i => by rw [congrFun hy i]; exact hY i)
    (fun i => by rw [congrFun ht i]; exact hS i)
  rw [hx, hy, ht, hs₁.val_eq (hF ▸ hsound), hs₂.val_eq (hF ▸ hsound),
    hs₃.val_eq (hF ▸ hsound), hs₄.val_eq (hF ▸ hsound), hF, ox.value hF hsound, oy.value hF hsound,
    ot.value hF hsound] at hrel
  exact hrel

end Gadgets.SignedDigit
