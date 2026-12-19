import Epoch.Gadgets.PowerRound
import Epoch.Proofs.Gadgets.FieldRow
import Epoch.Proofs.Gadgets.FieldLimbs
import Epoch.Proofs.Gadgets.FieldHint

/-!
# The power round chip, proved

Where the power round chip's constraints hold, its values satisfy the round's five equations
modulo the prime.
-/

namespace Gadgets.PowerRound

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct

/-! ## From the congruences to the equations -/

/-- The moduli's least common multiple exceeds both sides of a row's equation, whose quotient
has one bit more than a field value. -/
theorem moduli_lcm_wide : 2 ^ 510 + 2 ^ 505 ≤ moduli.foldl Nat.lcm 1 := by decide +kernel

/-- Two numbers below `2^510 + 2^505` that agree modulo every modulus are equal. -/
theorem eq_of_moduli_wide (x y : Nat) (hx : x < 2 ^ 510 + 2 ^ 505) (hy : y < 2 ^ 510 + 2 ^ 505)
    (h : ∀ m ∈ moduli, ∃ w : Int, (x : Int) = y + m * w) : x = y := by
  have hdvd : ∀ m ∈ moduli, m ∣ ((x : Int) - y).natAbs := fun m hm => by
    obtain ⟨w, hw⟩ := h m hm
    exact Int.ofNat_dvd_left.mp ⟨w, by omega⟩
  have hlcm := lcm_dvd_of_all moduli 1 _ (Nat.one_dvd _) hdvd
  have hbound : ((x : Int) - y).natAbs < moduli.foldl Nat.lcm 1 :=
    Nat.lt_of_lt_of_le (by omega) moduli_lcm_wide
  have hzero := Nat.eq_zero_of_dvd_of_lt hlcm hbound
  omega

/-- A product of two numbers below the prime is below its square. -/
theorem mul_lt_square {a b : Nat} (ha : a < prime) (hb : b < prime) : a * b < prime * prime :=
  Nat.mul_lt_mul'' ha hb

/-- Three products of numbers below the prime are below `2^510`. -/
theorem three_squares : 3 * (prime * prime) ≤ 2 ^ 510 := by decide +kernel

/-- The right side of a row's equation is below `2^510 + 2^505`. -/
theorem row_right_lt {Q T R : Nat} (hQ : Q < 2 ^ 255) (hT : T ≤ 1) (hR : R < 2 ^ 255) :
    prime * (Q + 2 ^ 255 * T) + R < 2 ^ 510 + 2 ^ 505 := by
  have h₁ : Q + 2 ^ 255 * T ≤ 2 ^ 256 - 1 := by omega
  have h₂ := Nat.mul_le_mul_left prime h₁
  have h₃ : prime * (2 ^ 256 - 1) + 2 ^ 255 ≤ 2 ^ 510 + 2 ^ 505 := by decide +kernel
  omega

/-- **The first row's equation**, from its congruences. -/
theorem unit_of_congruences {A B C₁ V₁ C₂ V₂ Q T R : Nat} (hA : A < prime) (hB : B < prime)
    (hC₁ : C₁ < prime) (hV₁ : V₁ < prime) (hC₂ : C₂ < prime) (hV₂ : V₂ < prime)
    (hQ : Q < 2 ^ 255) (hT : T ≤ 1) (hR : R < 2 ^ 255)
    (h : ∀ m ∈ moduli, ∃ w : Int, (A : Int) * B =
      prime * Q + prime * 2 ^ 255 * T + R - C₁ * V₁ - C₂ * V₂ + m * w) :
    A * B + C₁ * V₁ + C₂ * V₂ = prime * (Q + 2 ^ 255 * T) + R := by
  have h₁ := mul_lt_square hA hB
  have h₂ := mul_lt_square hC₁ hV₁
  have h₃ := mul_lt_square hC₂ hV₂
  have h₄ := three_squares
  refine eq_of_moduli_wide _ _ (by omega) (row_right_lt hQ hT hR) fun m hm => ?_
  obtain ⟨w, hw⟩ := h m hm
  refine ⟨w, ?_⟩
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  grind

/-- **Another row's equation**, from its congruences. -/
theorem other_of_congruences {C₀ U C₁ V₁ C₂ V₂ Q T R : Nat} (hC₀ : C₀ < prime) (hU : U < prime)
    (hC₁ : C₁ < prime) (hV₁ : V₁ < prime) (hC₂ : C₂ < prime) (hV₂ : V₂ < prime)
    (hQ : Q < 2 ^ 255) (hT : T ≤ 1) (hR : R < 2 ^ 255)
    (h : ∀ m ∈ moduli, ∃ w : Int,
      (prime : Int) * Q + prime * 2 ^ 255 * T + R - C₀ * U - C₁ * V₁ - C₂ * V₂ = m * w) :
    C₀ * U + C₁ * V₁ + C₂ * V₂ = prime * (Q + 2 ^ 255 * T) + R := by
  have h₁ := mul_lt_square hC₀ hU
  have h₂ := mul_lt_square hC₁ hV₁
  have h₃ := mul_lt_square hC₂ hV₂
  have h₄ := three_squares
  refine eq_of_moduli_wide _ _ (by omega) (row_right_lt hQ hT hR) fun m hm => ?_
  obtain ⟨w, hw⟩ := h m hm
  refine ⟨-w, ?_⟩
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  grind

/-! ## The equations modulo one modulus -/

/-- A row's sum, for the first row's terms. -/
theorem rowSum_unit (rows : Rows) (F : BuildState) (v : Nat → Bits) {w : Nat}
    (q r v1 v2 : Vec w) (top : Vec 1) :
    rowSum F v (unitTerms rows q r v1 v2 top) =
      prime * valueOf F v q + prime * 2 ^ 255 * valueOf F v top + valueOf F v r -
        rows.unit.1 * valueOf F v v1 - rows.unit.2 * valueOf F v v2 := by
  simp only [rowSum, unitTerms, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-- A row's sum, for another row's terms. -/
theorem rowSum_other (c : Nat × Nat × Nat) (F : BuildState) (v : Nat → Bits) {w : Nat}
    (q r u v1 v2 : Vec w) (top : Vec 1) :
    rowSum F v (otherTerms c q r u v1 v2 top) =
      prime * valueOf F v q + prime * 2 ^ 255 * valueOf F v top + valueOf F v r -
        c.1 * valueOf F v u - c.2.1 * valueOf F v v1 - c.2.2 * valueOf F v v2 := by
  simp only [rowSum, otherTerms, term, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-- A bit of `tops`, as a word of one bit, holds the bit. -/
theorem valueOf_top {F : BuildState} {v : Nat → Bits} {tops : Vec 3} {top : Vec 1} {i : Nat}
    (h : F.val v top.expr = fun j => F.val v tops.expr (j + i)) :
    valueOf F v top = (F.val v tops.expr i).toNat := by
  rw [valueOf, h, number_one, Nat.zero_add]

/-- The round's five equations on words, modulo `M` for the squares and the two other rows and
modulo `M'` for the first row. -/
def Congruent (rows : Rows) (M M' : Int) (X SQ SQQ F4 FQ V1 V2 UQ U LQ L RQ R T0 T1 T2 : Nat) :
    Prop :=
  ∃ w₁ w₂ w₃ w₄ w₅ : Int,
    (X : Int) * X = prime * SQQ + SQ + M * w₁ ∧
    (SQ : Int) * SQ = prime * FQ + F4 + M * w₂ ∧
    (X : Int) * F4 = prime * UQ + prime * 2 ^ 255 * T0 + U - rows.unit.1 * V1 -
      rows.unit.2 * V2 + M' * w₃ ∧
    (prime : Int) * LQ + prime * 2 ^ 255 * T1 + L - rows.left.1 * U - rows.left.2.1 * V1 -
      rows.left.2.2 * V2 = M * w₄ ∧
    (prime : Int) * RQ + prime * 2 ^ 255 * T2 + R - rows.right.1 * U - rows.right.2.1 * V1 -
      rows.right.2.2 * V2 = M * w₅

-- Nothing below computes the prime or its digits: they stay names.
attribute [local irreducible] shortDigits prime in
/-- **The five equations modulo one modulus**, on the words given. -/
theorem congruences_spec (rows : Rows) (columns : Nat) (hk : 0 < columns)
    (hfuel : columns ≤ 298) (wrap : Wrap) {w : Nat}
    (x square squareQ fourth fourthQ v1 v2 unitQ unit leftQ left rightQ right : Vec w)
    (tops : Vec 3) :
    ChipSpec (congruences rows columns wrap x square squareQ fourth fourthQ v1 v2 unitQ unit
      leftQ left rightQ right tops) (fun _ F v =>
      Congruent rows ({ wrap } : Summands columns).modulus (rowModulus wrap columns)
        (valueOf F v x) (valueOf F v square) (valueOf F v squareQ) (valueOf F v fourth)
        (valueOf F v fourthQ) (valueOf F v v1) (valueOf F v v2) (valueOf F v unitQ)
        (valueOf F v unit) (valueOf F v leftQ) (valueOf F v left) (valueOf F v rightQ)
        (valueOf F v right) (F.val v tops.expr 0).toNat (F.val v tops.expr 1).toNat
        (F.val v tops.expr 2).toNat) := by
  unfold congruences
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (slice_spec tops 0 1) wf fun top0 st wf => ?_
  refine ChipSpec.step (slice_spec tops 1 1) wf fun top1 st wf => ?_
  refine ChipSpec.step (slice_spec tops 2 1) wf fun top2 st wf => ?_
  refine ChipSpec.step (squareCongruence_spec columns hk hfuel wrap x squareQ square) wf
    fun _ st wf => ?_
  refine ChipSpec.step (squareCongruence_spec columns hk hfuel wrap square fourthQ fourth) wf
    fun _ st wf => ?_
  refine ChipSpec.step (rowCongruence_spec columns hk hfuel wrap x fourth _) wf fun _ st wf => ?_
  refine ChipSpec.step (linearCongruence_spec columns hk hfuel wrap _) wf fun _ st wf => ?_
  refine ChipSpec.last (linearCongruence_spec columns hk hfuel wrap _) wf
    fun _ F v h0 h1 h2 hsquare hfourth hunit hleft hright => ?_
  obtain ⟨w₁, e₁⟩ := hsquare
  obtain ⟨w₂, e₂⟩ := hfourth
  obtain ⟨w₃, e₃⟩ := hunit
  obtain ⟨w₄, e₄⟩ := hleft
  obtain ⟨w₅, e₅⟩ := hright
  rw [rowSum_unit, valueOf_top h0] at e₃
  rw [rowSum_other, valueOf_top h1] at e₄
  rw [rowSum_other, valueOf_top h2] at e₅
  exact ⟨w₁, w₂, w₃, w₄, w₅, e₁, e₂, e₃, e₄, e₅⟩

/-! ## From residues to values -/

/-- A row's congruence on residues is the same congruence on the values they are residues of. -/
theorem unit_of_residues {x f uq u v1 v2 X F UQ U V1 V2 P T c₁ c₂ M a₁ a₂ a₃ a₄ a₅ a₆ w : Int}
    (hx : x = X + M * a₁) (hf : f = F + M * a₂) (huq : uq = UQ + M * a₃) (hu : u = U + M * a₄)
    (hv1 : v1 = V1 + M * a₅) (hv2 : v2 = V2 + M * a₆)
    (h : x * f = P * uq + T + u - c₁ * v1 - c₂ * v2 + M * w) :
    ∃ w' : Int, X * F = P * UQ + T + U - c₁ * V1 - c₂ * V2 + M * w' := by
  subst hx hf huq hu hv1 hv2
  exact ⟨P * a₃ + a₄ - c₁ * a₅ - c₂ * a₆ + w - a₁ * F - a₂ * X - M * a₁ * a₂, by grind⟩

theorem other_of_residues {q r u v1 v2 Q R U V1 V2 P T c₀ c₁ c₂ M a₁ a₂ a₃ a₄ a₅ w : Int}
    (hq : q = Q + M * a₁) (hr : r = R + M * a₂) (hu : u = U + M * a₃)
    (hv1 : v1 = V1 + M * a₄) (hv2 : v2 = V2 + M * a₅)
    (h : P * q + T + r - c₀ * u - c₁ * v1 - c₂ * v2 = M * w) :
    ∃ w' : Int, P * Q + T + R - c₀ * U - c₁ * V1 - c₂ * V2 = M * w' := by
  subst hq hr hu hv1 hv2
  exact ⟨w - P * a₁ - a₂ + c₀ * a₃ + c₁ * a₄ + c₂ * a₅, by grind⟩

/-- The five congruences on residues are the five on the values. -/
theorem Congruent.of_residues {rows : Rows} {M : Int}
    {x sq sqq f fq v1 v2 uq u lq l rq r X SQ SQQ F4 FQ V1 V2 UQ U LQ L RQ R T0 T1 T2 : Nat}
    (h : Congruent rows M M x sq sqq f fq v1 v2 uq u lq l rq r T0 T1 T2)
    (hx : ∃ a : Int, (x : Int) = X + M * a) (hsq : ∃ a : Int, (sq : Int) = SQ + M * a)
    (hsqq : ∃ a : Int, (sqq : Int) = SQQ + M * a) (hf : ∃ a : Int, (f : Int) = F4 + M * a)
    (hfq : ∃ a : Int, (fq : Int) = FQ + M * a) (hv1 : ∃ a : Int, (v1 : Int) = V1 + M * a)
    (hv2 : ∃ a : Int, (v2 : Int) = V2 + M * a) (huq : ∃ a : Int, (uq : Int) = UQ + M * a)
    (hu : ∃ a : Int, (u : Int) = U + M * a) (hlq : ∃ a : Int, (lq : Int) = LQ + M * a)
    (hl : ∃ a : Int, (l : Int) = L + M * a) (hrq : ∃ a : Int, (rq : Int) = RQ + M * a)
    (hr : ∃ a : Int, (r : Int) = R + M * a) :
    Congruent rows M M X SQ SQQ F4 FQ V1 V2 UQ U LQ L RQ R T0 T1 T2 := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, e₁, e₂, e₃, e₄, e₅⟩ := h
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hsq⟩ := hsq
  obtain ⟨_, hsqq⟩ := hsqq
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hfq⟩ := hfq
  obtain ⟨_, hv1⟩ := hv1
  obtain ⟨_, hv2⟩ := hv2
  obtain ⟨_, huq⟩ := huq
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hlq⟩ := hlq
  obtain ⟨_, hl⟩ := hl
  obtain ⟨_, hrq⟩ := hrq
  obtain ⟨_, hr⟩ := hr
  have g₁ := product_of_residues hx hx hsqq hsq e₁
  have g₂ := product_of_residues hsq hsq hfq hf e₂
  obtain ⟨_, g₃⟩ := unit_of_residues hx hf huq hu hv1 hv2 e₃
  obtain ⟨_, g₄⟩ := other_of_residues hlq hl hu hv1 hv2 e₄
  obtain ⟨_, g₅⟩ := other_of_residues hrq hr hu hv1 hv2 e₅
  exact ⟨_, _, _, _, _, g₁, g₂, g₃, g₄, g₅⟩

/-- The round's values, as numbers, with the quotients' top bits. -/
def Values.Congruent (rows : Rows) (M : Int) (values : Values) (F : BuildState)
    (v : Nat → Bits) : Prop :=
  PowerRound.Congruent rows M M (values.x.value F v) (values.square.value F v)
    (values.squareQ.value F v) (values.fourth.value F v) (values.fourthQ.value F v)
    (values.v1.value F v) (values.v2.value F v) (values.unitQ.value F v)
    (values.unit.value F v) (values.leftQ.value F v) (values.left.value F v)
    (values.rightQ.value F v) (values.right.value F v) (F.val v values.tops.expr 0).toNat
    (F.val v values.tops.expr 1).toNat (F.val v values.tops.expr 2).toNat

-- Nothing below computes the prime or its digits: they stay names.
attribute [local irreducible] shortDigits prime in
/-- **One width's checks**: the five equations hold for the values modulo `2^j - 1` and modulo
`2^j + 1`. -/
theorem checkWidth_spec (rows : Rows) (values : Values) (r : RoundResidues) (hj : 0 < r.width)
    (hfuel : r.width ≤ 298) :
    ChipSpec (checkWidth rows values r) (fun _ F v =>
      values.Congruent rows (2 ^ r.width - 1) F v ∧
        values.Congruent rows (2 ^ r.width + 1) F v) := by
  unfold checkWidth
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (checkResidues_spec hj values.x r.x) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.square r.square) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.squareQ r.squareQ) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.fourth r.fourth) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.fourthQ r.fourthQ) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.v1 r.v1) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.v2 r.v2) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.unitQ r.unitQ) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.unit r.unit) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.leftQ r.leftQ) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.left r.left) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.rightQ r.rightQ) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj values.right r.right) wf fun _ st wf => ?_
  refine ChipSpec.step (congruences_spec rows r.width hj hfuel .cyclic _ _ _ _ _ _ _ _ _ _ _ _ _
    values.tops) wf fun _ st wf => ?_
  refine ChipSpec.last (congruences_spec rows r.width hj hfuel .negacyclic _ _ _ _ _ _ _ _ _ _ _
    _ _ values.tops) wf fun _ F v hx hsquare hsquareQ hfourth hfourthQ hv1 hv2 hunitQ hunit
      hleftQ hleft hrightQ hright hcyclic hnegacyclic => ?_
  obtain ⟨_, _, cx, nx⟩ := hx
  obtain ⟨_, _, csquare, nsquare⟩ := hsquare
  obtain ⟨_, _, csquareQ, nsquareQ⟩ := hsquareQ
  obtain ⟨_, _, cfourth, nfourth⟩ := hfourth
  obtain ⟨_, _, cfourthQ, nfourthQ⟩ := hfourthQ
  obtain ⟨_, _, cv1, nv1⟩ := hv1
  obtain ⟨_, _, cv2, nv2⟩ := hv2
  obtain ⟨_, _, cunitQ, nunitQ⟩ := hunitQ
  obtain ⟨_, _, cunit, nunit⟩ := hunit
  obtain ⟨_, _, cleftQ, nleftQ⟩ := hleftQ
  obtain ⟨_, _, cleft, nleft⟩ := hleft
  obtain ⟨_, _, crightQ, nrightQ⟩ := hrightQ
  obtain ⟨_, _, cright, nright⟩ := hright
  exact ⟨hcyclic.of_residues ⟨_, cx⟩ ⟨_, csquare⟩ ⟨_, csquareQ⟩ ⟨_, cfourth⟩ ⟨_, cfourthQ⟩ ⟨_,
    cv1⟩ ⟨_, cv2⟩ ⟨_, cunitQ⟩ ⟨_, cunit⟩ ⟨_, cleftQ⟩ ⟨_, cleft⟩ ⟨_, crightQ⟩ ⟨_, cright⟩,
    hnegacyclic.of_residues ⟨_, nx⟩ ⟨_, nsquare⟩ ⟨_, nsquareQ⟩ ⟨_, nfourth⟩ ⟨_, nfourthQ⟩ ⟨_,
    nv1⟩ ⟨_, nv2⟩ ⟨_, nunitQ⟩ ⟨_, nunit⟩ ⟨_, nleftQ⟩ ⟨_, nleft⟩ ⟨_, nrightQ⟩ ⟨_, nright⟩⟩

/-! ## The round's equations -/

/-- What the round's values satisfy, as numbers: the square and the fourth power of `x`; the
first row's result `x^5 + c₁ v₁ + c₂ v₂`; and the other two rows' results, each a combination of
the first row's result with `v₁` and `v₂`; all modulo `p`. -/
def RoundHolds (rows : Rows) (p X V1 V2 SQ F4 U L R : Nat) : Prop :=
  SQ = X * X % p ∧ F4 = SQ * SQ % p ∧
    U = (X * F4 + rows.unit.1 * V1 + rows.unit.2 * V2) % p ∧
    L = (rows.left.1 * U + rows.left.2.1 * V1 + rows.left.2.2 * V2) % p ∧
    R = (rows.right.1 * U + rows.right.2.1 * V1 + rows.right.2.2 * V2) % p

/-- The matrix's numbers are below the prime. -/
def Rows.Below (rows : Rows) (p : Nat) : Prop :=
  rows.unit.1 < p ∧ rows.unit.2 < p ∧ rows.left.1 < p ∧ rows.left.2.1 < p ∧
    rows.left.2.2 < p ∧ rows.right.1 < p ∧ rows.right.2.1 < p ∧ rows.right.2.2 < p

/-- A remainder below the modulus is the remainder. -/
theorem eq_mod_of_eq {n p q r : Nat} (h : n = p * q + r) (hr : r < p) : r = n % p := by
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- **The round's equations, from their congruences** modulo every modulus, for values below
their bounds. -/
theorem roundHolds_of_congruent {rows : Rows}
    {X SQ SQQ F4 FQ V1 V2 UQ U LQ L RQ R T0 T1 T2 : Nat} (hrows : rows.Below prime)
    (hX : X < prime) (hV1 : V1 < prime) (hV2 : V2 < prime) (hSQ : SQ < prime)
    (hF4 : F4 < prime) (hU : U < prime) (hL : L < prime) (hR : R < prime)
    (hSQQ : SQQ < 2 ^ 255) (hFQ : FQ < 2 ^ 255) (hUQ : UQ < 2 ^ 255) (hLQ : LQ < 2 ^ 255)
    (hRQ : RQ < 2 ^ 255) (hT0 : T0 ≤ 1) (hT1 : T1 ≤ 1) (hT2 : T2 ≤ 1)
    (h : ∀ m ∈ moduli, Congruent rows (m : Nat) (m : Nat) X SQ SQQ F4 FQ V1 V2 UQ U LQ L RQ R
      T0 T1 T2) :
    RoundHolds rows prime X V1 V2 SQ F4 U L R := by
  obtain ⟨c₁, c₂, a₀, a₁, a₂, b₀, b₁, b₂⟩ := hrows
  have hP : prime < 2 ^ 255 := Modulus.below prime
  have e₁ := product_of_congruences (Nat.lt_trans hX hP) (Nat.lt_trans hX hP) hSQQ
    (Nat.lt_trans hSQ hP) fun m hm => by
      obtain ⟨w, _, _, _, _, e, _⟩ := h m hm
      exact ⟨w, e⟩
  have e₂ := product_of_congruences (Nat.lt_trans hSQ hP) (Nat.lt_trans hSQ hP) hFQ
    (Nat.lt_trans hF4 hP) fun m hm => by
      obtain ⟨_, w, _, _, _, _, e, _⟩ := h m hm
      exact ⟨w, e⟩
  have e₃ := unit_of_congruences hX hF4 c₁ hV1 c₂ hV2 hUQ hT0 (Nat.lt_trans hU hP)
    fun m hm => by
      obtain ⟨_, _, w, _, _, _, _, e, _⟩ := h m hm
      exact ⟨w, e⟩
  have e₄ := other_of_congruences a₀ hU a₁ hV1 a₂ hV2 hLQ hT1 (Nat.lt_trans hL hP)
    fun m hm => by
      obtain ⟨_, _, _, w, _, _, _, _, e, _⟩ := h m hm
      exact ⟨w, e⟩
  have e₅ := other_of_congruences b₀ hU b₁ hV1 b₂ hV2 hRQ hT2 (Nat.lt_trans hR hP)
    fun m hm => by
      obtain ⟨_, _, _, _, w, _, _, _, _, e⟩ := h m hm
      exact ⟨w, e⟩
  exact ⟨eq_mod_of_eq e₁ hSQ, eq_mod_of_eq e₂ hF4, eq_mod_of_eq e₃ hU, eq_mod_of_eq e₄ hL,
    eq_mod_of_eq e₅ hR⟩

/-! ## The round's checks -/

theorem pairWidths_bounds : ∀ j ∈ pairWidths, 0 < j ∧ j ≤ 298 := by decide

-- Nothing below computes the prime or its digits: they stay names.
attribute [local irreducible] shortDigits prime in
/-- **The round's checks**: the squares and the rows' results are below the prime, and the five
equations hold for the values modulo every modulus. -/
theorem checkRound_spec (rows : Rows) (values : Values) (residues : List RoundResidues)
    (hwidths : residues.map (·.width) = pairWidths) :
    ChipSpec (checkRound rows values residues) (fun _ F v =>
      values.square.value F v < prime ∧ values.fourth.value F v < prime ∧
        values.unit.value F v < prime ∧ values.left.value F v < prime ∧
        values.right.value F v < prime ∧
        ∀ m ∈ moduli, values.Congruent rows ((m : Nat) : Int) F v) := by
  unfold checkRound low
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (canonical_spec values.square) wf fun _ st wf => ?_
  refine ChipSpec.step (canonical_spec values.fourth) wf fun _ st wf => ?_
  refine ChipSpec.step (canonical_spec values.unit) wf fun _ st wf => ?_
  refine ChipSpec.step (canonical_spec values.left) wf fun _ st wf => ?_
  refine ChipSpec.step (canonical_spec values.right) wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec values.tops 0 1) wf fun top0 st wf => ?_
  refine ChipSpec.step (slice_spec values.tops 1 1) wf fun top1 st wf => ?_
  refine ChipSpec.step (slice_spec values.tops 2 1) wf fun top2 st wf => ?_
  refine ChipSpec.step (slice_spec values.x.limb0 0 59) wf fun x₁ st wf => ?_
  refine ChipSpec.step (slice_spec values.squareQ.limb0 0 59) wf fun sqq₁ st wf => ?_
  refine ChipSpec.step (slice_spec values.square.limb0 0 59) wf fun sq₁ st wf => ?_
  refine ChipSpec.step (squareCongruence_spec 59 (by decide) (by decide) .dropped x₁ sqq₁ sq₁)
    wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec values.square.limb0 0 59) wf fun sq₂ st wf => ?_
  refine ChipSpec.step (slice_spec values.fourthQ.limb0 0 59) wf fun fq₂ st wf => ?_
  refine ChipSpec.step (slice_spec values.fourth.limb0 0 59) wf fun f₂ st wf => ?_
  refine ChipSpec.step (squareCongruence_spec 59 (by decide) (by decide) .dropped sq₂ fq₂ f₂)
    wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec values.x.limb0 0 60) wf fun x₃ st wf => ?_
  refine ChipSpec.step (slice_spec values.fourth.limb0 0 60) wf fun f₃ st wf => ?_
  refine ChipSpec.step (slice_spec values.unitQ.limb0 0 60) wf fun uq₃ st wf => ?_
  refine ChipSpec.step (slice_spec values.unit.limb0 0 60) wf fun u₃ st wf => ?_
  refine ChipSpec.step (slice_spec values.v1.limb0 0 60) wf fun v1₃ st wf => ?_
  refine ChipSpec.step (slice_spec values.v2.limb0 0 60) wf fun v2₃ st wf => ?_
  refine ChipSpec.step (rowCongruence_spec 60 (by decide) (by decide) .dropped x₃ f₃ _) wf
    fun _ st wf => ?_
  refine ChipSpec.step (slice_spec values.leftQ.limb0 0 59) wf fun lq₄ st wf => ?_
  refine ChipSpec.step (slice_spec values.left.limb0 0 59) wf fun l₄ st wf => ?_
  refine ChipSpec.step (slice_spec values.unit.limb0 0 59) wf fun u₄ st wf => ?_
  refine ChipSpec.step (slice_spec values.v1.limb0 0 59) wf fun v1₄ st wf => ?_
  refine ChipSpec.step (slice_spec values.v2.limb0 0 59) wf fun v2₄ st wf => ?_
  refine ChipSpec.step (linearCongruence_spec 59 (by decide) (by decide) .dropped _) wf
    fun _ st wf => ?_
  refine ChipSpec.step (slice_spec values.rightQ.limb0 0 59) wf fun rq₅ st wf => ?_
  refine ChipSpec.step (slice_spec values.right.limb0 0 59) wf fun r₅ st wf => ?_
  refine ChipSpec.step (slice_spec values.unit.limb0 0 59) wf fun u₅ st wf => ?_
  refine ChipSpec.step (slice_spec values.v1.limb0 0 59) wf fun v1₅ st wf => ?_
  refine ChipSpec.step (slice_spec values.v2.limb0 0 59) wf fun v2₅ st wf => ?_
  refine ChipSpec.step (linearCongruence_spec 59 (by decide) (by decide) .dropped _) wf
    fun _ st wf => ?_
  refine ChipSpec.last (forEach_spec residues fun r hr =>
    checkWidth_spec rows values r
      (pairWidths_bounds _ (by rw [← hwidths]; exact List.mem_map_of_mem hr)).1
      (pairWidths_bounds _ (by rw [← hwidths]; exact List.mem_map_of_mem hr)).2) wf
    fun _ F v hsq hf hu hl hr h0 h1 h2 hx₁ hsqq₁ hsq₁ e₁ hsq₂ hfq₂ hf₂ e₂ hx₃ hf₃ huq₃ hu₃ hv1₃
      hv2₃ e₃ hlq₄ hl₄ hu₄ hv1₄ hv2₄ e₄ hrq₅ hr₅ hu₅ hv1₅ hv2₅ e₅ hwidthsHold => ?_
  refine ⟨hsq, hf, hu, hl, hr, fun m hm => ?_⟩
  simp only [moduli, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | ⟨j, hj, rfl | rfl⟩
  · -- Modulo `2^59`, from the low bits.
    obtain ⟨w₁, e₁⟩ := e₁
    obtain ⟨w₂, e₂⟩ := e₂
    obtain ⟨w₃, e₃⟩ := e₃
    obtain ⟨w₄, e₄⟩ := e₄
    obtain ⟨w₅, e₅⟩ := e₅
    rw [rowSum_unit, valueOf_top h0] at e₃
    rw [rowSum_other, valueOf_top h1] at e₄
    rw [rowSum_other, valueOf_top h2] at e₅
    have hM : ({ wrap := .dropped } : Summands 59).modulus = 2 ^ 59 := rfl
    have hM' : rowModulus .dropped 60 = 2 ^ 59 := rfl
    rw [hM] at e₁ e₂ e₄ e₅
    rw [hM'] at e₃
    obtain ⟨_, ax₁⟩ := values.x.value_low59 F v x₁ hx₁
    obtain ⟨_, asqq₁⟩ := values.squareQ.value_low59 F v sqq₁ hsqq₁
    obtain ⟨_, asq₁⟩ := values.square.value_low59 F v sq₁ hsq₁
    obtain ⟨_, asq₂⟩ := values.square.value_low59 F v sq₂ hsq₂
    obtain ⟨_, afq₂⟩ := values.fourthQ.value_low59 F v fq₂ hfq₂
    obtain ⟨_, af₂⟩ := values.fourth.value_low59 F v f₂ hf₂
    obtain ⟨_, ax₃⟩ := values.x.value_low F v x₃ hx₃
    obtain ⟨_, af₃⟩ := values.fourth.value_low F v f₃ hf₃
    obtain ⟨_, auq₃⟩ := values.unitQ.value_low F v uq₃ huq₃
    obtain ⟨_, au₃⟩ := values.unit.value_low F v u₃ hu₃
    obtain ⟨_, av1₃⟩ := values.v1.value_low F v v1₃ hv1₃
    obtain ⟨_, av2₃⟩ := values.v2.value_low F v v2₃ hv2₃
    obtain ⟨_, alq₄⟩ := values.leftQ.value_low59 F v lq₄ hlq₄
    obtain ⟨_, al₄⟩ := values.left.value_low59 F v l₄ hl₄
    obtain ⟨_, au₄⟩ := values.unit.value_low59 F v u₄ hu₄
    obtain ⟨_, av1₄⟩ := values.v1.value_low59 F v v1₄ hv1₄
    obtain ⟨_, av2₄⟩ := values.v2.value_low59 F v v2₄ hv2₄
    obtain ⟨_, arq₅⟩ := values.rightQ.value_low59 F v rq₅ hrq₅
    obtain ⟨_, ar₅⟩ := values.right.value_low59 F v r₅ hr₅
    obtain ⟨_, au₅⟩ := values.unit.value_low59 F v u₅ hu₅
    obtain ⟨_, av1₅⟩ := values.v1.value_low59 F v v1₅ hv1₅
    obtain ⟨_, av2₅⟩ := values.v2.value_low59 F v v2₅ hv2₅
    have g₁ := product_of_residues ax₁ ax₁ asqq₁ asq₁ e₁
    have g₂ := product_of_residues asq₂ asq₂ afq₂ af₂ e₂
    obtain ⟨_, g₃⟩ := unit_of_residues ax₃ af₃ auq₃ au₃ av1₃ av2₃ e₃
    obtain ⟨_, g₄⟩ := other_of_residues alq₄ al₄ au₄ av1₄ av2₄ e₄
    obtain ⟨_, g₅⟩ := other_of_residues arq₅ ar₅ au₅ av1₅ av2₅ e₅
    have key : values.Congruent rows (2 ^ 59) F v := ⟨_, _, _, _, _, g₁, g₂, g₃, g₄, g₅⟩
    rw [show ((2 ^ 59 : Nat) : Int) = 2 ^ 59 from by simp]
    exact key
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    have key := (hwidthsHold r hr).1
    rw [show ((2 ^ r.width - 1 : Nat) : Int) = 2 ^ r.width - 1 from by
      rw [Int.natCast_sub Nat.one_le_two_pow]; simp]
    exact key
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    have key := (hwidthsHold r hr).2
    rw [show ((2 ^ r.width + 1 : Nat) : Int) = 2 ^ r.width + 1 from by simp]
    exact key

/-! ## The chip -/

theorem roundResidueHints_spec (values : Values) (j : Nat) :
    chipLogic.Spec (fun _ => True) (roundResidueHints values j) (fun _ r _ => r.width = j)
      (fun _ _ _ => True) := by
  unfold roundResidueHints
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun x s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun square s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun squareQ s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun fourth s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun fourthQ s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun v1 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun v2 s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun unitQ s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun unit s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun leftQ s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun left s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun rightQ s wf => ?_
  refine ChipSpec.step (residueHints_spec _ j) wf fun right s wf => ?_
  exact Logic.done wf rfl fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- The hinted residues of a list of widths are of those widths, in order. -/
theorem residuesHints_spec (values : Values) : ∀ widths : List Nat,
    chipLogic.Spec (fun _ => True) (widths.mapM (roundResidueHints values))
      (fun _ rs _ => rs.map (·.width) = widths) (fun _ _ _ => True)
  | [] => by
    rw [List.mapM_nil]
    exact Logic.Spec.intro fun s wf _ => Logic.done wf rfl fun _ _ _ _ => trivial
  | j :: widths => by
    rw [List.mapM_cons]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine Logic.step (roundResidueHints_spec values j) wf trivial fun r s wf _ hr => ?_
    refine Logic.step (residuesHints_spec values widths) wf trivial fun rs s wf _ hrs => ?_
    exact Logic.done wf (by rw [List.map_cons, hr, hrs]) fun _ _ _ _ _ _ => trivial

/-- A constant in limbs as a hint's argument: nothing is asked of it. -/
theorem constantLimbs_free (n : Nat) : ChipSpec (constantLimbs n) (fun _ _ _ => True) := by
  unfold constantLimbs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constant_spec 64 _) wf fun limb0 s wf => ?_
  refine ChipSpec.step (constant_spec 64 _) wf fun limb1 s wf => ?_
  refine ChipSpec.step (constant_spec 64 _) wf fun limb2 s wf => ?_
  refine ChipSpec.step (constant_spec 63 _) wf fun limb3 s wf => ?_
  exact ChipSpec.done wf fun _ _ _ _ _ _ => trivial

theorem otherQuotientHint_spec (c : Nat × Nat × Nat) (u v1 v2 : Limbs) :
    ChipSpec (otherQuotientHint c u v1 v2) (fun _ _ _ => True) := by
  unfold otherQuotientHint
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (constantLimbs_free _) wf fun c0 s wf => ?_
  refine ChipSpec.step (constantLimbs_free _) wf fun c1 s wf => ?_
  refine ChipSpec.step (constantLimbs_free _) wf fun c2 s wf => ?_
  exact ChipSpec.last (hintLimbs_spec _ _) wf fun _ _ _ _ _ _ _ => trivial

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **The power round chip's program.** For a state and constants below the prime, the squares
and the rows' results satisfy `RoundHolds`, for `x`, `v₁` and `v₂` the state plus the
constants. -/
theorem program_spec (rows : Rows) (hrows : rows.Below prime) :
    ChipSpec (program rows) (fun _ F v => ∃ w0 w1 w2 k0 k1 k2 square fourth unit left right :
        Limbs,
      w0.Named "w0" F v ∧ w1.Named "w1" F v ∧ w2.Named "w2" F v ∧ k0.Named "k0" F v ∧
        k1.Named "k1" F v ∧ k2.Named "k2" F v ∧ square.Named "square" F v ∧
        fourth.Named "fourth" F v ∧ unit.Named "unit" F v ∧ left.Named "left" F v ∧
        right.Named "right" F v ∧
        (w0.value F v < prime → w1.value F v < prime → w2.value F v < prime →
          k0.value F v < prime → k1.value F v < prime → k2.value F v < prime →
          RoundHolds rows prime ((w0.value F v + k0.value F v) % prime)
            ((w1.value F v + k1.value F v) % prime) ((w2.value F v + k2.value F v) % prime)
            (square.value F v) (fourth.value F v) (unit.value F v) (left.value F v)
            (right.value F v))) := by
  unfold program inputs checks productQuotientHint
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "w0") wf fun w0 s wf => ?_
  refine ChipSpec.step (limbs_spec "w1") wf fun w1 s wf => ?_
  refine ChipSpec.step (limbs_spec "w2") wf fun w2 s wf => ?_
  refine ChipSpec.step (limbs_spec "k0") wf fun k0 s wf => ?_
  refine ChipSpec.step (limbs_spec "k1") wf fun k1 s wf => ?_
  refine ChipSpec.step (limbs_spec "k2") wf fun k2 s wf => ?_
  refine ChipSpec.step (limbs_spec "square") wf fun square s wf => ?_
  refine ChipSpec.step (limbs_spec "fourth") wf fun fourth s wf => ?_
  refine ChipSpec.step (limbs_spec "fourth_quotient") wf fun fourthQ s wf => ?_
  refine ChipSpec.step (limbs_spec "unit") wf fun unit s wf => ?_
  refine ChipSpec.step (limbs_spec "left") wf fun left s wf => ?_
  refine ChipSpec.step (limbs_spec "right") wf fun right s wf => ?_
  refine ChipSpec.step (addField_spec w0 k0) wf fun x s wf => ?_
  refine ChipSpec.step (addField_spec w1 k1) wf fun v1 s wf => ?_
  refine ChipSpec.step (addField_spec w2 k2) wf fun v2 s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun squareQ s wf => ?_
  refine ChipSpec.step (constantLimbs_free _) wf fun c1 s wf => ?_
  refine ChipSpec.step (constantLimbs_free _) wf fun c2 s wf => ?_
  refine ChipSpec.step (hintLimbs_spec _ _) wf fun unitQ s wf => ?_
  refine ChipSpec.step (otherQuotientHint_spec _ _ _ _) wf fun leftQ s wf => ?_
  refine ChipSpec.step (otherQuotientHint_spec _ _ _ _) wf fun rightQ s wf => ?_
  refine ChipSpec.step (topsHint_spec _) wf fun tops s wf => ?_
  refine Logic.step (residuesHints_spec _ pairWidths) wf trivial fun residues s wf _ hwidths => ?_
  refine ChipSpec.last (checkRound_spec rows ⟨x, square, squareQ, fourth, fourthQ, v1, v2, unitQ,
    unit, leftQ, left, rightQ, right, tops⟩ residues hwidths) wf
    fun _ F v hw0 hw1 hw2 hk0 hk1 hk2 hsquare hfourth _ hunit hleft hright hx hv1 hv2 _ _ _ _ _
      _ _ _ hround => ?_
  refine ⟨w0, w1, w2, k0, k1, k2, square, fourth, unit, left, right, hw0, hw1, hw2, hk0, hk1,
    hk2, hsquare, hfourth, hunit, hleft, hright, fun hW0 hW1 hW2 hK0 hK1 hK2 => ?_⟩
  obtain ⟨hSQ, hF4, hU, hL, hR, hcongruent⟩ := hround
  dsimp only at hx hv1 hv2 hSQ hF4 hU hL hR
  have hpos : 0 < prime := Nat.lt_of_le_of_lt (Nat.zero_le _) hW0
  have hX := hx hW0 hK0
  have hV1 := hv1 hW1 hK1
  have hV2 := hv2 hW2 hK2
  rw [← hX, ← hV1, ← hV2]
  exact roundHolds_of_congruent hrows (hX ▸ Nat.mod_lt _ hpos) (hV1 ▸ Nat.mod_lt _ hpos)
    (hV2 ▸ Nat.mod_lt _ hpos) hSQ hF4 hU hL hR (number_lt _ 255) (number_lt _ 255)
    (number_lt _ 255) (number_lt _ 255) (number_lt _ 255) (toNat_bit_le _) (toNat_bit_le _)
    (toNat_bit_le _) hcongruent

theorem roundChip_sound (rows : Rows) : (roundChip rows).Sound = true := (soundChecks rows).2.1

/-- **Soundness of the power round chip.** If its constraints hold on committed vectors `v`,
then for a state and constants below the prime, the squares and the rows' results in its inputs
satisfy `RoundHolds`. -/
theorem round_sound (rows : Rows) (hrows : rows.Below prime) (v : Nat → Bits)
    (h : (roundChip rows).Holds v) :
    chipValue v (roundChip rows).input "w0" < prime →
    chipValue v (roundChip rows).input "w1" < prime →
    chipValue v (roundChip rows).input "w2" < prime →
    chipValue v (roundChip rows).input "k0" < prime →
    chipValue v (roundChip rows).input "k1" < prime →
    chipValue v (roundChip rows).input "k2" < prime →
      RoundHolds rows prime
        ((chipValue v (roundChip rows).input "w0" + chipValue v (roundChip rows).input "k0") %
          prime)
        ((chipValue v (roundChip rows).input "w1" + chipValue v (roundChip rows).input "k1") %
          prime)
        ((chipValue v (roundChip rows).input "w2" + chipValue v (roundChip rows).input "k2") %
          prime)
        (chipValue v (roundChip rows).input "square")
        (chipValue v (roundChip rows).input "fourth")
        (chipValue v (roundChip rows).input "unit") (chipValue v (roundChip rows).input "left")
        (chipValue v (roundChip rows).input "right") := by
  obtain ⟨-, F, hF, w0, w1, w2, k0, k1, k2, square, fourth, unit, left, right, hw0, hw1, hw2, hk0,
    hk1, hk2, hsquare, hfourth, hunit, hleft, hright, hrelation⟩ :=
    (program_spec rows hrows).holds_declared (roundChip_eq rows).symm (roundChip_sound rows) v h
  have hsound := roundChip_sound rows
  rw [hw0.value hF hsound, hw1.value hF hsound, hw2.value hF hsound, hk0.value hF hsound,
    hk1.value hF hsound, hk2.value hF hsound, hsquare.value hF hsound, hfourth.value hF hsound,
    hunit.value hF hsound, hleft.value hF hsound, hright.value hF hsound] at hrelation
  exact hrelation

end Gadgets.PowerRound
