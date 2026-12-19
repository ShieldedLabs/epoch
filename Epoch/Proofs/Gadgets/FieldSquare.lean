import Epoch.Gadgets.FieldSquare
import Epoch.Proofs.Gadgets.FieldProduct

/-!
# The Pallas field square, proved

Where `checkSquare a q r` holds, `a * a = p * q + r` and `r < p` (`checkSquare_spec`). The
summands' steps are the field product's (`add_spec`, `check_spec`); what is new is a constant
times a word, as signed digits that come to the constant for any constant (`scaled_spec`), and
the square's own summands (`subtractSquare_spec`).
-/

namespace Gadgets.FieldProduct

open Arithmetization Arithmetization.Builder

variable {k : Nat}

/-! ## Signed digits of any number -/

theorem digitsValue_cons (digit : Nat × Bool) (rest : List (Nat × Bool)) :
    digitsValue (digit :: rest) =
      (if digit.2 then -1 else 1) * (2 : Int) ^ digit.1 + digitsValue rest := by
  simp [digitsValue]

/-- The signed digits of `n` from `shift` come to `n * 2 ^ shift`, given fuel for its bits. -/
theorem signedDigits_value : ∀ (fuel n shift : Nat) (out : List (Nat × Bool)),
    2 * n ≤ 2 ^ fuel →
      digitsValue (signedDigits fuel n shift out) = digitsValue out + (n : Int) * 2 ^ shift
  | 0, n, shift, out, h => by
    have : n = 0 := by simp at h; omega
    simp [signedDigits, this]
  | fuel + 1, n, shift, out, h => by
    have hfuel : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := Nat.pow_succ'
    have hpos : 0 < 2 ^ fuel := Nat.two_pow_pos fuel
    have hshift : (2 : Int) ^ (shift + 1) = 2 * 2 ^ shift := Int.pow_succ' 2 shift
    unfold signedDigits
    by_cases h0 : n = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      by_cases h1 : n % 2 = 1
      · rw [ite_eq_left h1]
        by_cases h3 : n % 4 = 3
        · rw [ite_eq_left h3]
          have heven : 2 ^ fuel % 2 = 0 ∨ fuel = 0 := by
            rcases Nat.eq_zero_or_pos fuel with rfl | hf
            · exact Or.inr rfl
            · exact Or.inl (by rw [show fuel = (fuel - 1) + 1 from by omega, Nat.pow_succ]; omega)
          have hsmall : 2 * ((n + 1) / 2) ≤ 2 ^ fuel := by
            rcases heven with he | rfl
            · omega
            · simp at h hfuel; omega
          rw [signedDigits_value fuel _ (shift + 1) _ hsmall, digitsValue_cons, hshift]
          have hn : (((n + 1) / 2 : Nat) : Int) * 2 = n + 1 := by omega
          simp only [↓reduceIte]
          grind
        · rw [ite_eq_right h3]
          rw [signedDigits_value fuel _ (shift + 1) _ (by omega), digitsValue_cons, hshift]
          have hn : (((n - 1) / 2 : Nat) : Int) * 2 = n - 1 := by omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          grind
      · rw [ite_eq_right h1]
        rw [signedDigits_value fuel _ (shift + 1) _ (by omega), hshift]
        have hn : ((n / 2 : Nat) : Int) * 2 = n := by omega
        grind

theorem digitsValue_flipped : ∀ digits : List (Nat × Bool),
    digitsValue (digits.map fun (s, d) => (s, !d)) = -digitsValue digits
  | [] => by simp [digitsValue]
  | (s, d) :: rest => by
    rw [List.map_cons, digitsValue_cons, digitsValue_cons, digitsValue_flipped rest]
    cases d <;> simp <;> omega

/-- The shorter signed digits of `c` modulo `m` come to `c`, modulo `m`. -/
theorem shortDigits_value (c m : Nat) (hm : 0 < m) (hfuel : 2 * m ≤ 2 ^ 300) :
    ∃ q : Int, digitsValue (shortDigits c m) = c + m * q := by
  have hmod : c % m < m := Nat.mod_lt c hm
  have hdiv : (c : Int) = m * (c / m : Nat) + (c % m : Nat) := by
    have := Nat.div_add_mod c m
    rw [← Int.natCast_mul, ← Int.natCast_add]; omega
  unfold shortDigits
  dsimp only
  by_cases h0 : c % m = 0
  · rw [ite_eq_left h0]
    rw [h0] at hdiv
    exact ⟨-(c / m : Nat), by
      simp only [digitsValue, List.map_nil, List.sum_nil]; grind⟩
  · rw [ite_eq_right h0]
    by_cases hshort : ((signedDigits 300 (m - c % m) 0 []).map fun (s, d) => (s, !d)).length <
        (signedDigits 300 (c % m) 0 []).length
    · rw [ite_eq_left hshort, digitsValue_flipped,
        signedDigits_value 300 _ 0 [] (by omega)]
      refine ⟨-(c / m : Nat) - 1, ?_⟩
      simp only [digitsValue, List.map_nil, List.sum_nil, Int.pow_zero, Int.mul_one, Int.zero_add]
      rw [Int.natCast_sub (Nat.le_of_lt hmod)]
      grind
    · rw [ite_eq_right hshort, signedDigits_value 300 _ 0 [] (by omega)]
      refine ⟨-(c / m : Nat), ?_⟩
      simp only [digitsValue, List.map_nil, List.sum_nil, Int.pow_zero, Int.mul_one, Int.zero_add]
      grind

/-! ## Steps of summands, joined -/

/-- A step that adds `added` adds anything equal to it modulo the modulus. -/
theorem AddsSpec.congr {s : Summands k} {prog : BuilderM (Summands k)}
    {added added' : BuildState → (Nat → Bits) → Int} (h : AddsSpec s prog added)
    (hadd : ∀ F v, ∃ q : Int, added F v = added' F v + s.modulus * q) :
    AddsSpec s prog added' :=
  Logic.mono h (fun _ h => h) (fun _ _ _ h => h) fun _ F v ⟨w, hw⟩ => by
    obtain ⟨q, hq⟩ := hadd F v
    exact ⟨w + q, by rw [hw, hq]; grind⟩

/-- The modulus is at most `2 ^ k + 1`. -/
theorem modulus_le (s : Summands k) : s.modulus ≤ 2 ^ k + 1 := by
  obtain ⟨wrap, pieces, fresh, const⟩ := s
  cases wrap <;> simp [Summands.modulus] <;> omega

set_option exponentiation.threshold 512 in
/-- **A constant times a word**: `scaled x c` adds `c * x`. -/
theorem scaled_spec (s : Summands k) (hk : 0 < k) (hfuel : k ≤ 298) {w : Nat} (x : Vec w)
    (c : Int) : AddsSpec s (s.scaled x c) (fun F v => c * valueOf F v x) := by
  unfold Summands.scaled
  have hpos := modulus_pos s hk
  have hle := modulus_le s
  have hm : 0 < s.modulus.toNat := by omega
  have hbound : 2 * s.modulus.toNat ≤ 2 ^ 300 := by
    have h₁ : 2 ^ k ≤ 2 ^ 298 := Nat.pow_le_pow_right (by decide) hfuel
    have h₂ : 2 ^ 300 = 2 ^ 298 * 2 ^ 2 := Nat.pow_add 2 298 2
    have h₃ : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
    omega
  obtain ⟨q, hq⟩ := shortDigits_value (c % s.modulus).toNat s.modulus.toNat hm hbound
  refine AddsSpec.congr (foldlM_adds (f := fun s (shift, negative) => s.add x shift negative)
    (added := fun (shift, negative) F v =>
      (if negative then -1 else 1) * (2 ^ shift * (valueOf F v x : Int)))
    (fun s (shift, negative) => add_spec s hk x shift negative) _ s) fun F v => ?_
  have hsum : ((shortDigits (c % s.modulus).toNat s.modulus.toNat).map
      fun (digit : Nat × Bool) =>
        (match digit with
          | (shift, negative) => fun F v =>
            (if negative then -1 else 1) * (2 ^ shift * (valueOf F v x : Int))) F v).sum =
      digitsValue (shortDigits (c % s.modulus).toNat s.modulus.toNat) * valueOf F v x :=
    digits_sum (valueOf F v x : Int) _
  have hnonneg : 0 ≤ c % s.modulus := Int.emod_nonneg c (by omega)
  have hdef := Int.emod_def c s.modulus
  rw [hsum, hq, Int.toNat_of_nonneg hnonneg, Int.toNat_of_nonneg (by omega)]
  exact ⟨(q - c / s.modulus) * valueOf F v x, by grind⟩

/-! ## Twice a product -/

/-- A weight no bit of which the sum keeps is a multiple of the modulus. -/
theorem weight_of_kept_zero (s : Summands k) (position : Nat) (h : s.kept position 1 = 0) :
    ∃ q : Int, (2 : Int) ^ position = s.modulus * q := by
  obtain ⟨q, hq⟩ := kept_spec s (fun _ => true) position 1
  rw [h] at hq
  exact ⟨q, by simpa [number] using hq⟩

/-- Copies of `a` at shifts `c + i`, negated where bit `i` of `b` is set, total
`2 ^ c * a * (2 ^ n - 1 - 2 b)`. -/
theorem signedCopies_sum (a : Int) (b : Bits) (c : Nat) : ∀ n : Nat,
    ((List.range n).map fun i => (2 : Int) ^ (c + i) * (if b i then -a else a)).sum =
      2 ^ c * (a * (2 ^ n - 1 - 2 * (number b n : Int)))
  | 0 => by simp [number]
  | n + 1 => by
    have ih := signedCopies_sum a b c n
    rw [List.range_succ, List.map_append, List.sum_append, ih, number]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.pow_add,
      Int.pow_succ]
    cases b n <;> simp <;> grind

/-- One digit of twice a product: `x` at the digit's shift, negated where the digit is set. -/
theorem twiceProductDigit_spec (s : Summands k) (hk : 0 < k) (hfuel : k ≤ 298) {wx wy : Nat}
    (x : Vec wx) (y : Vec wy) (shift j : Nat) :
    AddsSpec s (do
        if s.kept (shift + j) 1 = 0 then return s
        let digit ← slice y j 1
        let s ← s.add (← xor x (← broadcast digit wx)) (shift + j)
        s.scaled digit (-((2 ^ wx - 1) * 2 ^ (shift + j))))
      (fun F v => (2 : Int) ^ (shift + j) *
        (if F.val v y.expr j then -(valueOf F v x : Int) else valueOf F v x)) := by
  by_cases hkept : s.kept (shift + j) 1 = 0
  · simp only [hkept, ↓reduceIte]
    obtain ⟨q, hq⟩ := weight_of_kept_zero s _ hkept
    exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ =>
      ⟨-(q * (if F.val v y.expr j then -(valueOf F v x : Int) else valueOf F v x)), by
        rw [hq]; grind⟩
  · simp only [hkept, ↓reduceIte]
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (slice_spec y j 1) wf fun digit st wf => ?_
    refine ChipSpec.step (broadcast_spec digit wx) wf fun spread st wf => ?_
    refine ChipSpec.step (xor_spec x spread) wf fun word st wf => ?_
    refine Logic.step (add_spec s hk word (shift + j) false) wf trivial
      fun s₁ st wf _ hwrap₁ => ?_
    refine Logic.last (scaled_spec s₁ hk hfuel digit _) wf trivial
      fun r t _ _ hwrap => ⟨hwrap.trans hwrap₁, fun F v _ _ hdigit hspread hword hadd hscaled => ?_⟩
    obtain ⟨w₁, e₁⟩ := hadd
    obtain ⟨w₂, e₂⟩ := hscaled
    have hbits : F.val v word.expr = fun i => F.val v x.expr i ^^ F.val v y.expr j := by
      rw [hword, hspread, hdigit]; simp
    have hvalue : (valueOf F v word : Int) =
        if F.val v y.expr j then 2 ^ wx - 1 - (valueOf F v x : Int) else valueOf F v x := by
      rw [valueOf, hbits]; exact number_flipped _ _ _
    have hone : (valueOf F v digit : Int) = (F.val v y.expr j).toNat := by
      rw [valueOf, number_one, hdigit]; simp
    rw [modulus_congr hwrap₁] at e₂
    dsimp only at e₁ e₂ ⊢
    rw [e₂, e₁, hvalue, hone]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    refine ⟨w₁ + w₂, ?_⟩
    cases F.val v y.expr j <;> simp <;> grind

/-- The end of `subtractTwiceProduct_spec`, as algebra. -/
theorem twiceProduct_algebra {x y S N M total₀ total₁ total₂ w₁ w₂ : Int}
    (e₁ : total₁ = total₀ + S * (x * (N - 1 - 2 * y)) + M * w₁)
    (e₂ : total₂ = total₁ + -((N - 1) * S) * x + M * w₂) :
    total₂ = total₀ + -(2 * x * y * S) + M * (w₁ + w₂) := by
  subst e₁ e₂
  grind

/-- **Twice a product**: `subtractTwiceProduct x y shift` adds `-2 * x * y * 2 ^ shift`. -/
theorem subtractTwiceProduct_spec (s : Summands k) (hk : 0 < k) (hfuel : k ≤ 298) {wx wy : Nat}
    (x : Vec wx) (y : Vec wy) (shift : Nat) :
    AddsSpec s (s.subtractTwiceProduct x y shift) (fun F v =>
      -(2 * (valueOf F v x : Int) * valueOf F v y * 2 ^ shift)) := by
  unfold Summands.subtractTwiceProduct
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (foldlM_adds (fun s j => twiceProductDigit_spec s hk hfuel x y shift j)
    (List.range wy) s) wf trivial fun s₁ st wf _ hwrap₁ => ?_
  refine Logic.last (scaled_spec s₁ hk hfuel x _) wf trivial
    fun r t _ _ hwrap => ⟨hwrap.trans hwrap₁, fun F v _ _ hdigits hscaled => ?_⟩
  obtain ⟨w₁, e₁⟩ := hdigits
  obtain ⟨w₂, e₂⟩ := hscaled
  rw [modulus_congr hwrap₁] at e₂
  dsimp only at e₁ e₂ ⊢
  rw [signedCopies_sum (valueOf F v x : Int) (F.val v y.expr) shift wy] at e₁
  exact ⟨w₁ + w₂, twiceProduct_algebra e₁ e₂⟩

/-! ## The square's summands -/

/-- A word's bits, each at twice its place, and each bit's products with the bits above it at
double weight, total the word's square. -/
theorem squareBits_sum : ∀ (n : Nat) (f : Bits) (c : Nat),
    ((List.range n).map fun i => -((2 : Int) ^ (c + 2 * i) * ((f i).toNat +
        4 * ((f i).toNat * (number (fun j => f (j + (i + 1))) (n - i - 1) : Int))))).sum =
      -((number f n : Int) ^ 2 * 2 ^ c)
  | 0, f, c => by simp [number]
  | n + 1, f, c => by
    have ih := squareBits_sum n (fun j => f (j + 1)) (c + 2)
    have hsplit := number_add f 1 n
    rw [Nat.add_comm 1 n] at hsplit
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have hrest : ((List.range n).map ((fun i => -((2 : Int) ^ (c + 2 * i) * ((f i).toNat +
          4 * ((f i).toNat * (number (fun j => f (j + (i + 1))) (n + 1 - i - 1) : Int))))) ∘
          Nat.succ)) =
        (List.range n).map fun i => -((2 : Int) ^ (c + 2 + 2 * i) * ((f (i + 1)).toNat +
          4 * ((f (i + 1)).toNat *
            (number (fun j => f (j + (i + 1) + 1)) (n - i - 1) : Int)))) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show c + 2 * (i + 1) = c + 2 + 2 * i from by omega,
        show n + 1 - (i + 1) - 1 = n - i - 1 from by omega]
      rfl
    rw [hrest, ih, hsplit, number_one]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel,
      Int.natCast_add, Int.natCast_mul, Int.pow_add]
    have hbit : ((f 0).toNat : Int) * (f 0).toNat = (f 0).toNat := by cases f 0 <;> simp
    generalize ((f 0).toNat : Int) = b at hbit ⊢
    generalize (number (fun j => f (j + 1)) n : Int) = T
    grind

/-- A word's bits, each ANDed with one bit, hold the word's number where the bit is set. -/
theorem number_and_bit (b : Bool) (f g : Bits) (n : Nat) (h : ∀ i < n, g i = (b && f i)) :
    number g n = b.toNat * number f n := by
  cases b with
  | false => rw [number_zero n fun i hi => by rw [h i hi, Bool.false_and]]; simp
  | true => rw [number_congr n fun i hi => by rw [h i hi, Bool.true_and]]; simp

/-- The end of `squareBit_spec`, as algebra. -/
theorem squareBit_algebra {b N Na P P4 M q total₀ total₁ total₂ w₁ w₂ : Int}
    (hP : P4 = P * 4) (e₁ : total₁ = total₀ + -1 * (P * b) + M * w₁)
    (e₂ : total₂ = total₁ + -1 * (P4 * (b * Na)) + M * w₂)
    (hq : P4 * N = P4 * Na + M * q) :
    total₂ = total₀ + -(P * (b + 4 * (b * N))) + M * (w₁ + w₂ + b * q) := by
  subst hP e₁ e₂
  grind

/-- One bit of a short word's square: the bit at twice its place, and its products with the bits
above it at double weight. -/
theorem squareBit_spec (s : Summands k) (hk : 0 < k) {w : Nat} (x : Vec w) (shift i : Nat) :
    AddsSpec s (do
        let bit ← slice x i 1
        let s ← s.add bit (shift + 2 * i) true
        let above := s.kept (shift + 2 * i + 2) (w - i - 1)
        if above = 0 then return s
        s.add (← and (← broadcast bit above) (← slice x (i + 1) above)) (shift + 2 * i + 2) true)
      (fun F v => -((2 : Int) ^ (shift + 2 * i) * ((F.val v x.expr i).toNat + 4 *
        ((F.val v x.expr i).toNat *
          (number (fun j => F.val v x.expr (j + (i + 1))) (w - i - 1) : Int))))) := by
  have hP : (2 : Int) ^ (shift + 2 * i + 2) = 2 ^ (shift + 2 * i) * 4 := Int.pow_add ..
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (slice_spec x i 1) wf fun bit st wf => ?_
  refine Logic.step (add_spec s hk bit (shift + 2 * i) true) wf trivial
    fun s₁ st wf _ hwrap₁ => ?_
  have hbitValue : ∀ (F : BuildState) (v : Nat → Bits),
      (F.val v bit.expr = fun j => F.val v x.expr (j + i)) →
        (valueOf F v bit : Int) = (F.val v x.expr i).toNat := fun F v hbit => by
    rw [valueOf, number_one, hbit]; simp
  dsimp only
  by_cases habove : s₁.kept (shift + 2 * i + 2) (w - i - 1) = 0
  · simp only [habove, ↓reduceIte]
    exact Logic.done wf hwrap₁ fun F v _ _ hbit hadd => by
      obtain ⟨w₁, e₁⟩ := hadd
      obtain ⟨q, hq⟩ := kept_spec s₁ (fun j => F.val v x.expr (j + (i + 1)))
        (shift + 2 * i + 2) (w - i - 1)
      rw [habove, modulus_congr hwrap₁] at hq
      rw [hbitValue F v hbit] at e₁
      exact ⟨_, squareBit_algebra (Na := 0) (w₂ := 0) hP e₁ (by simp) (by simpa [number] using hq)⟩
  · simp only [habove, ↓reduceIte]
    refine ChipSpec.step (broadcast_spec bit _) wf fun spread st wf => ?_
    refine ChipSpec.step (slice_spec x (i + 1) _) wf fun rest st wf => ?_
    refine ChipSpec.step (and_spec spread rest) wf fun product st wf => ?_
    refine Logic.last (add_spec s₁ hk product (shift + 2 * i + 2) true) wf trivial
      fun r t _ _ hwrap => ⟨hwrap.trans hwrap₁,
        fun F v _ _ hbit hadd hspread hrest hproduct hadd₂ => ?_⟩
    obtain ⟨w₁, e₁⟩ := hadd
    obtain ⟨w₂, e₂⟩ := hadd₂
    obtain ⟨q, hq⟩ := kept_spec s₁ (fun j => F.val v x.expr (j + (i + 1)))
      (shift + 2 * i + 2) (w - i - 1)
    have hvalue : valueOf F v product = (F.val v x.expr i).toNat *
        number (fun j => F.val v x.expr (j + (i + 1)))
          (s₁.kept (shift + 2 * i + 2) (w - i - 1)) :=
      number_and_bit _ _ _ _ fun j hj => by
        rw [hproduct j hj, hspread, hrest, hbit]; simp
    rw [modulus_congr hwrap₁] at hq e₂
    dsimp only at e₂ ⊢
    simp only [↓reduceIte] at e₂
    rw [hbitValue F v hbit] at e₁
    rw [hvalue, Int.natCast_mul] at e₂
    exact ⟨_, squareBit_algebra hP e₁ e₂ hq⟩

/-- The end of the long word's case of `subtractSquare_spec`, as algebra. -/
theorem squareHalves_algebra {X L H P S S₁ S₂ M total₀ total₁ total₂ total₃ w₁ w₂ w₃ : Int}
    (hX : X = L + P * H) (hS₁ : S₁ = S * P) (hS₂ : S₂ = S * P * P)
    (e₁ : total₁ = total₀ + -(L ^ 2 * S) + M * w₁)
    (e₂ : total₂ = total₁ + -(H ^ 2 * S₂) + M * w₂)
    (e₃ : total₃ = total₂ + -(2 * L * H * S₁) + M * w₃) :
    total₃ = total₀ + -(X ^ 2 * S) + M * (w₁ + w₂ + w₃) := by
  subst hX hS₁ hS₂ e₁ e₂ e₃
  grind

/-- **The square's summands**: `subtractSquare` adds `-x * x * 2 ^ shift`, given fuel for the
word's length. -/
theorem subtractSquare_spec (hk : 0 < k) (hfuel : k ≤ 298) :
    ∀ (fuel : Nat) (s : Summands k) (w : Nat) (x : Vec w) (shift : Nat), w ≤ fuel →
      AddsSpec s (Summands.subtractSquare fuel s w x shift) (fun F v =>
        -((valueOf F v x : Int) ^ 2 * 2 ^ shift))
  | 0, s, w, x, shift, h => by
    unfold Summands.subtractSquare
    obtain rfl : w = 0 := by omega
    exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ =>
      ⟨0, by simp [valueOf, number]⟩
  | fuel + 1, s, w, x, shift, h => by
    unfold Summands.subtractSquare
    by_cases hkept : s.kept shift 1 = 0
    · rw [ite_eq_left hkept]
      obtain ⟨q, hq⟩ := weight_of_kept_zero s shift hkept
      exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ =>
        ⟨q * (valueOf F v x : Int) ^ 2, by rw [hq]; grind⟩
    · rw [ite_eq_right hkept]
      by_cases hsmall : w ≤ 8
      · rw [ite_eq_left hsmall]
        refine AddsSpec.congr (foldlM_adds (fun s i => squareBit_spec s hk x shift i)
          (List.range w) s) fun F v => ⟨0, ?_⟩
        rw [squareBits_sum w (F.val v x.expr) shift]
        simp [valueOf]
      · rw [ite_eq_right hsmall]
        dsimp only
        refine Logic.Spec.intro fun st wf _ => ?_
        refine ChipSpec.step (slice_spec x 0 (w / 2)) wf fun low st wf => ?_
        refine ChipSpec.step (slice_spec x (w / 2) (w - w / 2)) wf fun high st wf => ?_
        refine Logic.step (subtractSquare_spec hk hfuel fuel s (w / 2) low shift (by omega))
          wf trivial fun s₁ st wf _ hwrap₁ => ?_
        refine Logic.step (subtractSquare_spec hk hfuel fuel s₁ (w - w / 2) high
          (shift + 2 * (w / 2)) (by omega)) wf trivial fun s₂ st wf _ hwrap₂ => ?_
        refine Logic.last (subtractTwiceProduct_spec s₂ hk hfuel low high (shift + w / 2))
          wf trivial fun r t _ _ hwrap => ⟨(hwrap.trans hwrap₂).trans hwrap₁,
            fun F v _ _ hlow hhigh h₁ h₂ h₃ => ?_⟩
        obtain ⟨w₁, e₁⟩ := h₁
        obtain ⟨w₂, e₂⟩ := h₂
        obtain ⟨w₃, e₃⟩ := h₃
        rw [modulus_congr hwrap₁] at e₂
        rw [modulus_congr (hwrap₂.trans hwrap₁)] at e₃
        have hsplit := number_add (F.val v x.expr) (w / 2) (w - w / 2)
        rw [show w / 2 + (w - w / 2) = w from by omega] at hsplit
        have hX : (valueOf F v x : Int) =
            valueOf F v low + 2 ^ (w / 2) * (valueOf F v high : Int) := by
          rw [valueOf, valueOf, valueOf, hlow, hhigh, hsplit]
          simp
        exact ⟨_, squareHalves_algebra hX (Int.pow_add ..)
          (by rw [show shift + 2 * (w / 2) = shift + w / 2 + w / 2 from by omega,
            Int.pow_add, Int.pow_add]) e₁ e₂ e₃⟩

/-! ## The congruences -/

/-- The end of `squareCongruence_spec`, as algebra. -/
theorem squareCongruence_algebra {A Q R p M total₁ total₂ total₃ w₁ w₂ w₃ w : Int}
    (e₁ : total₁ = 0 + -(A ^ 2 * 1) + M * w₁) (e₂ : total₂ = total₁ + p * Q + M * w₂)
    (e₃ : total₃ = total₂ + R + M * w₃) (e : total₃ = M * w) :
    A * A = p * Q + R + M * (w₁ + w₂ + w₃ - w) := by
  subst e₁ e₂ e₃
  grind

-- Nothing below computes the prime or its digits: they stay names.
attribute [local irreducible] shortDigits prime in
/-- **The square's congruence**: where the chip holds, `a * a = p * q + r` modulo the modulus of
`columns` columns under `wrap`. -/
theorem squareCongruence_spec (columns : Nat) (hk : 0 < columns) (hfuel : columns ≤ 298)
    (wrap : Wrap) {w : Nat} (a q r : Vec w) :
    ChipSpec (squareCongruence columns wrap a q r) (fun _ F v => ∃ wrapped : Int,
      (valueOf F v a : Int) * valueOf F v a = prime * valueOf F v q + valueOf F v r +
        ({ wrap } : Summands columns).modulus * wrapped) := by
  unfold squareCongruence
  dsimp only
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (subtractSquare_spec hk hfuel w _ w a 0 (Nat.le_refl w)) wf trivial
    fun s₁ st wf _ h₁ => ?_
  refine Logic.step (scaled_spec s₁ hk hfuel q prime) wf trivial fun s₂ st wf _ h₂ => ?_
  refine Logic.step (add_spec s₂ hk r 0 false) wf trivial fun s₃ st wf _ h₃ => ?_
  refine ChipSpec.last (check_spec s₃ hk) wf fun _ F v hsquare hquotient hremainder hcheck => ?_
  obtain ⟨w₁, e₁⟩ := hsquare
  obtain ⟨w₂, e₂⟩ := hquotient
  obtain ⟨w₃, e₃⟩ := hremainder
  obtain ⟨w, e⟩ := hcheck
  rw [modulus_congr h₁] at e₂
  rw [modulus_congr (h₂.trans h₁)] at e₃
  rw [modulus_congr ((h₃.trans h₂).trans h₁)] at e
  have hstart : ({ wrap } : Summands columns).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  rw [hstart] at e₁
  simp only [Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.one_mul] at e₁ e₂ e₃
  exact ⟨_, squareCongruence_algebra (by simpa using e₁) e₂ e₃ e⟩

/-- The low 59 bits of a value's first limb are the value modulo `2 ^ 59`. -/
theorem Limbs.value_low59 (x : Limbs) (F : BuildState) (v : Nat → Bits) (low : Vec 59)
    (h : F.val v low.expr = fun i => F.val v x.limb0.expr (i + 0)) :
    ∃ rest : Int, (valueOf F v low : Int) = x.value F v + 2 ^ 59 * rest := by
  have hlow : valueOf F v low = number (x.bits F v) 59 := by
    rw [valueOf, h]
    exact number_congr 59 fun i hi => by
      rw [x.bits_low F v (by omega)]; simp [show i < 64 from by omega]
  exact ⟨_, by rw [hlow]; exact number_low (x.bits F v) 59 196⟩

-- The prime and its digits stay names.
attribute [local irreducible] shortDigits prime in
/-- **One width's checks**: where the chip holds, `a * a = p * q + r` modulo `2 ^ j - 1` and
modulo `2 ^ j + 1`, for the values. -/
theorem checkSquarePair_spec (a q r : Limbs) (pair : SquareResidues)
    (hw : pair.width ∈ pairWidths) :
    ChipSpec (checkSquarePair a q r pair) (fun _ F v => ∃ w₁ w₂ : Int,
      (a.value F v : Int) * a.value F v =
        prime * q.value F v + r.value F v + (2 ^ pair.width - 1) * w₁ ∧
      (a.value F v : Int) * a.value F v =
        prime * q.value F v + r.value F v + (2 ^ pair.width + 1) * w₂) := by
  obtain ⟨hj, -, -⟩ := Modulus.digits (p := prime) pair.width hw
  have hfuel : pair.width ≤ 298 := by
    simp only [pairWidths, List.mem_cons, List.mem_nil_iff, or_false] at hw
    omega
  unfold checkSquarePair
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (checkResidues_spec hj a pair.a) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj q pair.q) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj r pair.r) wf fun _ st wf => ?_
  refine ChipSpec.step (squareCongruence_spec pair.width hj hfuel .cyclic pair.a.cyclic
    pair.q.cyclic pair.r.cyclic) wf fun _ st wf => ?_
  refine ChipSpec.last (squareCongruence_spec pair.width hj hfuel .negacyclic pair.a.negacyclic
    pair.q.negacyclic pair.r.negacyclic) wf fun _ F v ha hq hr hc hn => ?_
  obtain ⟨a₁, a₂, ha₁, ha₂⟩ := ha
  obtain ⟨q₁, q₂, hq₁, hq₂⟩ := hq
  obtain ⟨r₁, r₂, hr₁, hr₂⟩ := hr
  obtain ⟨wc, hc⟩ := hc
  obtain ⟨wn, hn⟩ := hn
  exact ⟨_, _, product_of_residues ha₁ ha₁ hq₁ hr₁ hc, product_of_residues ha₂ ha₂ hq₂ hr₂ hn⟩

/-- Numbers of 255 bits that satisfy the product's equation modulo every modulus satisfy it. -/
theorem product_of_congruences {A B Q R : Nat} (hA : A < 2 ^ 255) (hB : B < 2 ^ 255)
    (hQ : Q < 2 ^ 255) (hR : R < 2 ^ 255)
    (h : ∀ m ∈ moduli, ∃ w : Int, (A : Int) * B = prime * Q + R + m * w) :
    A * B = prime * Q + R := by
  have hP : prime < 2 ^ 255 := by decide +kernel
  have hsquare : 2 ^ 255 * 2 ^ 255 = 2 ^ 510 := by decide +kernel
  have hx : A * B < 2 ^ 510 + 2 ^ 255 := by
    have := Nat.mul_lt_mul'' hA hB
    omega
  have hy : prime * Q + R < 2 ^ 510 + 2 ^ 255 := by
    have := Nat.mul_lt_mul'' hP hQ
    omega
  refine eq_of_moduli _ _ hx hy fun m hm => ?_
  obtain ⟨w, hw⟩ := h m hm
  exact ⟨w, by simp only [Int.natCast_add, Int.natCast_mul]; exact hw⟩

/-- **The field square.** Where the chip holds, `a * a = p * q + r` and `r < p`. -/
theorem checkSquare_spec (a q r : Limbs) (residues : List SquareResidues)
    (hwidths : residues.map (·.width) = pairWidths) :
    ChipSpec (checkSquare a q r residues) (fun _ F v =>
      a.value F v * a.value F v = prime * q.value F v + r.value F v ∧
        r.value F v < prime) := by
  unfold checkSquare
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (canonical_spec r) wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec a.limb0 0 59) wf fun a₀ st wf => ?_
  refine ChipSpec.step (slice_spec q.limb0 0 59) wf fun q₀ st wf => ?_
  refine ChipSpec.step (slice_spec r.limb0 0 59) wf fun r₀ st wf => ?_
  refine ChipSpec.step (squareCongruence_spec 59 (by decide) (by decide) .dropped a₀ q₀ r₀) wf
    fun _ st wf => ?_
  refine ChipSpec.last (forEach_spec residues fun pair hpair =>
    checkSquarePair_spec a q r pair (by rw [← hwidths]; exact List.mem_map_of_mem hpair)) wf
    fun _ F v hcanon ha₀ hq₀ hr₀ hlow hpairs => ?_
  refine ⟨?_, hcanon⟩
  obtain ⟨α, hα⟩ := a.value_low59 F v a₀ ha₀
  obtain ⟨γ, hγ⟩ := q.value_low59 F v q₀ hq₀
  obtain ⟨δ, hδ⟩ := r.value_low59 F v r₀ hr₀
  obtain ⟨w, hw⟩ := hlow
  have hlow' := product_of_residues hα hα hγ hδ hw
  have hA : a.value F v < 2 ^ 255 := number_lt _ 255
  have hQ : q.value F v < 2 ^ 255 := number_lt _ 255
  have hR : r.value F v < 2 ^ 255 := number_lt _ 255
  refine product_of_congruences hA hA hQ hR fun m hm => ?_
  simp only [moduli, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | ⟨j, hj, rfl | rfl⟩
  · exact ⟨_, by simpa using hlow'⟩
  · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    obtain ⟨w₁, -, h₁, -⟩ := hpairs pair hpair
    have hone : 1 ≤ 2 ^ pair.width := Nat.one_le_two_pow
    exact ⟨w₁, by simpa [Int.natCast_sub hone] using h₁⟩
  · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp (hwidths ▸ hj)
    obtain ⟨-, w₂, -, h₂⟩ := hpairs pair hpair
    exact ⟨w₂, by simpa using h₂⟩

end Gadgets.FieldProduct
