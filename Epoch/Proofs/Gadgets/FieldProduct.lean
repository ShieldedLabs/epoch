import Epoch.Gadgets.FieldProduct
import Epoch.Proofs.Arithmetization.Builder

/-!
# The field product chip's congruences

What the field product chip's checks say, as integers. A vector's bits are read as a number
(`number`), and the summands of a check total the pieces' numbers, each at its column, and a
constant (`Summands.total`).

A check adds its summands, reduces them by a plan to two a column, gathers those into two words
and holds the two against a constant. The plan is computed from the pieces and is not part of
any proof: every step a plan can take keeps the total modulo the modulus, whatever the step
names (`step_spec`), so any plan does (`plan_spec`, `reduce_spec`). Three steps carry it:

- taking bits out of a piece leaves the same total (`take_total`);
- adding three vectors bit by bit into a sum and a carry keeps their total
  (`number_fullAdder`, `compress_spec`), with a carry past the top column going where the wrap
  sends it (`weight_spec`, `add_spec`);
- bits in different columns XORed into one word total the word (`number_xor_placed`,
  `gather_spec`).

The final check is proved for each modulus (`check_spec`, `check_claimed_spec`), and with it the
product congruence modulo `2 ^ k - 1` (`cyclicCheck_spec`).
-/

namespace Gadgets.FieldProduct

open Arithmetization

/-! ## Bits as numbers -/

/-- The number whose bit `i` is `f i`, for `i < n`. -/
def number (f : Bits) : Nat → Nat
  | 0 => 0
  | n + 1 => number f n + (f n).toNat * 2 ^ n

theorem number_congr {f g : Bits} : ∀ n : Nat, (∀ i < n, f i = g i) → number f n = number g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [number, number, number_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem number_lt (f : Bits) : ∀ n : Nat, number f n < 2 ^ n
  | 0 => by simp [number]
  | n + 1 => by
    have ih := number_lt f n
    rw [number, Nat.pow_succ]
    cases f n <;> simp <;> omega

/-- The low `m` bits, and the rest above them. -/
theorem number_add (f : Bits) (m : Nat) : ∀ j : Nat,
    number f (m + j) = number f m + 2 ^ m * number (fun i => f (i + m)) j
  | 0 => by simp [number]
  | j + 1 => by
    rw [← Nat.add_assoc, number, number_add f m j, number, Nat.mul_add, Nat.pow_add,
      Nat.add_comm j m]
    cases f (m + j) <;> simp [Nat.mul_comm] <;> omega

/-- Three words added bit by bit: the sum bits, and twice the carry bits, total the three. A
carry bit is `y` where `x` and `y` agree and `z` where they differ. -/
theorem number_fullAdder (x y z : Bits) : ∀ n : Nat,
    number (fun i => x i ^^ y i ^^ z i) n +
        2 * number (fun i => ((x i ^^ y i) && (y i ^^ z i)) ^^ y i) n =
      number x n + number y n + number z n
  | 0 => rfl
  | n + 1 => by
    have ih := number_fullAdder x y z n
    simp only [number]
    generalize number (fun i => x i ^^ y i ^^ z i) n = sum at ih ⊢
    generalize number (fun i => ((x i ^^ y i) && (y i ^^ z i)) ^^ y i) n = carry at ih ⊢
    generalize 2 ^ n = p
    cases x n <;> cases y n <;> cases z n <;> simp <;> omega

/-- A word with every column inverted is `2 ^ n - 1` less it. -/
theorem number_inverted (f : Bits) : ∀ n : Nat,
    number (fun i => f i ^^ (2 ^ n - 1).testBit i) n + number f n = 2 ^ n - 1 := by
  intro n
  rw [number_congr (g := fun i => !f i) n fun i hi => by
    rw [Nat.testBit_two_pow_sub_one]; simp [hi]]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [number, Nat.pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases f n <;> simp <;> omega

/-- A power of two is its power by the exponent modulo `k`, up to a multiple of `2 ^ k - 1`. -/
theorem two_pow_cyclic {k : Nat} (n : Nat) : ∃ q : Nat, 2 ^ n = 2 ^ (n % k) + (2 ^ k - 1) * q := by
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have step : ∀ d : Nat, ∃ q : Nat, (2 ^ k) ^ d = 1 + (2 ^ k - 1) * q := by
    intro d
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q * 2 ^ k + 1, ?_⟩
      rw [Nat.pow_succ, hq, Nat.add_mul, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      omega
  obtain ⟨q, hq⟩ := step (n / k)
  refine ⟨2 ^ (n % k) * q, ?_⟩
  conv => lhs; rw [← Nat.mod_add_div n k]
  rw [Nat.pow_add, Nat.pow_mul, hq, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

/-- A ripple-carry addition: if each result bit is the three bits' sum bit and each next carry
their carry, the two words and the carry in total the result and the carry out. -/
theorem number_ripple (x y r carry : Bits) : ∀ n : Nat,
    (∀ i < n, r i = (x i ^^ y i ^^ carry i)) →
    (∀ i < n, carry (i + 1) = ((x i && y i) || (x i && carry i) || (y i && carry i))) →
    number x n + number y n + (carry 0).toNat = number r n + 2 ^ n * (carry n).toNat
  | 0, _, _ => by simp [number]
  | n + 1, hr, hc => by
    have ih := number_ripple x y r carry n (fun i hi => hr i (by omega)) (fun i hi => hc i (by omega))
    have hrn := hr n (by omega)
    have hcn := hc n (by omega)
    simp only [number, Nat.pow_succ]
    generalize 2 ^ n = p at ih ⊢
    revert ih hrn hcn
    cases x n <;> cases y n <;> cases carry n <;> cases r n <;> cases carry (n + 1) <;> simp <;>
      omega

/-- The final check modulo `2 ^ k - 1`: rows saying the carry into the next column, around the
top, is what a column's bits make it. The two words then sum to the result, up to a multiple of
`2 ^ k - 1`: the carry that goes round. -/
theorem number_endAround {k : Nat} (x y result : Bits)
    (rows : ∀ i < k, ((x i ^^ y i) && (y i ^^ result i)) =
      (x i ^^ (x ((i + 1) % k) ^^ y ((i + 1) % k) ^^ result ((i + 1) % k)))) :
    ∃ round : Nat, number x k + number y k = number result k + (2 ^ k - 1) * round := by
  let carries : Bits := fun i => x i ^^ y i ^^ result i
  let carry : Bits := fun i => if i < k then carries i else carries 0
  have h := number_ripple x y result carry k
    (fun i hi => by
      show result i = (x i ^^ y i ^^ (if i < k then carries i else carries 0))
      simp only [hi, ↓reduceIte, carries]
      cases x i <;> cases y i <;> cases result i <;> rfl)
    (fun i hi => by
      have hrow := rows i hi
      have hnext : carry (i + 1) = carries ((i + 1) % k) := by
        show (if i + 1 < k then carries (i + 1) else carries 0) = _
        by_cases hlt : i + 1 < k
        · simp [hlt, Nat.mod_eq_of_lt hlt]
        · simp [show i + 1 = k from by omega]
      have hi' : carry i = carries i := by simp [carry, hi]
      rw [hnext, hi']
      show (x ((i + 1) % k) ^^ y ((i + 1) % k) ^^ result ((i + 1) % k)) = _
      revert hrow
      simp only [carries]
      cases x i <;> cases y i <;> cases result i <;>
        cases (x ((i + 1) % k) ^^ y ((i + 1) % k) ^^ result ((i + 1) % k)) <;> simp)
  have h0 : carry 0 = carries 0 := by simp [carry]
  have hkk : carry k = carries 0 := by simp [carry]
  rw [h0, hkk] at h
  refine ⟨(carries 0).toNat, ?_⟩
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.sub_mul]
  have : (carries 0).toNat ≤ 2 ^ k * (carries 0).toNat := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- A constant's bits are the constant, below the width. -/
theorem number_testBit (c : Nat) : ∀ n : Nat, number (fun i => c.testBit i) n = c % 2 ^ n
  | 0 => by simp [number, Nat.mod_one]
  | n + 1 => by
    rw [number, number_testBit c n, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ n) with h | h <;> simp [h]

/-- A word of one bit repeated is zero or all ones. -/
theorem number_repeated (b : Bool) : ∀ n : Nat,
    number (fun _ => b) n = if b then 2 ^ n - 1 else 0
  | 0 => by cases b <;> rfl
  | n + 1 => by
    have ih := number_repeated b n
    have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [number, ih, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- A word of zeros is zero. -/
theorem number_zero {f : Bits} : ∀ n : Nat, (∀ i < n, f i = false) → number f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [number, number_zero n (fun i hi => h i (by omega)), h n (by omega)]; simp

/-- A number below `2 ^ m` has no bit from `m` up. -/
theorem number_high_zero {f : Bits} {m : Nat} : ∀ n : Nat, number f n < 2 ^ m →
    ∀ i, m ≤ i → i < n → f i = false
  | 0, _, i, _, hi => by omega
  | n + 1, h, i, hm, hi => by
    rw [number] at h
    by_cases hin : i = n
    · subst hin
      cases hf : f i with
      | false => rfl
      | true =>
        rw [hf] at h
        have : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hm
        simp at h
        omega
    · exact number_high_zero n (by omega) i hm (by omega)

/-- A power of two is plus or minus its power by the exponent modulo `k`, by how many times it
went round, up to a multiple of `2 ^ k + 1`. -/
theorem two_pow_negacyclic {k : Nat} (n : Nat) : ∃ q : Int,
    (2 : Int) ^ n = (if (n / k) % 2 = 1 then -1 else 1) * 2 ^ (n % k) + (2 ^ k + 1) * q := by
  have step : ∀ d : Nat, ∃ q : Int,
      ((2 : Int) ^ k) ^ d = (if d % 2 = 1 then -1 else 1) + (2 ^ k + 1) * q := by
    intro d
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      obtain ⟨q, hq⟩ := ih
      rw [Int.pow_succ, hq]
      generalize (2 : Int) ^ k = X
      rcases Nat.mod_two_eq_zero_or_one d with h | h
      · have h' : (d + 1) % 2 = 1 := by omega
        simp only [h, h', Nat.zero_ne_one, ↓reduceIte]
        exact ⟨1 + q * X, by grind⟩
      · have h' : (d + 1) % 2 ≠ 1 := by omega
        simp only [h, h', ↓reduceIte]
        exact ⟨-1 + q * X, by grind⟩
  obtain ⟨q, hq⟩ := step (n / k)
  refine ⟨2 ^ (n % k) * q, ?_⟩
  conv => lhs; rw [← Nat.mod_add_div n k]
  rw [Int.pow_add, Int.pow_mul, hq]
  grind

/-! ## Summands, as integers -/

variable {k : Nat}

/-- The number vector `x` holds in state `F` on committed vectors `v`. -/
abbrev valueOf (F : BuildState) (v : Nat → Bits) {w : Nat} (x : Vec w) : Nat :=
  number (F.val v x.expr) w

/-- The number a piece holds: its vector's bits from its offset, one for each of its columns. -/
def Piece.value (p : Piece) (F : BuildState) (v : Nat → Bits) : Nat :=
  number (fun i => F.val v p.source.expr (i + p.offset)) (p.hi - p.lo)

/-- The pieces' total: each at its first column. -/
def piecesTotal (F : BuildState) (v : Nat → Bits) (pieces : List Piece) : Int :=
  (pieces.map fun p => (p.value F v : Int) * 2 ^ p.lo).sum

/-- The summands' total: the pieces and the constant. -/
def Summands.total (s : Summands k) (F : BuildState) (v : Nat → Bits) : Int :=
  piecesTotal F v s.pieces + s.const

theorem piecesTotal_cons (F : BuildState) (v : Nat → Bits) (p : Piece) (rest : List Piece) :
    piecesTotal F v (p :: rest) = (p.value F v : Int) * 2 ^ p.lo + piecesTotal F v rest := by
  simp [piecesTotal]

theorem piecesTotal_append (F : BuildState) (v : Nat → Bits) (a b : List Piece) :
    piecesTotal F v (a ++ b) = piecesTotal F v a + piecesTotal F v b := by
  simp [piecesTotal]

/-- A piece is its bits below a column, those from it up to another, and those above. -/
theorem Piece.value_split (p : Piece) (F : BuildState) (v : Nat → Bits) {start stop : Nat}
    (hlo : p.lo ≤ start) (hmid : start ≤ stop) (hhi : stop ≤ p.hi) :
    (p.value F v : Int) * 2 ^ p.lo =
      (({ p with hi := start } : Piece).value F v : Int) * 2 ^ p.lo +
      (({ p with offset := p.offset + (start - p.lo), lo := start, hi := stop } : Piece).value
        F v : Int) * 2 ^ start +
      (({ p with offset := p.offset + (stop - p.lo), lo := stop } : Piece).value F v : Int) *
        2 ^ stop := by
  simp only [Piece.value]
  generalize hf : (fun i => F.val v p.source.expr (i + p.offset)) = f
  have e₁ : (fun i => F.val v p.source.expr (i + (p.offset + (start - p.lo)))) =
      fun i => f (i + (start - p.lo)) := by
    subst hf; funext i; simp only []; congr 1; omega
  have e₂ : (fun i => F.val v p.source.expr (i + (p.offset + (stop - p.lo)))) =
      fun i => f (i + (stop - start) + (start - p.lo)) := by
    subst hf; funext i; simp only []; congr 1; omega
  rw [e₁, e₂]
  have h₁ := number_add f (start - p.lo) (stop - start + (p.hi - stop))
  have h₂ := number_add (fun i => f (i + (start - p.lo))) (stop - start) (p.hi - stop)
  rw [show start - p.lo + (stop - start + (p.hi - stop)) = p.hi - p.lo from by omega] at h₁
  rw [h₁, h₂]
  have p₁ : (2 : Int) ^ start = 2 ^ p.lo * 2 ^ (start - p.lo) := by
    rw [← Int.pow_add]; congr 1; omega
  have p₂ : (2 : Int) ^ stop = 2 ^ p.lo * 2 ^ (start - p.lo) * 2 ^ (stop - start) := by
    rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
  rw [p₁, p₂]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  grind

/-- Taking bits of a piece keeps the total: the bits taken, and the pieces left. -/
theorem take_total (F : BuildState) (v : Nat → Bits) (id start stop : Nat) :
    ∀ (pieces : List Piece) (p : Piece) (rest : List Piece),
      Summands.take id start stop pieces = some (p, rest) →
      piecesTotal F v pieces = (p.value F v : Int) * 2 ^ start + piecesTotal F v rest ∧
        p.lo = start ∧ p.hi = stop
  | [], _, _, h => by simp [Summands.take] at h
  | q :: qs, p, rest, h => by
    simp only [Summands.take] at h
    by_cases hcover : q.id = id ∧ q.lo ≤ start ∧ start ≤ stop ∧ stop ≤ q.hi
    · rw [ite_eq_left hcover] at h
      obtain ⟨-, hlo, hmid, hhi⟩ := hcover
      injection h with h
      injection h with hp hrest
      subst hp hrest
      refine ⟨?_, rfl, rfl⟩
      rw [piecesTotal_cons, q.value_split F v hlo hmid hhi, piecesTotal_append,
        piecesTotal_append]
      have hbelow : piecesTotal F v (if q.lo < start then [{ q with hi := start }] else []) =
          (({ q with hi := start } : Piece).value F v : Int) * 2 ^ q.lo := by
        by_cases hb : q.lo < start
        · simp [hb, piecesTotal]
        · simp [hb, piecesTotal, Piece.value, show start - q.lo = 0 from by omega, number]
      have habove : piecesTotal F v (if stop < q.hi then
            [{ q with offset := q.offset + (stop - q.lo), lo := stop }] else []) =
          (({ q with offset := q.offset + (stop - q.lo), lo := stop } : Piece).value F v : Int) *
            2 ^ stop := by
        by_cases ha : stop < q.hi
        · simp [ha, piecesTotal]
        · simp [ha, piecesTotal, Piece.value, show q.hi - stop = 0 from by omega, number]
      rw [hbelow, habove]
      omega
    · rw [ite_eq_right hcover] at h
      cases htake : Summands.take id start stop qs with
      | none => simp [htake] at h
      | some found =>
        obtain ⟨taken, left⟩ := found
        rw [htake] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hp, hrest⟩ := h
        subst hp hrest
        obtain ⟨htotal, hlo, hhi⟩ := take_total F v id start stop qs taken left htake
        refine ⟨?_, hlo, hhi⟩
        rw [piecesTotal_cons, piecesTotal_cons, htotal]
        omega

open Builder

/-- Part of a vector holds its bits from `i` up. -/
theorem part_spec {w : Nat} (x : Vec w) (i len : Nat) :
    ChipSpec (part x i len) (fun r F v => F.val v r.expr = fun j => F.val v x.expr (j + i)) := by
  unfold part
  by_cases h : i = 0 ∧ len = w
  · rw [ite_eq_left h]
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun F v => by
      simp [Logic.Assuming, h.1]
  · rw [ite_eq_right h]
    exact slice_spec x i len

/-- The first bits of a piece are the piece's vector's from its offset. -/
theorem bits_spec (p : Piece) (len : Nat) :
    ChipSpec (p.bits len) (fun r F v =>
      valueOf F v r = number (fun i => F.val v p.source.expr (i + p.offset)) len) := by
  unfold Piece.bits
  exact (part_spec p.source p.offset len).mono fun r F v h => by rw [valueOf, h]

/-- The modulus is the wrap's. -/
theorem modulus_congr {r s : Summands k} (h : r.wrap = s.wrap) : r.modulus = s.modulus := by
  simp [Summands.modulus, h]

/-- A specification of a step of a summands program from `s`: it keeps the wrap, whatever the
witness, and modulo the modulus it adds `added` to the total. -/
abbrev AddsSpec (s : Summands k) (prog : BuilderM (Summands k))
    (added : BuildState → (Nat → Bits) → Int) : Prop :=
  chipLogic.Spec (fun _ => True) prog (fun _ r _ => r.wrap = s.wrap)
    (fun r F v => ∃ wrapped : Int, r.total F v = s.total F v + added F v + s.modulus * wrapped)

/-- A new piece adds its vector at its column. -/
theorem total_push (s : Summands k) (lo : Nat) {w : Nat} (x : Vec w) (F : BuildState)
    (v : Nat → Bits) {density : Nat} :
    (s.push lo x density).total F v = s.total F v + (valueOf F v x : Int) * 2 ^ lo := by
  have hvalue : (⟨s.fresh, w, x, 0, lo, lo + w, density⟩ : Piece).value F v =
      valueOf F v x := by
    show number (fun i => F.val v x.expr (i + 0)) (lo + w - lo) = number (F.val v x.expr) w
    rw [Nat.add_sub_cancel_left]; rfl
  simp only [Summands.total, Summands.push, piecesTotal_append, piecesTotal_cons, hvalue]
  simp [piecesTotal]
  omega

/-- A signed vector adds plus or minus itself at its column, exactly. -/
theorem signed_spec (s : Summands k) {len : Nat} (x : Vec len) (column : Nat) (negative : Bool)
    (density : Nat := 2) :
    AddsSpec s (s.signed x column negative density) (fun F v =>
      (if negative then -1 else 1) * ((valueOf F v x : Int) * 2 ^ column)) := by
  unfold Summands.signed
  cases negative with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ =>
      ⟨0, by rw [total_push]; simp⟩
  | true =>
    simp only [↓reduceIte]
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (constant_spec len (2 ^ len - 1)) wf fun ones st wf => ?_
    refine ChipSpec.step (xor_spec x ones) wf fun stored st wf => ?_
    refine Logic.done wf rfl fun F v _ _ hones hstored => ⟨0, ?_⟩
    have hone : 1 ≤ 2 ^ len := Nat.one_le_two_pow
    have hnat : valueOf F v stored + valueOf F v x = 2 ^ len - 1 := by
      rw [valueOf, hstored, hones]; exact number_inverted _ len
    have hint : (valueOf F v stored : Int) + valueOf F v x = 2 ^ len - 1 := by
      have := congrArg (fun n : Nat => (n : Int)) hnat
      simpa [Int.natCast_sub hone] using this
    have hpush := total_push s column stored F v (density := density)
    simp only [Summands.total, Summands.push] at hpush ⊢
    generalize (2 : Int) ^ column = c at hpush ⊢
    have : (valueOf F v stored : Int) = 2 ^ len - 1 - valueOf F v x := by omega
    rw [this] at hpush
    grind

/-! ## Adding with the wrap -/

/-- What weight `2 ^ position` comes to modulo the modulus: plus or minus its column's, or
nothing past the top column of a dropped wrap. -/
def Summands.weight (s : Summands k) (position : Nat) : Int :=
  if s.wrap = .dropped ∧ k ≤ position then 0
  else (if s.flips position then -1 else 1) * 2 ^ s.column position

theorem weight_spec (s : Summands k) (position : Nat) :
    ∃ q : Int, (2 : Int) ^ position = s.weight position + s.modulus * q := by
  obtain ⟨wrap, pieces, fresh, const⟩ := s
  cases wrap with
  | dropped =>
    by_cases h : k ≤ position
    · refine ⟨2 ^ (position - k), ?_⟩
      simp only [Summands.weight, Summands.modulus, h, and_self, ↓reduceIte, Int.zero_add]
      rw [← Int.pow_add]; congr 1; omega
    · exact ⟨0, by simp [Summands.weight, Summands.flips, Summands.column, h]⟩
  | cyclic =>
    obtain ⟨q, hq⟩ := two_pow_cyclic (k := k) position
    have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨q, ?_⟩
    have := congrArg (fun n : Nat => (n : Int)) hq
    simp only [Summands.weight, Summands.flips, Summands.column, Summands.modulus]
    simpa [Int.natCast_sub hone] using this
  | negacyclic =>
    obtain ⟨q, hq⟩ := two_pow_negacyclic (k := k) position
    refine ⟨q, ?_⟩
    simp only [Summands.weight, Summands.flips, Summands.column, Summands.modulus]
    simpa using hq

/-- The sign of a vector stored negated where its weight counts negative. -/
theorem sign_bne (negative flips : Bool) :
    (if (negative != flips) = true then (-1 : Int) else 1) =
      (if negative then -1 else 1) * (if flips then -1 else 1) := by
  cases negative <;> cases flips <;> rfl

/-- The step of `addFrom_spec`, as algebra. -/
theorem addFrom_algebra (total sign flip c l low high modulus q w₁ w₂ : Int) :
    total + sign * flip * (low * c) + modulus * w₁ +
        sign * ((flip * c + modulus * q) * l * high) + modulus * w₂ =
      total + sign * ((flip * c + modulus * q) * (low + l * high)) +
        modulus * (w₁ + w₂ - sign * q * low) := by
  grind

/-- Adding a vector's bits turn by turn adds plus or minus all of them, at their weights. -/
theorem addFrom_spec {w : Nat} (x : Vec w) (negative : Bool) (hk : 0 < k) (density : Nat) :
    ∀ (fuel : Nat) (s : Summands k) (offset position : Nat), w ≤ offset + fuel →
      AddsSpec s (Summands.addFrom x negative density fuel s offset position) (fun F v =>
        (if negative then -1 else 1) *
          (2 ^ position * (number (fun i => F.val v x.expr (i + offset)) (w - offset) : Int)))
  | 0, s, offset, position, h => by
    simp only [Summands.addFrom]
    exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ =>
      ⟨0, by simp [show w - offset = 0 from by omega, number]⟩
  | fuel + 1, s, offset, position, h => by
    simp only [Summands.addFrom]
    by_cases hstop : w ≤ offset ∨ (s.wrap = .dropped ∧ k ≤ position)
    · rw [ite_eq_left hstop]
      refine Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ => ?_
      rcases hstop with h0 | ⟨hd, hp⟩
      · exact ⟨0, by simp [show w - offset = 0 from by omega, number]⟩
      · refine ⟨-((if negative then -1 else 1) * (2 ^ (position - k) *
          (number (fun i => F.val v x.expr (i + offset)) (w - offset) : Int))), ?_⟩
        have hpow : (2 : Int) ^ position = 2 ^ k * 2 ^ (position - k) := by
          rw [← Int.pow_add]; congr 1; omega
        have hm : s.modulus = 2 ^ k := by simp [Summands.modulus, hd]
        rw [hm, hpow]
        grind
    · rw [ite_eq_right hstop]
      have hcolumn : s.column position < k := by
        unfold Summands.column
        by_cases hd : s.wrap = .dropped
        · rw [ite_eq_left hd]; exact Nat.lt_of_not_le fun hp => hstop (Or.inr ⟨hd, hp⟩)
        · rw [ite_eq_right hd]; exact Nat.mod_lt _ hk
      have hweight : s.weight position =
          (if s.flips position then -1 else 1) * 2 ^ s.column position := by
        unfold Summands.weight
        rw [ite_eq_right fun hd => hstop (Or.inr hd)]
      generalize hlen : min (w - offset) (k - s.column position) = len
      have hlen₁ : len ≤ w - offset := by omega
      refine Logic.Spec.intro fun st wf _ => ?_
      refine ChipSpec.step (part_spec x offset len) wf fun bits st wf => ?_
      refine Logic.step (signed_spec s bits (s.column position) (negative != s.flips position)
        density)
        wf trivial fun s' st wf _ hwrap => ?_
      refine Logic.last (addFrom_spec x negative hk density fuel s' (offset + len) (position + len)
        (by omega)) wf trivial
        fun r t _ _ hwrap' => ⟨hwrap'.trans hwrap, fun F v _ _ hbits hsigned hrest => ?_⟩
      obtain ⟨w₁, e₁⟩ := hsigned
      obtain ⟨w₂, e₂⟩ := hrest
      obtain ⟨q, hq⟩ := weight_spec s position
      rw [modulus_congr hwrap] at e₂
      dsimp only at e₁ e₂ hbits ⊢
      rw [e₂, e₁, sign_bne]
      rw [hweight] at hq
      have hsplit := number_add (fun i => F.val v x.expr (i + offset)) len (w - offset - len)
      rw [show len + (w - offset - len) = w - offset from by omega] at hsplit
      have hrest : (fun i => F.val v x.expr (i + (offset + len))) =
          fun i => F.val v x.expr (i + len + offset) := by
        funext i; congr 1; omega
      have hvalue : valueOf F v bits = number (fun i => F.val v x.expr (i + offset)) len := by
        rw [valueOf, hbits]
      rw [show w - (offset + len) = w - offset - len from by omega, hrest, hsplit, hvalue]
      generalize number (fun i => F.val v x.expr (i + offset)) len = low
      generalize number (fun i => F.val v x.expr (i + len + offset)) (w - offset - len) = high
      rw [Int.pow_add, hq]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
      refine ⟨w₁ + w₂ - (if negative then -1 else 1) * q * low, ?_⟩
      exact addFrom_algebra _ _ _ _ _ _ _ _ _ _ _

/-- A word with one bit XORed into every column is the word or its complement. -/
theorem number_flipped (f : Bits) (b : Bool) (n : Nat) :
    (number (fun i => f i ^^ b) n : Int) = if b then 2 ^ n - 1 - (number f n : Int) else number f n := by
  cases b with
  | false => simp
  | true =>
    have hsum := number_inverted f n
    have heq : number (fun i => f i ^^ true) n =
        number (fun i => f i ^^ (2 ^ n - 1).testBit i) n :=
      number_congr n fun i hi => by rw [Nat.testBit_two_pow_sub_one]; simp [hi]
    have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hnat : number (fun i => f i ^^ true) n + number f n = 2 ^ n - 1 := by rw [heq]; exact hsum
    have hint : (number (fun i => f i ^^ true) n : Int) + number f n = 2 ^ n - 1 := by
      have := congrArg (fun n : Nat => (n : Int)) hnat
      simpa [Int.natCast_sub hone] using this
    simp only [↓reduceIte]
    omega

/-- A word turned up `t` columns, with its low `t` columns XORed with one bit and the rest with
another: the bits that went round, and `2 ^ t` times those that did not. -/
theorem number_turned_flipped (x g : Bits) {t : Nat} (ht : t < k)
    (hg : ∀ i < k, g i = x ((i + (k - t)) % k)) (low high : Bool) :
    (number (fun i => g i ^^ (if i < t then low else high)) k : Int) =
      (if low then 2 ^ t - 1 - (number (fun i => x (i + (k - t))) t : Int)
        else number (fun i => x (i + (k - t))) t) +
      2 ^ t * (if high then 2 ^ (k - t) - 1 - (number x (k - t) : Int) else number x (k - t)) := by
  have hsplit := number_add (fun i => g i ^^ (if i < t then low else high)) t (k - t)
  rw [show t + (k - t) = k from by omega] at hsplit
  have hlow : number (fun i => g i ^^ (if i < t then low else high)) t =
      number (fun i => x (i + (k - t)) ^^ low) t :=
    number_congr t fun i hi => by
      rw [hg i (by omega), Nat.mod_eq_of_lt (by omega)]; simp [hi]
  have hhigh : number (fun i => g (i + t) ^^ (if i + t < t then low else high)) (k - t) =
      number (fun i => x i ^^ high) (k - t) :=
    number_congr (k - t) fun i hi => by
      rw [hg (i + t) (by omega), show i + t + (k - t) = i + k from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      simp [show ¬ i + t < t from by omega]
  rw [hsplit, hlow, hhigh]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [number_flipped, number_flipped]

/-- A stored word less its mask, by which of its two parts are inverted. -/
theorem word_flags (T E K low high : Int) (hTE : T * E = K) (lowFlag highFlag : Bool) :
    ((if lowFlag = true then T - 1 - high else high) +
        T * (if highFlag = true then E - 1 - low else low)) -
      ((if highFlag = true then K - T else 0) + (if lowFlag = true then T - 1 else 0)) =
      (if lowFlag = true then -1 else 1) * high + T * ((if highFlag = true then -1 else 1) * low) := by
  subst hTE
  cases lowFlag <;> cases highFlag <;> simp <;> grind

/-- The step of `word_spec`, as algebra: `κ` is what `2 ^ k` comes to modulo the modulus. -/
theorem word_algebra (sign flip flip' T E K modulus low high q κ : Int) (hTE : T * E = K)
    (hK : K = κ + modulus) (hflip : flip' = κ * flip) :
    sign * flip' * high + T * (sign * flip * low) =
      sign * ((flip * T + modulus * q) * (low + E * high)) +
        modulus * (-(sign * (flip * high + q * (low + E * high)))) := by
  subst hflip
  have hK' : T * E = κ + modulus := hTE.trans hK
  grind

/-- A word turned up `turn` columns holds each bit `turn` columns up, around the top. -/
theorem turnedUp_spec (x : Vec k) (turn : Nat) :
    ChipSpec (Summands.turnedUp x turn) (fun r F v =>
      ∀ i < k, F.val v r.expr i = F.val v x.expr ((i + (k - turn)) % k)) := by
  unfold Summands.turnedUp
  by_cases h0 : turn = 0
  · rw [ite_eq_left h0]
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun F v => by
      intro i hi
      simp [h0, Nat.mod_eq_of_lt hi]
  · rw [ite_eq_right h0]
    exact (rotateRight_spec x (k - turn)).mono fun r F v h i _ => by rw [h]

/-- A word with the columns of `mask` inverted. -/
theorem inverted_spec (x : Vec k) (mask : Nat) :
    ChipSpec (Summands.inverted x mask) (fun r F v =>
      valueOf F v r = number (fun i => F.val v x.expr i ^^ mask.testBit i) k) := by
  unfold Summands.inverted
  by_cases hz : mask = 0
  · simp only [hz, ↓reduceIte]
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun F v => by
      simp [valueOf, Logic.Assuming]
  · simp only [hz, ↓reduceIte]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (constant_spec k mask) wf fun ones s wf => ?_
    refine ChipSpec.last (xor_spec x ones) wf fun r F v hones hxor => ?_
    rw [valueOf, hxor, hones]

/-- The columns that count negative are the low ones, the rest, both or neither. -/
theorem negativeColumns_testBit (s : Summands k) (hk : 0 < k) (shift : Nat) (negative : Bool)
    {i : Nat} (hi : i < k) :
    (s.negativeColumns shift negative).testBit i =
      if i < shift % k then (negative != s.flips (shift + k)) else (negative != s.flips shift) := by
  have ht : shift % k < k := Nat.mod_lt _ hk
  have hle : 2 ^ (shift % k) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ht)
  have hone : 1 ≤ 2 ^ (shift % k) := Nat.one_le_two_pow
  have hfactor : 2 ^ k - 2 ^ (shift % k) = (2 ^ (k - shift % k) - 1) * 2 ^ (shift % k) := by
    rw [Nat.sub_mul, ← Nat.pow_add, Nat.one_mul]; congr 2; omega
  unfold Summands.negativeColumns
  generalize (negative != s.flips shift) = high
  generalize (negative != s.flips (shift + k)) = low
  cases high <;> cases low
  · simp
  · simp
  · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, hfactor, Nat.testBit_mul_two_pow,
      Nat.testBit_two_pow_sub_one]
    by_cases hlt : i < shift % k
    · simp [hlt]; omega
    · simp [hlt]; omega
  · rw [show (if true = true then 2 ^ k - 2 ^ (shift % k) else 0) +
        (if true = true then 2 ^ (shift % k) - 1 else 0) = 2 ^ k - 1 from by simp; omega]
    simp [hi]

/-- Adding a whole word adds plus or minus `2 ^ shift` times it, under a wrap that returns. -/
theorem word_spec (s : Summands k) (hk : 0 < k) (hw : s.wrap ≠ .dropped) (x : Vec k)
    (shift : Nat) (negative : Bool) (density : Nat := 2) :
    AddsSpec s (s.word x shift negative density) (fun F v =>
      (if negative then -1 else 1) * (2 ^ shift * (valueOf F v x : Int))) := by
  unfold Summands.word
  have ht : shift % k < k := Nat.mod_lt _ hk
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (turnedUp_spec x (shift % k)) wf fun turned st wf => ?_
  refine ChipSpec.step (inverted_spec turned _) wf fun stored st wf => ?_
  refine Logic.done wf rfl fun F v _ _ hturned hstored => ?_
  have hbits : valueOf F v stored = number (fun i => F.val v turned.expr i ^^
      (if i < shift % k then (negative != s.flips (shift + k)) else (negative != s.flips shift)))
        k := by
    rw [hstored]
    exact number_congr k fun i hi => by rw [negativeColumns_testBit s hk shift negative hi]
  have hvalue := number_turned_flipped (F.val v x.expr) (F.val v turned.expr) ht hturned
    (negative != s.flips (shift + k)) (negative != s.flips shift)
  rw [← hbits] at hvalue
  have hx := number_add (F.val v x.expr) (k - shift % k) (shift % k)
  rw [show k - shift % k + shift % k = k from by omega] at hx
  have hxInt : (valueOf F v x : Int) = (number (F.val v x.expr) (k - shift % k) : Int) +
      2 ^ (k - shift % k) * (number (fun i => F.val v x.expr (i + (k - shift % k))) (shift % k) : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hx
    simpa using this
  obtain ⟨q, hq⟩ := weight_spec s shift
  have hpow : (2 : Int) ^ (shift % k) * 2 ^ (k - shift % k) = 2 ^ k := by
    rw [← Int.pow_add]; congr 1; omega
  have hle : 2 ^ (shift % k) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ht)
  have hone : 1 ≤ 2 ^ (shift % k) := Nat.one_le_two_pow
  have hmask : ((s.negativeColumns shift negative : Nat) : Int) =
      (if (negative != s.flips shift) = true then 2 ^ k - 2 ^ (shift % k) else 0) +
        (if (negative != s.flips (shift + k)) = true then 2 ^ (shift % k) - 1 else 0) := by
    unfold Summands.negativeColumns
    cases (negative != s.flips shift) <;> cases (negative != s.flips (shift + k)) <;>
      simp [Int.natCast_sub hle, Int.natCast_sub hone]
  have hpush := total_push s 0 stored F v (density := density)
  have htotal : ({ s.push 0 stored density with
      const := s.const - s.negativeColumns shift negative } :
      Summands k).total F v = s.total F v + (valueOf F v stored : Int) -
        s.negativeColumns shift negative := by
    simp only [Summands.total, Summands.push] at hpush ⊢
    omega
  dsimp only
  have hcolumn : s.column shift = shift % k := by simp [Summands.column, hw]
  have hweight : s.weight shift = (if s.flips shift then -1 else 1) * 2 ^ (shift % k) := by
    simp [Summands.weight, hw, hcolumn]
  have hdiff : (valueOf F v stored : Int) - (s.negativeColumns shift negative : Nat) =
      (if negative then -1 else 1) * (if s.flips (shift + k) then -1 else 1) *
          (number (fun i => F.val v x.expr (i + (k - shift % k))) (shift % k) : Int) +
        2 ^ (shift % k) * ((if negative then -1 else 1) * (if s.flips shift then -1 else 1) *
          (number (F.val v x.expr) (k - shift % k) : Int)) := by
    rw [hvalue, hmask, ← sign_bne, ← sign_bne]
    exact word_flags _ _ _ _ _ hpow _ _
  have hwrap : ∃ κ : Int, (2 : Int) ^ k = κ + s.modulus ∧
      (if s.flips (shift + k) then (-1 : Int) else 1) = κ * (if s.flips shift then -1 else 1) := by
    obtain ⟨wrap, pieces, fresh, const⟩ := s
    cases wrap with
    | dropped => exact absurd rfl hw
    | cyclic => exact ⟨1, by simp only [Summands.modulus]; omega, by simp [Summands.flips]⟩
    | negacyclic =>
      refine ⟨-1, by simp only [Summands.modulus]; omega, ?_⟩
      simp only [Summands.flips, Nat.add_div_right _ hk]
      rcases Nat.mod_two_eq_zero_or_one (shift / k) with hpar | hpar
      · simp [hpar, show (shift / k + 1) % 2 = 1 from by omega]
      · simp [hpar, show (shift / k + 1) % 2 = 0 from by omega]
  obtain ⟨κ, hκ, hflip⟩ := hwrap
  refine ⟨-((if negative then -1 else 1) * ((if s.flips shift then -1 else 1) *
    (number (fun i => F.val v x.expr (i + (k - shift % k))) (shift % k) : Int) +
      q * ((number (F.val v x.expr) (k - shift % k) : Int) + 2 ^ (k - shift % k) *
        (number (fun i => F.val v x.expr (i + (k - shift % k))) (shift % k) : Int)))), ?_⟩
  rw [htotal, hxInt, hq, hweight,
    show s.total F v + (valueOf F v stored : Int) - (s.negativeColumns shift negative : Nat) =
      s.total F v + ((valueOf F v stored : Int) - (s.negativeColumns shift negative : Nat)) from by
        omega, hdiff, word_algebra _ _ _ _ _ _ s.modulus _ _ q κ hpow hκ hflip]
  omega

/-- Adding a vector adds plus or minus `2 ^ shift` times it. -/
theorem add_spec (s : Summands k) (hk : 0 < k) {w : Nat} (x : Vec w) (shift : Nat)
    (negative : Bool) (density : Nat := 2) :
    AddsSpec s (s.add x shift negative density) (fun F v =>
      (if negative then -1 else 1) * (2 ^ shift * (valueOf F v x : Int))) := by
  unfold Summands.add
  by_cases h : w = k ∧ s.wrap ≠ .dropped
  · rw [ite_eq_left h]
    obtain ⟨rfl, hw⟩ := h
    exact word_spec s hk hw ⟨x.expr⟩ shift negative density
  · rw [ite_eq_right h]
    exact addFrom_spec x negative hk density (w + 1) s 0 shift (by omega)

/-! ## Three to two -/

/-- The carries a sum keeps are all of them, modulo the modulus. -/
theorem kept_spec (s : Summands k) (f : Bits) (position len : Nat) :
    ∃ q : Int, (2 : Int) ^ position * (number f len : Int) =
      2 ^ position * (number f (s.kept position len) : Int) + s.modulus * q := by
  obtain ⟨wrap, pieces, fresh, const⟩ := s
  cases wrap with
  | cyclic => exact ⟨0, by simp [Summands.kept]⟩
  | negacyclic => exact ⟨0, by simp [Summands.kept]⟩
  | dropped =>
    simp only [Summands.kept, Summands.modulus]
    by_cases h : len ≤ k - position
    · exact ⟨0, by simp [Nat.min_eq_left h]⟩
    · rw [Nat.min_eq_right (by omega)]
      have hsplit := number_add f (k - position) (len - (k - position))
      rw [show k - position + (len - (k - position)) = len from by omega] at hsplit
      refine ⟨2 ^ (position + (k - position) - k) *
        (number (fun i => f (i + (k - position))) (len - (k - position)) : Int), ?_⟩
      have hpow : (2 : Int) ^ position * 2 ^ (k - position) =
          2 ^ k * 2 ^ (position + (k - position) - k) := by
        rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
      rw [hsplit]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
      rw [Int.mul_add, ← Int.mul_assoc, hpow, Int.mul_assoc]

/-- The carries of three vectors' bits are added one column up. -/
theorem carry_spec (s : Summands k) (hk : 0 < k) {len : Nat} (xy yz y : Vec len) (column : Nat) :
    AddsSpec s (s.carry xy yz y column) (fun F v => 2 ^ (column + 1) *
      (number (fun i => (F.val v xy.expr i && F.val v yz.expr i) ^^ F.val v y.expr i) len : Int)) := by
  unfold Summands.carry
  dsimp only
  by_cases h0 : s.kept (column + 1) len = 0
  · rw [ite_eq_left h0]
    refine Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ => ?_
    obtain ⟨q, hq⟩ := kept_spec s
      (fun i => (F.val v xy.expr i && F.val v yz.expr i) ^^ F.val v y.expr i) (column + 1) len
    rw [h0] at hq
    refine ⟨-q, ?_⟩
    dsimp only
    rw [hq, Int.mul_neg]
    simp only [number, Int.natCast_zero, Int.mul_zero, Int.zero_add]
    omega
  · rw [ite_eq_right h0]
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (part_spec xy 0 _) wf fun xyKept st wf => ?_
    refine ChipSpec.step (part_spec yz 0 _) wf fun yzKept st wf => ?_
    refine ChipSpec.step (part_spec y 0 _) wf fun yKept st wf => ?_
    refine ChipSpec.step (addCommitted_spec _ _) wf fun carries st wf => ?_
    refine ChipSpec.step (xor_spec carries yKept) wf fun product st wf => ?_
    refine ChipSpec.step (pushConstraint_spec xyKept yzKept product) wf fun _ st wf => ?_
    refine Logic.last (add_spec s hk carries (column + 1) false 1) wf trivial
      fun r t _ _ hwrap => ⟨hwrap, fun F v _ _ hxy hyz hy _ hproduct hrow hadd => ?_⟩
    obtain ⟨w, e⟩ := hadd
    obtain ⟨q, hq⟩ := kept_spec s
      (fun i => (F.val v xy.expr i && F.val v yz.expr i) ^^ F.val v y.expr i) (column + 1) len
    have hvalue : valueOf F v carries = number
        (fun i => (F.val v xy.expr i && F.val v yz.expr i) ^^ F.val v y.expr i)
        (s.kept (column + 1) len) := by
      rw [valueOf]
      exact number_congr _ fun i hi => by
        have h := hrow i hi
        dsimp only at hproduct hxy hyz hy
        rw [hproduct, hxy, hyz, hy] at h
        simp only [Nat.add_zero] at h
        rw [h]
        cases F.val v carries.expr i <;> cases F.val v y.expr i <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul] at e
    refine ⟨w - q, ?_⟩
    dsimp only
    rw [e, hvalue, hq, Int.mul_sub]
    omega

theorem compress_algebra (total sum c carry modulus w : Int) :
    total + sum * c + c * 2 * carry + modulus * w =
      total + c * (sum + 2 * carry) + modulus * w := by
  grind

theorem compressAt_algebra (rest const c x y z modulus w : Int) :
    rest + const + c * (x + y + z) + modulus * w =
      x * c + (y * c + (z * c + rest)) + const + 0 + modulus * w := by
  grind

theorem sum_map_zero {α : Type} : ∀ xs : List α, (xs.map fun _ => (0 : Int)).sum = 0
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, sum_map_zero xs]; rfl

/-- Three vectors at a column as two keep their total. -/
theorem compress_spec (s : Summands k) (hk : 0 < k) {len : Nat} (x y z : Vec len)
    (column : Nat) (density : Nat := 6) :
    AddsSpec s (s.compress x y z column density) (fun F v =>
      2 ^ column * ((valueOf F v x : Int) + valueOf F v y + valueOf F v z)) := by
  unfold Summands.compress
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (xor_spec x y) wf fun xy st wf => ?_
  refine ChipSpec.step (xor_spec y z) wf fun yz st wf => ?_
  refine ChipSpec.step (xor_spec xy z) wf fun sum st wf => ?_
  refine Logic.last (carry_spec (s.push column sum density) hk xy yz y column) wf trivial
    fun r t _ _ hwrap => ⟨hwrap, fun F v _ _ hxy hyz hsum hcarry => ?_⟩
  obtain ⟨w, e⟩ := hcarry
  refine ⟨w, ?_⟩
  have hadder := number_fullAdder (F.val v x.expr) (F.val v y.expr) (F.val v z.expr) len
  have hsumValue : valueOf F v sum =
      number (fun i => F.val v x.expr i ^^ F.val v y.expr i ^^ F.val v z.expr i) len := by
    rw [valueOf, hsum, hxy]
  have hInt : (valueOf F v x : Int) + valueOf F v y + valueOf F v z = (valueOf F v sum : Int) +
      2 * (number (fun i => ((F.val v x.expr i ^^ F.val v y.expr i) &&
        (F.val v y.expr i ^^ F.val v z.expr i)) ^^ F.val v y.expr i) len : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hadder
    rw [hsumValue]
    simpa using this.symm
  dsimp only at e ⊢
  rw [hxy, hyz] at e
  rw [e, total_push, hInt, modulus_congr (rfl : (s.push column sum density).wrap = s.wrap), Int.pow_succ]
  exact compress_algebra _ _ _ _ _ _

/-- The third piece's bits leave the pieces with the same total. -/
theorem third_spec (z : Option Nat) (start stop : Nat) (pieces : List Piece)
    (zBits : BuilderM (Vec (stop - start))) (zDensity : Nat) (rest : List Piece)
    (h : Summands.third z start stop pieces = some (zBits, zDensity, rest)) :
    ChipSpec zBits (fun r F v =>
      piecesTotal F v pieces = (valueOf F v r : Int) * 2 ^ start + piecesTotal F v rest) := by
  cases z with
  | none =>
    simp only [Summands.third, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact (constant_spec (stop - start) 0).mono fun r F v hr => by
      have : valueOf F v r = 0 := by rw [valueOf, hr, number_testBit]; simp
      rw [this]; simp
  | some z =>
    simp only [Summands.third] at h
    cases htake : Summands.take z start stop pieces with
    | none => simp [htake] at h
    | some found =>
      obtain ⟨pz, left⟩ := found
      rw [htake] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact (bits_spec pz (stop - start)).mono fun r F v hr => by
        obtain ⟨htotal, hlo, hhi⟩ := take_total F v z start stop pieces pz left htake
        rw [htotal, hr, Piece.value, hlo, hhi]

/-- A compression step keeps the total, whatever it names. -/
theorem compressAt_spec (s : Summands k) (hk : 0 < k) (x y : Nat) (z : Option Nat)
    (start stop : Nat) : AddsSpec s (s.compressAt x y z start stop) (fun _ _ => 0) := by
  have skip : AddsSpec s (pure s) (fun _ _ => 0) :=
    Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ => ⟨0, by simp⟩
  unfold Summands.compressAt
  cases hx : Summands.take x start stop s.pieces with
  | none => exact skip
  | some found =>
    obtain ⟨px, rest₁⟩ := found
    dsimp only
    cases hy : Summands.take y start stop rest₁ with
    | none => exact skip
    | some found =>
      obtain ⟨py, rest₂⟩ := found
      dsimp only
      cases hz : Summands.third z start stop rest₂ with
      | none => exact skip
      | some found =>
        obtain ⟨zBits, zDensity, rest₃⟩ := found
        dsimp only
        refine Logic.Spec.intro fun st wf _ => ?_
        refine ChipSpec.step (bits_spec px (stop - start)) wf fun xBits st wf => ?_
        refine ChipSpec.step (bits_spec py (stop - start)) wf fun yBits st wf => ?_
        refine ChipSpec.step (third_spec z start stop rest₂ zBits zDensity rest₃ hz) wf
          fun zb st wf => ?_
        refine Logic.last (compress_spec { s with pieces := rest₃ } hk xBits yBits zb start _)
          wf trivial fun r t _ _ hwrap => ⟨hwrap, fun F v _ _ hxBits hyBits hzb hcompress => ?_⟩
        obtain ⟨w, e⟩ := hcompress
        obtain ⟨hx₁, hxlo, hxhi⟩ := take_total F v x start stop s.pieces px rest₁ hx
        obtain ⟨hy₁, hylo, hyhi⟩ := take_total F v y start stop rest₁ py rest₂ hy
        have hxv : (px.value F v : Int) = valueOf F v xBits := by
          rw [hxBits, Piece.value, hxlo, hxhi]
        have hyv : (py.value F v : Int) = valueOf F v yBits := by
          rw [hyBits, Piece.value, hylo, hyhi]
        refine ⟨w, ?_⟩
        rw [e, modulus_congr (rfl : ({ s with pieces := rest₃ } : Summands k).wrap = s.wrap)]
        simp only [Summands.total]
        rw [hx₁, hy₁, hzb, hxv, hyv]
        exact compressAt_algebra _ _ _ _ _ _ _ _

/-! ## Merging pieces into a word -/

/-- A word below `2 ^ start` XORed with bits placed from `start` is their sum. -/
theorem number_xor_placed (f g h : Bits) {start len : Nat} (hfit : start + len ≤ k)
    (hbound : number f k < 2 ^ start)
    (hh : ∀ i < k, h i = (f i ^^ (decide (start ≤ i ∧ i < start + len) && g (i - start)))) :
    number h k = number f k + 2 ^ start * number g len := by
  have hzero := number_high_zero k hbound
  have hsplitH := number_add h start (k - start)
  have hsplitF := number_add f start (k - start)
  rw [show start + (k - start) = k from by omega] at hsplitH hsplitF
  have hlow : number h start = number f start :=
    number_congr start fun i hi => by
      rw [hh i (by omega)]; simp [show ¬ start ≤ i from by omega]
  have hfHigh : number (fun i => f (i + start)) (k - start) = 0 :=
    number_zero _ fun i hi => hzero (i + start) (by omega) (by omega)
  have hsplitTop := number_add (fun i => h (i + start)) len (k - start - len)
  rw [show len + (k - start - len) = k - start from by omega] at hsplitTop
  have hrun : number (fun i => h (i + start)) len = number g len :=
    number_congr len fun i hi => by
      rw [hh (i + start) (by omega), hzero (i + start) (by omega) (by omega)]
      simp [show i + start < start + len from by omega]
  have hpast : number (fun i => h (i + len + start)) (k - start - len) = 0 :=
    number_zero _ fun i hi => by
      rw [hh (i + len + start) (by omega), hzero (i + len + start) (by omega) (by omega)]
      simp [show ¬ i + len + start < start + len from by omega]
  rw [hsplitH, hsplitTop, hlow, hrun, hpast, hsplitF, hfHigh]
  simp

/-- A run placed as a word holds its bits from `start`, and zeros elsewhere. -/
theorem placed_spec {len : Nat} (run : Vec len) (start : Nat) :
    ChipSpec (Summands.placed (k := k) run start) (fun r F v => ∀ i < k,
      F.val v r.expr i = (decide (start ≤ i ∧ i < start + len) && F.val v run.expr (i - start))) := by
  unfold Summands.placed
  by_cases h : start = 0 ∧ len = k
  · rw [ite_eq_left h]
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun F v i hi => by
      simp [h.1, h.2, hi]
  · rw [ite_eq_right h]
    exact (place_spec run start k).mono fun r F v hr i _ => by rw [hr]

/-- Gathering bits into a word keeps the word and the pieces' total, and the wrap and the
constant whatever the witness. -/
theorem gather_spec : ∀ (bits : List (Nat × Nat × Nat)) (s : Summands k) (word : Vec k)
    (cursor : Nat),
    chipLogic.Spec (fun _ => True) (s.gather word cursor bits)
      (fun _ r _ => r.2.wrap = s.wrap ∧ r.2.const = s.const)
      (fun r F v => valueOf F v word < 2 ^ cursor →
        (valueOf F v r.1 : Int) + piecesTotal F v r.2.pieces =
          valueOf F v word + piecesTotal F v s.pieces)
  | [], s, word, cursor => by
    simp only [Summands.gather]
    exact Logic.Spec.intro fun st wf _ => Logic.done wf ⟨rfl, rfl⟩ fun F v _ _ _ => rfl
  | (id, start, stop) :: more, s, word, cursor => by
    simp only [Summands.gather]
    by_cases hcond : cursor ≤ start ∧ start ≤ stop ∧ stop ≤ k
    · rw [ite_eq_left hcond]
      cases htake : Summands.take id start stop s.pieces with
      | none => exact gather_spec more s word cursor
      | some found =>
        obtain ⟨p, rest⟩ := found
        dsimp only
        refine Logic.Spec.intro fun st wf _ => ?_
        refine ChipSpec.step (bits_spec p (stop - start)) wf fun run st wf => ?_
        refine ChipSpec.step (placed_spec run start) wf fun placedRun st wf => ?_
        refine ChipSpec.step (xor_spec word placedRun) wf fun word' st wf => ?_
        refine Logic.last (gather_spec more { s with pieces := rest } word' stop) wf trivial
          fun r t _ _ hkept => ⟨hkept, fun F v _ _ hrun hplaced hword' hrest hbound => ?_⟩
        obtain ⟨htotal, hlo, hhi⟩ := take_total F v id start stop s.pieces p rest htake
        have hsum : valueOf F v word' = valueOf F v word + 2 ^ start * valueOf F v run :=
          number_xor_placed (F.val v word.expr) (F.val v run.expr) (F.val v word'.expr)
            (by omega) (Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) hcond.1))
            fun i hi => by simp only [hword', hplaced i hi]
        have hrunLt : valueOf F v run < 2 ^ (stop - start) := number_lt _ _
        have hnext : valueOf F v word' < 2 ^ stop := by
          have hpow : 2 ^ stop = 2 ^ start * 2 ^ (stop - start) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hword : valueOf F v word < 2 ^ start :=
            Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) hcond.1)
          rw [hsum, hpow]
          calc valueOf F v word + 2 ^ start * valueOf F v run
              < 2 ^ start + 2 ^ start * valueOf F v run := by omega
            _ = 2 ^ start * (valueOf F v run + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            _ ≤ 2 ^ start * 2 ^ (stop - start) := Nat.mul_le_mul_left _ hrunLt
        have hgathered := hrest hnext
        have hvalue : (p.value F v : Int) = valueOf F v run := by
          rw [hrun, Piece.value, hlo, hhi]
        have hsumInt : (valueOf F v word' : Int) = valueOf F v word + 2 ^ start * valueOf F v run := by
          have := congrArg (fun n : Nat => (n : Int)) hsum
          simpa using this
        rw [hgathered, htotal, hvalue, hsumInt]
        generalize (2 : Int) ^ start = c
        grind
    · rw [ite_eq_right hcond]
      exact gather_spec more s word cursor

/-- Merging bits into one piece keeps the total. -/
theorem mergeAt_spec (s : Summands k) (bits : List (Nat × Nat × Nat)) :
    AddsSpec s (s.mergeAt bits) (fun _ _ => 0) := by
  unfold Summands.mergeAt
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (constant_spec k 0) wf fun zero st wf => ?_
  refine Logic.step (gather_spec bits s zero 0) wf trivial fun r st wf _ hkept => ?_
  obtain ⟨word, s'⟩ := r
  refine Logic.done wf hkept.1 fun F v _ _ hzero hgather => ⟨0, ?_⟩
  have hzeroValue : valueOf F v zero = 0 := by rw [valueOf, hzero, number_testBit]; simp
  have hgathered := hgather (by rw [hzeroValue]; exact Nat.one_le_two_pow)
  rw [total_push]
  simp only [Summands.total, hzeroValue] at hgathered ⊢
  rw [hkept.2]
  simp at hgathered ⊢
  omega

/-- A step of a plan keeps the total. -/
theorem step_spec (s : Summands k) (hk : 0 < k) (step : Summands.Step) :
    AddsSpec s (s.step step) (fun _ _ => 0) := by
  cases step with
  | compress x y z start stop => exact compressAt_spec s hk x y z start stop
  | merge bits => exact mergeAt_spec s bits

/-- Steps run over a list add each step's part. -/
theorem foldlM_adds {γ : Type} {f : Summands k → γ → BuilderM (Summands k)}
    {added : γ → BuildState → (Nat → Bits) → Int} (h : ∀ s x, AddsSpec s (f s x) (added x)) :
    ∀ (xs : List γ) (s : Summands k),
      AddsSpec s (xs.foldlM f s) (fun F v => (xs.map fun x => added x F v).sum)
  | [], s => by
    simp only [List.foldlM_nil]
    exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ => ⟨0, by simp⟩
  | x :: xs, s => by
    simp only [List.foldlM_cons]
    refine Logic.Spec.intro fun st wf _ => ?_
    refine Logic.step (h s x) wf trivial fun s' st wf _ hwrap => ?_
    refine Logic.last (foldlM_adds h xs s') wf trivial
      fun r t _ _ hwrap' => ⟨hwrap'.trans hwrap, fun F v _ _ hfirst hrest => ?_⟩
    obtain ⟨w₁, e₁⟩ := hfirst
    obtain ⟨w₂, e₂⟩ := hrest
    refine ⟨w₁ + w₂, ?_⟩
    rw [e₂, e₁, modulus_congr hwrap, Int.mul_add]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A plan keeps the total, whatever its steps. -/
theorem plan_spec (hk : 0 < k) (plan : List Summands.Step) (s : Summands k) :
    AddsSpec s (plan.foldlM Summands.step s) (fun _ _ => 0) := by
  have h := foldlM_adds (f := Summands.step) (added := fun _ _ _ => 0)
    (fun s step => step_spec s hk step) plan s
  refine Logic.mono h (fun _ h => h) (fun _ _ _ h => h) fun r F v hr => ?_
  obtain ⟨w, e⟩ := hr
  refine ⟨w, ?_⟩
  rw [e]
  dsimp only
  rw [sum_map_zero]

/-- Reducing the pieces keeps the total. -/
theorem reduce_spec (hk : 0 < k) : ∀ (fuel mark : Nat) (s : Summands k),
    AddsSpec s (Summands.reduce fuel mark s) (fun _ _ => 0)
  | 0, _, s => by
    simp only [Summands.reduce]
    exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ => ⟨0, by simp⟩
  | fuel + 1, mark, s => by
    simp only [Summands.reduce]
    by_cases hdone : (Summands.planLayer k s.wrap mark s.pieces).isEmpty
    · simp only [hdone, ↓reduceIte]
      exact Logic.Spec.intro fun st wf _ => Logic.done wf rfl fun F v _ _ => ⟨0, by simp⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      refine Logic.Spec.intro fun st wf _ => ?_
      refine Logic.step (plan_spec hk _ s) wf trivial fun s' st wf _ hwrap => ?_
      refine Logic.last (reduce_spec hk fuel s.fresh s') wf trivial
        fun r t _ _ hwrap' => ⟨hwrap'.trans hwrap, fun F v _ _ hlayer hrest => ?_⟩
      obtain ⟨w₁, e₁⟩ := hlayer
      obtain ⟨w₂, e₂⟩ := hrest
      refine ⟨w₁ + w₂, ?_⟩
      rw [e₂, e₁, modulus_congr hwrap, Int.mul_add]
      dsimp only
      omega

/-! ## The final check -/

/-- A row moves the bottom piece of every column into a word, and keeps the total. -/
theorem row_spec (s : Summands k) :
    chipLogic.Spec (fun _ => True) s.row (fun _ r _ => r.2.wrap = s.wrap ∧ r.2.const = s.const)
      (fun r F v =>
        (valueOf F v r.1 : Int) + piecesTotal F v r.2.pieces = piecesTotal F v s.pieces) := by
  unfold Summands.row
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (constant_spec k 0) wf fun zero st wf => ?_
  refine Logic.last (gather_spec _ s zero 0) wf trivial
    fun r t _ _ hkept => ⟨hkept, fun F v _ _ hzero hgather => ?_⟩
  have hzeroValue : valueOf F v zero = 0 := by rw [valueOf, hzero, number_testBit]; simp
  have hgathered := hgather (by rw [hzeroValue]; exact Nat.one_le_two_pow)
  rw [hzeroValue] at hgathered
  simpa using hgathered

/-- The guard's constraint cannot hold, so where the chip holds the condition was met. -/
theorem refuseUnless_spec (ok : Bool) :
    ChipSpec (Summands.refuseUnless ok) (fun _ _ _ => ok = true) := by
  unfold Summands.refuseUnless
  cases ok with
  | true =>
    simp only [↓reduceIte]
    exact Logic.Spec.intro fun s wf _ => ChipSpec.done wf fun _ _ => by simp [Logic.Assuming]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
    refine ChipSpec.step (constant_spec 1 0) wf fun zero s wf => ?_
    refine ChipSpec.last (pushConstraint_spec one one zero) wf fun _ F v hone hzero hrow => ?_
    have := hrow 0 (by decide)
    rw [hone, hzero] at this
    simp at this

/-- The end-around rows make the two words sum to the result, up to a multiple of `2 ^ k - 1`. -/
theorem endAroundRows_spec (x y result : Vec k) :
    ChipSpec (Summands.endAroundRows x y result) (fun _ F v => ∃ round : Nat,
      valueOf F v x + valueOf F v y = valueOf F v result + (2 ^ k - 1) * round) := by
  unfold Summands.endAroundRows
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (xor_spec x y) wf fun xy s wf => ?_
  refine ChipSpec.step (xor_spec xy result) wf fun carries s wf => ?_
  refine ChipSpec.step (rotateRight_spec carries 1) wf fun next s wf => ?_
  refine ChipSpec.step (xor_spec y result) wf fun yResult s wf => ?_
  refine ChipSpec.step (xor_spec x next) wf fun xNext s wf => ?_
  refine ChipSpec.last (pushConstraint_spec xy yResult xNext) wf
    fun _ F v hxy hcarries hnext hyResult hxNext hrows => ?_
  refine number_endAround (F.val v x.expr) (F.val v y.expr) (F.val v result.expr) fun i hi => ?_
  have := hrows i hi
  rw [hxy, hyResult, hxNext, hnext, hcarries, hxy] at this
  exact this

/-- The target's word is the target, up to a multiple of `2 ^ k - 1`. -/
theorem cyclicResult_spec (x y : Vec k) {target : Nat} (ht : target < 2 ^ k) :
    ChipSpec (Summands.cyclicResult x y target) (fun r F v => ∃ multiple : Nat,
      valueOf F v r = target + (2 ^ k - 1) * multiple) := by
  unfold Summands.cyclicResult
  by_cases h0 : target = 0
  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine ChipSpec.step (constant_spec 1 1) wf fun one s wf => ?_
    refine ChipSpec.step (slice_spec x 0 1) wf fun xLow s wf => ?_
    refine ChipSpec.step (xor_spec xLow one) wf fun xNot s wf => ?_
    refine ChipSpec.step (slice_spec y 0 1) wf fun yLow s wf => ?_
    refine ChipSpec.step (xor_spec yLow one) wf fun yNot s wf => ?_
    refine ChipSpec.step (and_spec xNot yNot) wf fun neither s wf => ?_
    refine ChipSpec.step (xor_spec neither one) wf fun either s wf => ?_
    refine ChipSpec.last (broadcast_spec either k) wf fun r F v _ _ _ _ _ _ _ hr => ?_
    refine ⟨if F.val v either.expr 0 then 1 else 0, ?_⟩
    rw [valueOf, hr, number_repeated]
    cases F.val v either.expr 0 <;> simp
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
    refine (constant_spec k target).mono fun r F v h => ⟨0, ?_⟩
    rw [valueOf, h, number_testBit, Nat.mod_eq_of_lt ht]; simp

/-- The final check modulo `2 ^ k`: no carry into column 0, and rows saying the carry into each
column above is what the column below makes it. The two words then sum to the result, up to the
carry that leaves the top. -/
theorem number_dropped (hk : 0 < k) (x y result : Bits)
    (hfirst : (x 0 ^^ y 0 ^^ result 0) = false)
    (rows : ∀ i, i + 1 < k → ((x i ^^ y i) && (y i ^^ result i)) =
      (x i ^^ (x (i + 1) ^^ y (i + 1) ^^ result (i + 1)))) :
    ∃ out : Nat, number x k + number y k = number result k + 2 ^ k * out := by
  let carries : Bits := fun i => x i ^^ y i ^^ result i
  let carry : Bits := fun i => if i < k then carries i else
    ((x (k - 1) && y (k - 1)) || (x (k - 1) && carries (k - 1)) || (y (k - 1) && carries (k - 1)))
  have h := number_ripple x y result carry k
    (fun i hi => by
      show result i = (x i ^^ y i ^^ (if i < k then carries i else _))
      simp only [hi, ↓reduceIte, carries]
      cases x i <;> cases y i <;> cases result i <;> rfl)
    (fun i hi => by
      have hi' : carry i = carries i := by simp [carry, hi]
      rw [hi']
      by_cases hlt : i + 1 < k
      · have hnext : carry (i + 1) = carries (i + 1) := by simp [carry, hlt]
        have hrow := rows i hlt
        rw [hnext]
        show (x (i + 1) ^^ y (i + 1) ^^ result (i + 1)) = _
        revert hrow
        simp only [carries]
        cases x i <;> cases y i <;> cases result i <;>
          cases (x (i + 1) ^^ y (i + 1) ^^ result (i + 1)) <;> simp
      · have hik : i = k - 1 := by omega
        have hnext : carry (i + 1) = ((x (k - 1) && y (k - 1)) || (x (k - 1) && carries (k - 1)) ||
            (y (k - 1) && carries (k - 1))) := by simp [carry, hlt]
        rw [hnext, hik])
  have h0 : carry 0 = false := by
    show (if 0 < k then carries 0 else _) = false
    rw [ite_eq_left hk]; exact hfirst
  rw [h0] at h
  exact ⟨(carry k).toNat, by simpa using h⟩

/-- The final check modulo `2 ^ k + 1`: rows saying the carry into each column is what the column
below makes it, and that into column 0 is the carry out of the top, inverted. -/
theorem number_negacyclic (hk : 0 < k) (x y result : Bits)
    (rows : ∀ i < k, ((x i ^^ y i) && (y i ^^ result i)) =
      (x i ^^ ((x ((i + 1) % k) ^^ y ((i + 1) % k) ^^ result ((i + 1) % k)) ^^ decide (k - 1 = i)))) :
    number x k + number y k + (x 0 ^^ y 0 ^^ result 0).toNat =
      number result k + 2 ^ k * (!(x 0 ^^ y 0 ^^ result 0)).toNat := by
  let carries : Bits := fun i => x i ^^ y i ^^ result i
  let carry : Bits := fun i => if i < k then carries i else !carries 0
  have h := number_ripple x y result carry k
    (fun i hi => by
      show result i = (x i ^^ y i ^^ (if i < k then carries i else _))
      simp only [hi, ↓reduceIte, carries]
      cases x i <;> cases y i <;> cases result i <;> rfl)
    (fun i hi => by
      have hi' : carry i = carries i := by simp [carry, hi]
      have hrow := rows i hi
      rw [hi']
      by_cases hlt : i + 1 < k
      · have hnext : carry (i + 1) = carries (i + 1) := by simp [carry, hlt]
        rw [hnext]
        rw [Nat.mod_eq_of_lt hlt, show decide (k - 1 = i) = false from by simp; omega] at hrow
        show (x (i + 1) ^^ y (i + 1) ^^ result (i + 1)) = _
        revert hrow
        simp only [carries]
        cases x i <;> cases y i <;> cases result i <;>
          cases (x (i + 1) ^^ y (i + 1) ^^ result (i + 1)) <;> simp
      · have hnext : carry (i + 1) = !carries 0 := by simp [carry, hlt]
        rw [hnext]
        rw [show (i + 1) % k = 0 from by rw [show i + 1 = k from by omega]; exact Nat.mod_self k,
          show decide (k - 1 = i) = true from by simp; omega] at hrow
        show (!(x 0 ^^ y 0 ^^ result 0)) = _
        revert hrow
        simp only [carries]
        cases x i <;> cases y i <;> cases result i <;> cases (x 0 ^^ y 0 ^^ result 0) <;> simp)
  have h0 : carry 0 = carries 0 := by simp [carry, hk]
  have hkk : carry k = !carries 0 := by simp [carry]
  rw [h0, hkk] at h
  exact h

/-- The rows modulo `2 ^ k` make the two words sum to the target, up to a multiple of `2 ^ k`. -/
theorem droppedRows_spec (hk : 0 < k) (x y : Vec k) (target : Nat) :
    ChipSpec (Summands.droppedRows x y target) (fun _ F v => ∃ out : Nat,
      valueOf F v x + valueOf F v y = target % 2 ^ k + 2 ^ k * out) := by
  unfold Summands.droppedRows
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (xor_spec x y) wf fun xy st wf => ?_
  refine ChipSpec.step (constant_spec k target) wf fun result st wf => ?_
  refine ChipSpec.step (xor_spec xy result) wf fun carries st wf => ?_
  refine ChipSpec.step (slice_spec carries 0 1) wf fun first st wf => ?_
  refine ChipSpec.step (constant_spec 1 0) wf fun zero st wf => ?_
  refine ChipSpec.step (pushConstraint_spec first first zero) wf fun _ st wf => ?_
  by_cases h1 : 1 < k
  · rw [ite_eq_left h1]
    refine ChipSpec.step (slice_spec xy 0 (k - 1)) wf fun xyLow st wf => ?_
    refine ChipSpec.step (xor_spec y result) wf fun yResult st wf => ?_
    refine ChipSpec.step (slice_spec yResult 0 (k - 1)) wf fun yResultLow st wf => ?_
    refine ChipSpec.step (slice_spec x 0 (k - 1)) wf fun xLow st wf => ?_
    refine ChipSpec.step (slice_spec carries 1 (k - 1)) wf fun carriesHigh st wf => ?_
    refine ChipSpec.step (xor_spec xLow carriesHigh) wf fun xNext st wf => ?_
    refine ChipSpec.last (pushConstraint_spec xyLow yResultLow xNext) wf
      fun _ F v hxy hresult hcarries hfirst hzero hfirstRow hxyLow hyResult hyResultLow hxLow
        hcarriesHigh hxNext hrows => ?_
    have hc0 : (F.val v x.expr 0 ^^ F.val v y.expr 0 ^^ F.val v result.expr 0) = false := by
      have := hfirstRow 0 (by decide)
      rw [hfirst, hzero, hcarries, hxy] at this
      simpa using this
    obtain ⟨out, hout⟩ := number_dropped hk (F.val v x.expr) (F.val v y.expr)
      (F.val v result.expr) hc0 fun i hi => by
        have := hrows i (by omega)
        rw [hxyLow, hyResultLow, hxNext, hxLow, hcarriesHigh, hyResult, hcarries, hxy] at this
        simpa using this
    exact ⟨out, by rw [hout, hresult, number_testBit]⟩
  · rw [ite_eq_right h1]
    refine ChipSpec.done wf fun F v hxy hresult hcarries hfirst hzero hfirstRow => ?_
    have hc0 : (F.val v x.expr 0 ^^ F.val v y.expr 0 ^^ F.val v result.expr 0) = false := by
      have := hfirstRow 0 (by decide)
      rw [hfirst, hzero, hcarries, hxy] at this
      simpa using this
    obtain ⟨out, hout⟩ := number_dropped hk (F.val v x.expr) (F.val v y.expr)
      (F.val v result.expr) hc0 fun i hi => absurd hi (by omega)
    exact ⟨out, by rw [hout, hresult, number_testBit]⟩

/-- The rows modulo `2 ^ k + 1` make the two words sum to the target, up to a multiple of it. -/
theorem negacyclicRows_spec (hk : 0 < k) (x y : Vec k) {target : Nat} (ht : target ≤ 2 ^ k) :
    ChipSpec (Summands.negacyclicRows x y target) (fun _ F v => ∃ m : Int,
      (valueOf F v x : Int) + valueOf F v y = target + (2 ^ k + 1) * m) := by
  unfold Summands.negacyclicRows
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (xor_spec x y) wf fun xy st wf => ?_
  by_cases htop : target = 2 ^ k - 1
  · rw [ite_eq_left htop]
    refine ChipSpec.step (constant_spec k (2 ^ k - 1)) wf fun ones st wf => ?_
    refine ChipSpec.step (xor_spec xy ones) wf fun difference st wf => ?_
    refine ChipSpec.step (constant_spec k 0) wf fun zero st wf => ?_
    refine ChipSpec.last (pushConstraint_spec difference difference zero) wf
      fun _ F v hxy hones hdifference hzero hrows => ⟨0, ?_⟩
    have hy : valueOf F v y =
        number (fun i => F.val v x.expr i ^^ (2 ^ k - 1).testBit i) k :=
      number_congr k fun i hi => by
        have := hrows i hi
        rw [hdifference, hzero, hones, hxy] at this
        revert this
        simp only [Nat.testBit_two_pow_sub_one, hi, decide_true]
        cases F.val v x.expr i <;> cases F.val v y.expr i <;> simp
    have hsum := number_inverted (F.val v x.expr) k
    have hnat : valueOf F v x + valueOf F v y = 2 ^ k - 1 := by
      rw [hy, Nat.add_comm]; exact hsum
    have := congrArg (fun n : Nat => (n : Int)) hnat
    rw [htop]
    simpa [Int.natCast_sub hone] using this
  · rw [ite_eq_right htop]
    refine ChipSpec.step (constant_spec k ((target + 1) % (2 ^ k + 1))) wf fun result st wf => ?_
    refine ChipSpec.step (xor_spec xy result) wf fun carries st wf => ?_
    refine ChipSpec.step (rotateRight_spec carries 1) wf fun turned st wf => ?_
    refine ChipSpec.step (constant_spec k (2 ^ (k - 1))) wf fun top st wf => ?_
    refine ChipSpec.step (xor_spec turned top) wf fun next st wf => ?_
    refine ChipSpec.step (xor_spec y result) wf fun yResult st wf => ?_
    refine ChipSpec.step (xor_spec x next) wf fun xNext st wf => ?_
    refine ChipSpec.last (pushConstraint_spec xy yResult xNext) wf
      fun _ F v hxy hresult hcarries hturned htopBit hnext hyResult hxNext hrows => ?_
    have h := number_negacyclic hk (F.val v x.expr) (F.val v y.expr) (F.val v result.expr)
      fun i hi => by
        have := hrows i hi
        simpa only [hxy, hyResult, hxNext, hnext, hturned, htopBit, hcarries,
          Nat.testBit_two_pow] using this
    have hvalue : valueOf F v result = (target + 1) % (2 ^ k + 1) % 2 ^ k := by
      rw [valueOf, hresult, number_testBit]
    generalize (F.val v x.expr 0 ^^ F.val v y.expr 0 ^^ F.val v result.expr 0) = c at h
    have h' : valueOf F v x + valueOf F v y + c.toNat =
        valueOf F v result + 2 ^ k * (!c).toNat := h
    rw [hvalue] at h'
    have hcast : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
    by_cases hfull : target = 2 ^ k
    · have hrho : (target + 1) % (2 ^ k + 1) % 2 ^ k = 0 := by
        rw [hfull, Nat.mod_self]; exact Nat.zero_mod _
      rw [hrho] at h'
      cases c with
      | true =>
        simp only [Bool.toNat_true, Bool.not_true, Bool.toNat_false, Nat.mul_zero] at h'
        omega
      | false =>
        simp only [Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.mul_one] at h'
        exact ⟨0, by omega⟩
    · have hrho : (target + 1) % (2 ^ k + 1) % 2 ^ k = target + 1 := by
        rw [Nat.mod_eq_of_lt (show target + 1 < 2 ^ k + 1 from by omega),
          Nat.mod_eq_of_lt (show target + 1 < 2 ^ k from by omega)]
      rw [hrho] at h'
      cases c with
      | true =>
        simp only [Bool.toNat_true, Bool.not_true, Bool.toNat_false, Nat.mul_zero] at h'
        exact ⟨0, by omega⟩
      | false =>
        simp only [Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.mul_one] at h'
        exact ⟨1, by omega⟩

/-- The word a cyclic final check holds the sum against, with none claimed. -/
theorem resultWord_none_spec (x y : Vec k) {target : Nat} (ht : target < 2 ^ k) :
    ChipSpec (Summands.resultWord x y target none) (fun r F v => ∃ multiple : Nat,
      valueOf F v r = target + (2 ^ k - 1) * multiple) := by
  simp only [Summands.resultWord]
  exact cyclicResult_spec x y ht

/-- A claimed word is held against the sum only where the constant's target is zero. -/
theorem resultWord_some_spec (x y : Vec k) (target : Nat) (claimed : Vec k) :
    ChipSpec (Summands.resultWord x y target (some claimed)) (fun r _ _ =>
      r = claimed ∧ target = 0) := by
  simp only [Summands.resultWord]
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (refuseUnless_spec _) wf fun _ st wf => ?_
  exact ChipSpec.done wf fun F v h => ⟨rfl, by simpa using h⟩

/-- The constant's target is the constant negated, up to a multiple of a positive modulus. -/
theorem target_spec (const modulus : Int) (hpos : 0 < modulus) :
    (((-const) % modulus).toNat : Int) = -const - modulus * ((-const) / modulus) ∧
      (((-const) % modulus).toNat : Int) < modulus := by
  have hnonneg : 0 ≤ (-const) % modulus := Int.emod_nonneg _ (by omega)
  rw [Int.toNat_of_nonneg hnonneg]
  exact ⟨by rw [Int.emod_def], Int.emod_lt_of_pos _ hpos⟩

/-- The moduli are positive. -/
theorem modulus_pos (s : Summands k) (hk : 0 < k) : 0 < s.modulus := by
  have htwo : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hcast : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  obtain ⟨wrap, pieces, fresh, const⟩ := s
  cases wrap <;> simp only [Summands.modulus] <;> omega

/-- **The final rows' meaning**: the two words and the constant total a multiple of the
modulus. -/
theorem finalRows_spec (s : Summands k) (hk : 0 < k) (x y : Vec k) :
    ChipSpec (s.finalRows x y none) (fun _ F v => ∃ m : Int,
      (valueOf F v x : Int) + valueOf F v y + s.const = s.modulus * m) := by
  obtain ⟨htarget, hlt⟩ := target_spec s.const s.modulus (modulus_pos s hk)
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hcast : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  unfold Summands.finalRows
  generalize ((-s.const) % s.modulus).toNat = target at htarget hlt
  generalize (-s.const) / s.modulus = quotient at htarget
  obtain ⟨wrap, pieces, fresh, const⟩ := s
  cases wrap with
  | dropped =>
    simp only [Summands.modulus] at htarget hlt ⊢
    refine (droppedRows_spec hk x y target).mono fun _ F v h => ?_
    obtain ⟨out, hout⟩ := h
    rw [Nat.mod_eq_of_lt (by omega)] at hout
    have := congrArg (fun n : Nat => (n : Int)) hout
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at this
    exact ⟨out - quotient, by rw [Int.mul_sub]; omega⟩
  | cyclic =>
    simp only [Summands.modulus] at htarget hlt ⊢
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (resultWord_none_spec x y (by omega)) wf fun result st wf => ?_
    refine ChipSpec.last (endAroundRows_spec x y result) wf fun _ F v hresult hrows => ?_
    obtain ⟨multiple, hmultiple⟩ := hresult
    obtain ⟨round, hround⟩ := hrows
    have hr : (valueOf F v x : Int) + valueOf F v y = valueOf F v result + (2 ^ k - 1) * round := by
      have := congrArg (fun n : Nat => (n : Int)) hround
      simpa [Int.natCast_sub hone] using this
    have hm : (valueOf F v result : Int) = target + (2 ^ k - 1) * multiple := by
      have := congrArg (fun n : Nat => (n : Int)) hmultiple
      simpa [Int.natCast_sub hone] using this
    exact ⟨(multiple : Int) + round - quotient, by rw [Int.mul_sub, Int.mul_add]; omega⟩
  | negacyclic =>
    simp only [Summands.modulus] at htarget hlt ⊢
    refine (negacyclicRows_spec hk x y (by omega)).mono fun _ F v h => ?_
    obtain ⟨m, hm⟩ := h
    exact ⟨m - quotient, by rw [Int.mul_sub]; omega⟩

/-- The final rows with a claimed word: the two words total it, up to a multiple of
`2 ^ k - 1`, and the constant is a multiple too. -/
theorem finalRows_claimed_spec (s : Summands k) (hc : s.wrap = .cyclic) (hk : 0 < k)
    (x y claimed : Vec k) :
    ChipSpec (s.finalRows x y (some claimed)) (fun _ F v => ∃ m : Int,
      (valueOf F v x : Int) + valueOf F v y + s.const = valueOf F v claimed + s.modulus * m) := by
  obtain ⟨htarget, -⟩ := target_spec s.const s.modulus (modulus_pos s hk)
  have hone : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmodulus : s.modulus = 2 ^ k - 1 := by simp [Summands.modulus, hc]
  simp only [Summands.finalRows, hc]
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (resultWord_some_spec x y _ claimed) wf fun result st wf => ?_
  refine ChipSpec.last (endAroundRows_spec x y result) wf fun _ F v hresult hrows => ?_
  obtain ⟨rfl, hzero⟩ := hresult
  obtain ⟨round, hround⟩ := hrows
  have hr : (valueOf F v x : Int) + valueOf F v y = valueOf F v result + (2 ^ k - 1) * round := by
    have := congrArg (fun n : Nat => (n : Int)) hround
    simpa [Int.natCast_sub hone] using this
  rw [hzero] at htarget
  rw [hmodulus] at htarget ⊢
  exact ⟨(round : Int) - (-s.const) / (2 ^ k - 1), by rw [Int.mul_sub]; omega⟩

/-- A check's steps before its final rows: where the chip holds, the summands total the two
words left and their constant, up to a multiple of the modulus, and the final rows hold. -/
theorem check_of_final (s : Summands k) (hk : 0 < k) (claimed : Option (Vec k))
    {ψ : Summands k → Vec k → Vec k → BuildState → (Nat → Bits) → Prop}
    (hfinal : ∀ (s' : Summands k) (x y : Vec k), s'.wrap = s.wrap →
      ChipSpec (s'.finalRows x y claimed) (fun _ F v => ψ s' x y F v)) :
    ChipSpec (s.check claimed) (fun _ F v => ∃ (s' : Summands k) (x y : Vec k) (w : Int),
      s'.wrap = s.wrap ∧ ψ s' x y F v ∧
        s.total F v = (valueOf F v x : Int) + valueOf F v y + s'.const - s.modulus * w) := by
  unfold Summands.check
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (reduce_spec hk 64 0 s) wf trivial fun s₁ st wf _ hw₁ => ?_
  refine Logic.step (row_spec s₁) wf trivial fun r₁ st wf _ hr₁ => ?_
  obtain ⟨x, s₂⟩ := r₁
  dsimp only
  refine Logic.step (row_spec s₂) wf trivial fun r₂ st wf _ hr₂ => ?_
  obtain ⟨y, s₃⟩ := r₂
  dsimp only at hr₁ hr₂ ⊢
  refine ChipSpec.step (refuseUnless_spec _) wf fun _ st wf => ?_
  have hwrap : s₃.wrap = s.wrap := hr₂.1.trans (hr₁.1.trans hw₁)
  refine ChipSpec.last (hfinal s₃ x y hwrap) wf
    fun _ F v hreduce hrow₁ hrow₂ hempty hrows => ?_
  obtain ⟨wrapped, hwrapped⟩ := hreduce
  have hnone : piecesTotal F v s₃.pieces = 0 := by
    rw [List.isEmpty_iff.mp hempty]; rfl
  have hconst : s₃.const = s₁.const := hr₂.2.trans hr₁.2
  dsimp only at hwrapped hrow₁ hrow₂
  refine ⟨s₃, x, y, wrapped, hwrap, hrows, ?_⟩
  simp only [Summands.total] at hwrapped ⊢
  rw [hnone] at hrow₂
  rw [hconst]
  omega

/-- **A check's meaning**: where the chip holds, the summands total a multiple of the
modulus. -/
theorem check_spec (s : Summands k) (hk : 0 < k) :
    ChipSpec s.check (fun _ F v => ∃ wrapped : Int, s.total F v = s.modulus * wrapped) := by
  refine (check_of_final s hk none fun s' x y _ => finalRows_spec s' hk x y).mono
    fun _ F v h => ?_
  obtain ⟨s', x, y, w, hwrap, ⟨m, hm⟩, htotal⟩ := h
  rw [modulus_congr hwrap] at hm
  exact ⟨m - w, by rw [htotal, hm, Int.mul_sub]⟩

/-- **A check against a claimed word**: where the chip holds, the summands total the word, up to
a multiple of `2 ^ k - 1`. -/
theorem check_claimed_spec (s : Summands k) (hc : s.wrap = .cyclic) (hk : 0 < k)
    (claimed : Vec k) :
    ChipSpec (s.check (some claimed)) (fun _ F v => ∃ wrapped : Int,
      s.total F v = valueOf F v claimed + (2 ^ k - 1) * wrapped) := by
  have hmodulus : s.modulus = 2 ^ k - 1 := by simp [Summands.modulus, hc]
  refine (check_of_final s hk (some claimed) fun s' x y hwrap =>
    finalRows_claimed_spec s' (hwrap.trans hc) hk x y claimed).mono fun _ F v h => ?_
  obtain ⟨s', x, y, w, hwrap, ⟨m, hm⟩, htotal⟩ := h
  rw [modulus_congr hwrap] at hm
  rw [hmodulus] at hm htotal
  exact ⟨m - w, by rw [htotal, hm, Int.mul_sub]; omega⟩

/-! ## The congruence modulo `2 ^ k - 1` -/

/-- A product digit adds `2 ^ shift` times `a`, inverted if the bit of `b` is 1. -/
theorem productDigit_spec (s : Summands k) (hk : 0 < k) {wa : Nat} (a : Vec wa) {w : Nat}
    (b : Vec w) (i shift : Nat) :
    AddsSpec s (s.productDigit a b i shift) (fun F v =>
      2 ^ shift *
        (if F.val v b.expr i then 2 ^ wa - 1 - (valueOf F v a : Int) else valueOf F v a)) := by
  unfold Summands.productDigit
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (slice_spec b i 1) wf fun bit st wf => ?_
  refine ChipSpec.step (broadcast_spec bit wa) wf fun spread st wf => ?_
  refine ChipSpec.step (xor_spec a spread) wf fun digit st wf => ?_
  refine Logic.last (add_spec s hk digit shift false) wf trivial
    fun r t _ _ hwrap => ⟨hwrap, fun F v _ _ hbit hspread hdigit hadd => ?_⟩
  obtain ⟨wrapped, hw⟩ := hadd
  refine ⟨wrapped, ?_⟩
  have hbits : F.val v digit.expr = fun j => F.val v a.expr j ^^ F.val v b.expr i := by
    rw [hdigit, hspread, hbit]; simp
  have hvalue : (valueOf F v digit : Int) =
      if F.val v b.expr i then 2 ^ wa - 1 - (valueOf F v a : Int) else valueOf F v a := by
    rw [valueOf, hbits]; exact number_flipped _ _ _
  rw [hw]
  simp only [hvalue, Bool.false_eq_true, ↓reduceIte, Int.one_mul]

/-- What signed digits come to. -/
def digitsValue (digits : List (Nat × Bool)) : Int :=
  (digits.map fun digit => (if digit.2 then -1 else 1) * (2 : Int) ^ digit.1).sum

/-- The product digits' parts, at shifts `c + i` for `i < n`, total `2 ^ c` times
`a (2 ^ n - 1) + (2 ^ w - 1 - 2 a) b`, for `a` of `w` bits and `b` the low `n` bits. -/
theorem productDigits_sum (a : Int) (b : Bits) (w c : Nat) (shift : Nat → Nat)
    (hshift : ∀ i, shift i = c + i) : ∀ n : Nat,
    ((List.range n).map fun i =>
        (2 : Int) ^ shift i * (if b i then 2 ^ w - 1 - a else a)).sum =
      2 ^ c * (a * (2 ^ n - 1) + (2 ^ w - 1 - 2 * a) * (number b n : Int))
  | 0 => by simp [number]
  | n + 1 => by
    have ih := productDigits_sum a b w c shift hshift n
    rw [List.range_succ, List.map_append, List.sum_append, ih, number]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hshift, Int.pow_add,
      Int.pow_succ]
    cases b n <;> simp <;> grind

/-- Signed copies of a word total the digits' value times it. -/
theorem digits_sum (value : Int) : ∀ digits : List (Nat × Bool),
    (digits.map fun digit => (if digit.2 then -1 else 1) * ((2 : Int) ^ digit.1 * value)).sum =
      digitsValue digits * value
  | [] => by simp [digitsValue]
  | digit :: rest => by
    have ih := digits_sum value rest
    simp only [digitsValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.add_mul, Int.mul_assoc]

/-- Signed copies of a word at one more column total twice the digits' value times it. -/
theorem digits_sum_doubled (value : Int) : ∀ digits : List (Nat × Bool),
    (digits.map fun digit =>
      (if digit.2 then -1 else 1) * ((2 : Int) ^ (digit.1 + 1) * value)).sum =
      2 * (digitsValue digits * value)
  | [] => by simp [digitsValue]
  | digit :: rest => by
    have ih := digits_sum_doubled value rest
    simp only [digitsValue, List.map_cons, List.sum_cons, Int.pow_succ] at ih ⊢
    rw [ih]
    grind

-- Nothing below computes the modulus's digits: they stay a name.
attribute [local irreducible] shortDigits in
/-- **The cyclic check**: where the chip holds, `a * b = p * q + r` modulo `2 ^ k - 1`, given
that the signed digits the check takes for `p` come to `p` modulo `2 ^ k - 1`, which is a
computation for each width. -/
theorem cyclicCheck_spec {p : Nat} (hk : 0 < k)
    (hdigits : (digitsValue (shortDigits p (2 ^ k - 1)) - p) % (2 ^ k - 1) = 0)
    (a b q r : Vec k) :
    ChipSpec (cyclicCheck p a b q r) (fun _ F v => ∃ wrapped : Int,
      (valueOf F v a : Int) * valueOf F v b =
        p * valueOf F v q + valueOf F v r + (2 ^ k - 1) * wrapped) := by
  unfold cyclicCheck
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (foldlM_adds (fun s i => productDigit_spec s hk a b i (i + k - 1))
    (List.range k) _) wf trivial fun s₁ st wf _ h₁ => ?_
  refine Logic.step (foldlM_adds (f := fun s (shift, negative) => s.add q shift negative)
    (added := fun (shift, negative) F v =>
      (if negative then -1 else 1) * (2 ^ shift * (valueOf F v q : Int)))
    (fun s (shift, negative) => add_spec s hk q shift negative)
    (shortDigits p (2 ^ k - 1)) s₁) wf trivial fun s₂ st wf _ h₂ => ?_
  refine Logic.step (add_spec s₂ hk r 0 false) wf trivial fun s₃ st wf _ h₃ => ?_
  have hcyclic₁ : s₁.wrap = .cyclic := h₁
  have hcyclic₂ : s₂.wrap = .cyclic := h₂.trans hcyclic₁
  have hcyclic₃ : s₃.wrap = .cyclic := h₃.trans hcyclic₂
  have hm₁ : s₁.modulus = 2 ^ k - 1 := by simp [Summands.modulus, hcyclic₁]
  have hm₂ : s₂.modulus = 2 ^ k - 1 := by simp [Summands.modulus, hcyclic₂]
  have hm₃ : s₃.modulus = 2 ^ k - 1 := by simp [Summands.modulus, hcyclic₃]
  refine ChipSpec.last (check_spec s₃ hk) wf
    fun _ F v hproduct hquotient hremainder hcheck => ?_
  rw [hm₃] at hcheck
  obtain ⟨w₁, e₁⟩ := hproduct
  obtain ⟨w₂, e₂⟩ := hquotient
  obtain ⟨w₃, e₃⟩ := hremainder
  obtain ⟨w, e⟩ := hcheck
  have hsum := productDigits_sum (valueOf F v a : Int) (F.val v b.expr) k (k - 1)
    (fun i => i + k - 1) (fun i => by omega) k
  have hq : ((shortDigits p (2 ^ k - 1)).map fun (digit : Nat × Bool) =>
      (match digit with
        | (shift, negative) => fun F v =>
          (if negative then -1 else 1) * (2 ^ shift * (valueOf F v q : Int))) F v).sum =
      digitsValue (shortDigits p (2 ^ k - 1)) * valueOf F v q :=
    digits_sum (valueOf F v q : Int) (shortDigits p (2 ^ k - 1))
  have hp : digitsValue (shortDigits p (2 ^ k - 1)) =
      p + (2 ^ k - 1) * ((digitsValue (shortDigits p (2 ^ k - 1)) - p) / (2 ^ k - 1)) := by
    have := Int.emod_def (digitsValue (shortDigits p (2 ^ k - 1)) - p) (2 ^ k - 1)
    omega
  have hhalf : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hstart : ({ wrap := .cyclic } : Summands k).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  have hm₀ : ({ wrap := .cyclic } : Summands k).modulus = 2 ^ k - 1 := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.one_mul] at e₁ e₂ e₃
  rw [hstart, hsum, hm₀] at e₁
  rw [hq, hm₁] at e₂
  rw [hm₂] at e₃
  generalize digitsValue (shortDigits p (2 ^ k - 1)) = digits at hp e₂
  generalize (digits - (p : Int)) / (2 ^ k - 1) = m at hp
  refine ⟨2 ^ (k - 1) * ((valueOf F v a : Int) + valueOf F v b) -
    (valueOf F v a : Int) * valueOf F v b + m * valueOf F v q + w₁ + w₂ + w₃ - w, ?_⟩
  show (valueOf F v a : Int) * (number (F.val v b.expr) k : Int) = _
  grind

/-! ## The congruence modulo `2 ^ (k - 1)` -/

/-- The end of `lowCheck_spec`, as algebra: the summands' total is twice `p q + r - a b`, up to
a multiple of `2 H`. -/
theorem lowCheck_algebra {a b q r p H digits m total₁ total₂ total₃ total₄ total₅ w₁ w₂ w₃ w₄ w₅
    w : Int} (e₁ : total₁ = 0 + 1 * (a * (2 * H - 1) + (2 * H - 1 - 2 * a) * b) + 2 * H * w₁)
    (e₂ : total₂ = total₁ + a + 2 * H * w₂) (e₃ : total₃ = total₂ + b + 2 * H * w₃)
    (e₄ : total₄ = total₃ + 2 * (digits * q) + 2 * H * w₄)
    (e₅ : total₅ = total₄ + 2 * r + 2 * H * w₅) (e : total₅ = 2 * H * w)
    (hp : digits = p + 2 * H * m) :
    a * b = p * q + r + H * (a + b + 2 * (m * q) + w₁ + w₂ + w₃ + w₄ + w₅ - w) := by
  subst hp e₁ e₂ e₃ e₄ e₅
  grind

-- Nothing below computes the modulus's digits: they stay a name.
attribute [local irreducible] shortDigits in
/-- **The low check**: where the chip holds, `a * b = p * q + r` modulo `2 ^ (k - 1)`, given
that the signed digits the check takes for `p` come to `p` modulo `2 ^ k`. -/
theorem lowCheck_spec {p : Nat} (hk : 0 < k)
    (hdigits : (digitsValue (shortDigits p (2 ^ k)) - p) % 2 ^ k = 0)
    (a b q r : Vec k) :
    ChipSpec (lowCheck p a b q r) (fun _ F v => ∃ wrapped : Int,
      (valueOf F v a : Int) * valueOf F v b =
        p * valueOf F v q + valueOf F v r + 2 ^ (k - 1) * wrapped) := by
  unfold lowCheck
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (foldlM_adds (fun s i => productDigit_spec s hk a b i i)
    (List.range k) _) wf trivial fun s₁ st wf _ h₁ => ?_
  refine Logic.step (add_spec s₁ hk a 0 false) wf trivial fun s₂ st wf _ h₂ => ?_
  refine Logic.step (add_spec s₂ hk b 0 false) wf trivial fun s₃ st wf _ h₃ => ?_
  refine Logic.step (foldlM_adds (f := fun s (shift, negative) => s.add q (shift + 1) negative)
    (added := fun (shift, negative) F v =>
      (if negative then -1 else 1) * (2 ^ (shift + 1) * (valueOf F v q : Int)))
    (fun s (shift, negative) => add_spec s hk q (shift + 1) negative)
    (shortDigits p (2 ^ k)) s₃) wf trivial fun s₄ st wf _ h₄ => ?_
  refine Logic.step (add_spec s₄ hk r 1 false) wf trivial fun s₅ st wf _ h₅ => ?_
  have hd₁ : s₁.wrap = .dropped := h₁
  have hd₂ : s₂.wrap = .dropped := h₂.trans hd₁
  have hd₃ : s₃.wrap = .dropped := h₃.trans hd₂
  have hd₄ : s₄.wrap = .dropped := h₄.trans hd₃
  have hd₅ : s₅.wrap = .dropped := h₅.trans hd₄
  have hhalf : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hm : ∀ s : Summands k, s.wrap = .dropped → s.modulus = 2 * 2 ^ (k - 1) := by
    intro s hs; simp [Summands.modulus, hs, hhalf]
  refine ChipSpec.last (check_spec s₅ hk) wf
    fun _ F v hproduct ha hb hquotient hremainder hcheck => ?_
  obtain ⟨w₁, e₁⟩ := hproduct
  obtain ⟨w₂, e₂⟩ := ha
  obtain ⟨w₃, e₃⟩ := hb
  obtain ⟨w₄, e₄⟩ := hquotient
  obtain ⟨w₅, e₅⟩ := hremainder
  obtain ⟨w, e⟩ := hcheck
  have hsum := productDigits_sum (valueOf F v a : Int) (F.val v b.expr) k 0 (fun i => i)
    (fun i => by omega) k
  have hq : ((shortDigits p (2 ^ k)).map fun (digit : Nat × Bool) =>
      match digit with
      | (shift, negative) =>
        (if negative then (-1 : Int) else 1) * (2 ^ (shift + 1) * (valueOf F v q : Int))).sum =
      2 * (digitsValue (shortDigits p (2 ^ k)) * valueOf F v q) :=
    digits_sum_doubled (valueOf F v q : Int) (shortDigits p (2 ^ k))
  dsimp only at e₄
  have hp : digitsValue (shortDigits p (2 ^ k)) =
      p + 2 ^ k * ((digitsValue (shortDigits p (2 ^ k)) - p) / 2 ^ k) := by
    have := Int.emod_def (digitsValue (shortDigits p (2 ^ k)) - p) (2 ^ k)
    omega
  have hstart : ({ wrap := .dropped } : Summands k).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.pow_succ, Int.one_mul] at e₁ e₂ e₃ e₅
  rw [hstart, hsum, hm _ rfl] at e₁
  rw [hm _ hd₁] at e₂
  rw [hm _ hd₂] at e₃
  rw [hq, hm _ hd₃] at e₄
  rw [hm _ hd₄] at e₅
  rw [hm _ hd₅] at e
  rw [hhalf] at hp e₁
  generalize digitsValue (shortDigits p (2 ^ k)) = digits at hp e₄
  generalize (digits - (p : Int)) / (2 * 2 ^ (k - 1)) = m at hp
  exact ⟨_, lowCheck_algebra e₁ e₂ e₃ e₄ e₅ e hp⟩

/-! ## The congruence modulo `2 ^ k + 1` -/

theorem addResidue_algebra (total sign S K low top modulus w₁ w₂ : Int) :
    total + sign * (S * low) + modulus * w₁ + sign * (S * K * top) + modulus * w₂ =
      total + sign * (S * (low + K * top)) + modulus * (w₁ + w₂) := by
  grind

/-- Adding a residue adds plus or minus `2 ^ shift` times it. -/
theorem addResidue_spec (s : Summands k) (hk : 0 < k) (low : Vec k) (top : Vec 1) (shift : Nat)
    (negative : Bool) :
    AddsSpec s (s.addResidue low top shift negative) (fun F v =>
      (if negative then -1 else 1) *
        (2 ^ shift * ((valueOf F v low : Int) + 2 ^ k * valueOf F v top))) := by
  unfold Summands.addResidue
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (add_spec s hk low shift negative) wf trivial fun s' st wf _ hwrap => ?_
  refine Logic.last (add_spec s' hk top (shift + k) negative) wf trivial
    fun r t _ _ hwrap' => ⟨hwrap'.trans hwrap, fun F v _ _ hlow htop => ?_⟩
  obtain ⟨w₁, e₁⟩ := hlow
  obtain ⟨w₂, e₂⟩ := htop
  refine ⟨w₁ + w₂, ?_⟩
  rw [e₂, e₁, modulus_congr hwrap, Int.pow_add]
  exact addResidue_algebra _ _ _ _ _ _ _ _ _

/-- A word with one bit XORed into every column, as the word and the bit. -/
theorem flipped_eq (c : Bool) (K x : Int) :
    (if c = true then K - 1 - x else x) = x + (c.toNat : Int) * (K - 1 - 2 * x) := by
  cases c <;> simp <;> omega

/-- The end of `negacyclicCheck_spec`, as algebra, with `H = 2 ^ (k - 1)` and `K = 2 ^ k`: the
summands total `p q + r - a b` up to a multiple of `K + 1`, for `a = A + K al` and
`b = B + K be`. -/
theorem negacyclic_algebra {A B al be Q R p H K digits m t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂
    w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ w₁₁ w₁₂ w : Int} (hK : K = 2 * H)
    (e₁ : t₁ = 0 + H * K * (A * (K - 1) + (K - 1 - 2 * A) * B) + (K + 1) * w₁)
    (e₂ : t₂ = t₁ + A + (K + 1) * w₂)
    (e₃ : t₃ = t₂ + B + (K + 1) * w₃)
    (e₄ : t₄ = t₃ + H * (B + al * (K - 1 - 2 * B)) + (K + 1) * w₄)
    (e₅ : t₅ = t₄ + -1 * (H * B) + (K + 1) * w₅)
    (e₆ : t₆ = t₅ + -1 * al + (K + 1) * w₆)
    (e₇ : t₇ = t₆ + H * (A + be * (K - 1 - 2 * A)) + (K + 1) * w₇)
    (e₈ : t₈ = t₇ + -1 * (H * A) + (K + 1) * w₈)
    (e₉ : t₉ = t₈ + -1 * be + (K + 1) * w₉)
    (e₁₀ : t₁₀ = t₉ + -1 * (al * be) + (K + 1) * w₁₀)
    (e₁₁ : t₁₁ = t₁₀ + digits * Q + (K + 1) * w₁₁)
    (e₁₂ : t₁₂ = t₁₁ + R + (K + 1) * w₁₂)
    (e : t₁₂ = (K + 1) * w) (hp : digits = p + (K + 1) * m) :
    (A + K * al) * (B + K * be) = p * Q + R + (K + 1) *
      (-2 * A * B * H + A * B + 2 * A * H ^ 2 - 2 * A * H + A + 2 * B * H ^ 2 - 2 * B * H + B +
        2 * H * al * be + H * al + H * be - al * be - al - be + m * Q +
        w₁ + w₂ + w₃ + w₄ + w₅ + w₆ + w₇ + w₈ + w₉ + w₁₀ + w₁₁ + w₁₂ - w) := by
  subst hK hp e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂
  grind

-- Nothing below computes the modulus's digits: they stay a name.
attribute [local irreducible] shortDigits in
/-- **The negacyclic check**: where the chip holds, `a * b = p * q + r` modulo `2 ^ k + 1`, for
residues of `k + 1` bits, given that the signed digits the check takes for `p` come to `p`
modulo `2 ^ k + 1`. -/
theorem negacyclicCheck_spec {p : Nat} (hk : 0 < k)
    (hdigits : (digitsValue (shortDigits p (2 ^ k + 1)) - p) % (2 ^ k + 1) = 0)
    (a b q r : Vec (k + 1)) :
    ChipSpec (negacyclicCheck p a b q r) (fun _ F v => ∃ wrapped : Int,
      (valueOf F v a : Int) * valueOf F v b =
        p * valueOf F v q + valueOf F v r + (2 ^ k + 1) * wrapped) := by
  unfold negacyclicCheck
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (slice_spec a 0 k) wf fun a' st wf => ?_
  refine ChipSpec.step (slice_spec b 0 k) wf fun b' st wf => ?_
  refine ChipSpec.step (slice_spec q 0 k) wf fun q' st wf => ?_
  refine ChipSpec.step (slice_spec r 0 k) wf fun r' st wf => ?_
  refine ChipSpec.step (slice_spec a k 1) wf fun aTop st wf => ?_
  refine ChipSpec.step (slice_spec b k 1) wf fun bTop st wf => ?_
  refine ChipSpec.step (slice_spec q k 1) wf fun qTop st wf => ?_
  refine ChipSpec.step (slice_spec r k 1) wf fun rTop st wf => ?_
  refine Logic.step (foldlM_adds (fun s i => productDigit_spec s hk a' b i (2 * k - 1 + i))
    (List.range k) _) wf trivial fun s₁ st wf _ h₁ => ?_
  refine Logic.step (add_spec s₁ hk a' 0 false) wf trivial fun s₂ st wf _ h₂ => ?_
  refine Logic.step (add_spec s₂ hk b' 0 false) wf trivial fun s₃ st wf _ h₃ => ?_
  refine Logic.step (productDigit_spec s₃ hk b' aTop 0 (k - 1)) wf trivial fun s₄ st wf _ h₄ => ?_
  refine Logic.step (add_spec s₄ hk b' (k - 1) true) wf trivial fun s₅ st wf _ h₅ => ?_
  refine Logic.step (add_spec s₅ hk aTop 0 true) wf trivial fun s₆ st wf _ h₆ => ?_
  refine Logic.step (productDigit_spec s₆ hk a' bTop 0 (k - 1)) wf trivial fun s₇ st wf _ h₇ => ?_
  refine Logic.step (add_spec s₇ hk a' (k - 1) true) wf trivial fun s₈ st wf _ h₈ => ?_
  refine Logic.step (add_spec s₈ hk bTop 0 true) wf trivial fun s₉ st wf _ h₉ => ?_
  refine ChipSpec.step (and_spec aTop bTop) wf fun both st wf => ?_
  refine Logic.step (add_spec s₉ hk both 0 true) wf trivial fun s₁₀ st wf _ h₁₀ => ?_
  refine Logic.step (foldlM_adds
    (f := fun s (shift, negative) => s.addResidue q' qTop shift negative)
    (added := fun (shift, negative) F v => (if negative then -1 else 1) *
      (2 ^ shift * ((valueOf F v q' : Int) + 2 ^ k * valueOf F v qTop)))
    (fun s (shift, negative) => addResidue_spec s hk q' qTop shift negative)
    (shortDigits p (2 ^ k + 1)) s₁₀) wf trivial fun s₁₁ st wf _ h₁₁ => ?_
  refine Logic.step (addResidue_spec s₁₁ hk r' rTop 0 false) wf trivial fun s₁₂ st wf _ h₁₂ => ?_
  have hn₁ : s₁.wrap = .negacyclic := h₁
  have hn₂ : s₂.wrap = .negacyclic := h₂.trans hn₁
  have hn₃ : s₃.wrap = .negacyclic := h₃.trans hn₂
  have hn₄ : s₄.wrap = .negacyclic := h₄.trans hn₃
  have hn₅ : s₅.wrap = .negacyclic := h₅.trans hn₄
  have hn₆ : s₆.wrap = .negacyclic := h₆.trans hn₅
  have hn₇ : s₇.wrap = .negacyclic := h₇.trans hn₆
  have hn₈ : s₈.wrap = .negacyclic := h₈.trans hn₇
  have hn₉ : s₉.wrap = .negacyclic := h₉.trans hn₈
  have hn₁₀ : s₁₀.wrap = .negacyclic := h₁₀.trans hn₉
  have hn₁₁ : s₁₁.wrap = .negacyclic := h₁₁.trans hn₁₀
  have hn₁₂ : s₁₂.wrap = .negacyclic := h₁₂.trans hn₁₁
  have hm : ∀ s : Summands k, s.wrap = .negacyclic → s.modulus = 2 ^ k + 1 := by
    intro s hs; simp [Summands.modulus, hs]
  refine ChipSpec.last (check_spec s₁₂ hk) wf
    fun _ F v ha' hb' hq' hr' haTop hbTop hqTop hrTop e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ hboth e₁₀ e₁₁
      e₁₂ e => ?_
  obtain ⟨w₁, e₁⟩ := e₁
  obtain ⟨w₂, e₂⟩ := e₂
  obtain ⟨w₃, e₃⟩ := e₃
  obtain ⟨w₄, e₄⟩ := e₄
  obtain ⟨w₅, e₅⟩ := e₅
  obtain ⟨w₆, e₆⟩ := e₆
  obtain ⟨w₇, e₇⟩ := e₇
  obtain ⟨w₈, e₈⟩ := e₈
  obtain ⟨w₉, e₉⟩ := e₉
  obtain ⟨w₁₀, e₁₀⟩ := e₁₀
  obtain ⟨w₁₁, e₁₁⟩ := e₁₁
  obtain ⟨w₁₂, e₁₂⟩ := e₁₂
  obtain ⟨w, e⟩ := e
  -- The values: each residue is its low bits and its top bit.
  have split : ∀ (x x' : Vec (k + 1)) (low : Vec k) (top : Vec 1), x' = x →
      (F.val v low.expr = fun i => F.val v x.expr (i + 0)) →
      (F.val v top.expr = fun i => F.val v x.expr (i + k)) →
      valueOf F v low = number (F.val v x.expr) k ∧
        (valueOf F v top : Int) = ((F.val v x.expr k).toNat : Int) ∧
        (valueOf F v x : Int) = (valueOf F v low : Int) + 2 ^ k * (valueOf F v top : Int) := by
    intro x x' low top _ hlow htop
    have h₁ : valueOf F v low = number (F.val v x.expr) k := by rw [valueOf, hlow]; rfl
    have h₂ : valueOf F v top = (F.val v x.expr k).toNat := by
      rw [valueOf, htop]; simp [number]
    refine ⟨h₁, by rw [h₂], ?_⟩
    rw [h₁, h₂]
    show ((number (F.val v x.expr) k + (F.val v x.expr k).toNat * 2 ^ k : Nat) : Int) = _
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
    rw [Int.mul_comm]
  obtain ⟨haLow, haTopValue, haValue⟩ := split a a a' aTop rfl ha' haTop
  obtain ⟨hbLow, hbTopValue, hbValue⟩ := split b b b' bTop rfl hb' hbTop
  obtain ⟨-, -, hqValue⟩ := split q q q' qTop rfl hq' hqTop
  obtain ⟨-, -, hrValue⟩ := split r r r' rTop rfl hr' hrTop
  have hsum := productDigits_sum (valueOf F v a' : Int) (F.val v b.expr) k (2 * k - 1)
    (fun i => 2 * k - 1 + i) (fun i => rfl) k
  have hq : ((shortDigits p (2 ^ k + 1)).map fun (digit : Nat × Bool) =>
      match digit with
      | (shift, negative) => (if negative then (-1 : Int) else 1) *
        (2 ^ shift * ((valueOf F v q' : Int) + 2 ^ k * valueOf F v qTop))).sum =
      digitsValue (shortDigits p (2 ^ k + 1)) *
        ((valueOf F v q' : Int) + 2 ^ k * valueOf F v qTop) :=
    digits_sum _ (shortDigits p (2 ^ k + 1))
  have hp : digitsValue (shortDigits p (2 ^ k + 1)) =
      p + (2 ^ k + 1) *
        ((digitsValue (shortDigits p (2 ^ k + 1)) - p) / (2 ^ k + 1)) := by
    have := Int.emod_def (digitsValue (shortDigits p (2 ^ k + 1)) - p) (2 ^ k + 1)
    omega
  have hhalf : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hdouble : (2 : Int) ^ (2 * k - 1) = 2 ^ (k - 1) * 2 ^ k := by
    rw [← Int.pow_add]; congr 1; omega
  have hstart : ({ wrap := .negacyclic } : Summands k).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  have hbothValue : (valueOf F v both : Int) =
      ((F.val v a.expr k).toNat : Int) * ((F.val v b.expr k).toNat : Int) := by
    have : valueOf F v both = ((F.val v a.expr k) && (F.val v b.expr k)).toNat := by
      rw [valueOf]; simp [number, hboth 0 (by decide), haTop, hbTop]
    rw [this]
    cases F.val v a.expr k <;> cases F.val v b.expr k <;> rfl
  dsimp only at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂
  simp only [Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.one_mul, haTop, hbTop,
    Nat.zero_add] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₂
  rw [hstart, hsum, hm _ rfl, ← hbLow, hdouble] at e₁
  rw [hm _ hn₁] at e₂
  rw [hm _ hn₂] at e₃
  rw [hm _ hn₃, flipped_eq, haTopValue.symm] at e₄
  rw [hm _ hn₄] at e₅
  rw [hm _ hn₅] at e₆
  rw [hm _ hn₆, flipped_eq, hbTopValue.symm] at e₇
  rw [hm _ hn₇] at e₈
  rw [hm _ hn₈] at e₉
  rw [hm _ hn₉, hbothValue, haTopValue.symm, hbTopValue.symm] at e₁₀
  rw [hq, hm _ hn₁₀, ← hqValue] at e₁₁
  rw [hm _ hn₁₁, ← hrValue] at e₁₂
  rw [hm _ hn₁₂] at e
  rw [haValue, hbValue]
  generalize digitsValue (shortDigits p (2 ^ k + 1)) = digits at hp e₁₁
  generalize (digits - (p : Int)) / (2 ^ k + 1) = m at hp
  exact ⟨_, negacyclic_algebra hhalf e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e hp⟩

/-! ## Residues -/

/-- Bit `i` of a value, from the limb that holds its bits from `offset`: the limb's bit if `i` is
one of them. -/
def limbBit (F : BuildState) (v : Nat → Bits) {w : Nat} (limb : Vec w) (offset i : Nat) : Bool :=
  decide (offset ≤ i ∧ i < offset + w) && F.val v limb.expr (i - offset)

/-- The bits of a value in limbs. -/
def Limbs.bits (x : Limbs) (F : BuildState) (v : Nat → Bits) : Bits := fun i =>
  limbBit F v x.limb0 0 i ^^ limbBit F v x.limb1 64 i ^^ limbBit F v x.limb2 128 i ^^
    limbBit F v x.limb3 192 i

/-- The number a value in limbs holds. -/
def Limbs.value (x : Limbs) (F : BuildState) (v : Nat → Bits) : Nat := number (x.bits F v) 255

/-- The bits of a word that may be missing. -/
def bitOf (F : BuildState) (v : Nat → Bits) {w : Nat} : Option (Vec w) → Nat → Bool
  | none, _ => false
  | some r, i => F.val v r.expr i

/-- A limb's part of a chunk holds the limb's bits that lie in the chunk. -/
theorem limbInChunk_spec {w : Nat} (limb : Vec w) (offset start width : Nat) :
    ChipSpec (limbInChunk limb offset start width) (fun r F v =>
      ∀ i < width, bitOf F v r i = limbBit F v limb offset (start + i)) := by
  unfold limbInChunk
  dsimp only
  by_cases hlt : max offset start < min (offset + w) (start + width)
  · rw [ite_eq_left hlt]
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (part_spec limb _ _) wf fun bits st wf => ?_
    by_cases hfull : min (offset + w) (start + width) - max offset start = width
    · rw [ite_eq_left hfull]
      refine ChipSpec.done wf fun F v hbits i hi => ?_
      have hin : offset ≤ start + i ∧ start + i < offset + w := by omega
      simp only [bitOf, limbBit, hbits, hin, and_self, decide_true, Bool.true_and]
      congr 1; omega
    · rw [ite_eq_right hfull]
      refine ChipSpec.step (place_spec bits _ width) wf fun placedBits st wf => ?_
      refine ChipSpec.done wf fun F v hbits hplaced i hi => ?_
      simp only [bitOf, limbBit, hplaced, hbits]
      by_cases hin : offset ≤ start + i ∧ start + i < offset + w
      · have hrun : max offset start - start ≤ i ∧ i < max offset start - start +
            (min (offset + w) (start + width) - max offset start) := by omega
        simp only [hin, hrun, and_self, decide_true, Bool.true_and]
        congr 1; omega
      · have hrun : ¬(max offset start - start ≤ i ∧ i < max offset start - start +
            (min (offset + w) (start + width) - max offset start)) := by omega
        simp only [hin, hrun, decide_false, Bool.false_and]
  · rw [ite_eq_right hlt]
    refine Logic.Spec.intro fun st wf _ => ChipSpec.done wf fun F v i hi => ?_
    have hout : ¬(offset ≤ start + i ∧ start + i < offset + w) := by omega
    simp [bitOf, limbBit, hout]

/-- Two words merged hold the bits of both. -/
theorem merged_spec {w : Nat} (a b : Option (Vec w)) :
    ChipSpec (merged a b) (fun r F v => ∀ i, bitOf F v r i = (bitOf F v a i ^^ bitOf F v b i)) := by
  cases a with
  | none =>
    simp only [merged]
    exact Logic.Spec.intro fun st wf _ => ChipSpec.done wf fun F v i => by simp [bitOf]
  | some x =>
    cases b with
    | none =>
      simp only [merged]
      exact Logic.Spec.intro fun st wf _ => ChipSpec.done wf fun F v i => by simp [bitOf]
    | some y =>
      simp only [merged]
      refine Logic.Spec.intro fun st wf _ => ?_
      refine ChipSpec.step (xor_spec x y) wf fun r st wf => ?_
      exact ChipSpec.done wf fun F v hr i => by simp [bitOf, hr]

/-- A chunk holds the value's bits from `start`. -/
theorem chunk_spec (x : Limbs) (start width : Nat) :
    ChipSpec (chunk x start width) (fun r F v =>
      valueOf F v r = number (fun i => x.bits F v (i + start)) width) := by
  unfold chunk
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (limbInChunk_spec x.limb0 0 start width) wf fun p₀ st wf => ?_
  refine ChipSpec.step (limbInChunk_spec x.limb1 64 start width) wf fun p₁ st wf => ?_
  refine ChipSpec.step (merged_spec p₀ p₁) wf fun m₁ st wf => ?_
  refine ChipSpec.step (limbInChunk_spec x.limb2 128 start width) wf fun p₂ st wf => ?_
  refine ChipSpec.step (merged_spec m₁ p₂) wf fun m₂ st wf => ?_
  refine ChipSpec.step (limbInChunk_spec x.limb3 192 start width) wf fun p₃ st wf => ?_
  refine ChipSpec.step (merged_spec m₂ p₃) wf fun m₃ st wf => ?_
  have key : ∀ (F : BuildState) (v : Nat → Bits),
      (∀ i < width, bitOf F v p₀ i = limbBit F v x.limb0 0 (start + i)) →
      (∀ i < width, bitOf F v p₁ i = limbBit F v x.limb1 64 (start + i)) →
      (∀ i, bitOf F v m₁ i = (bitOf F v p₀ i ^^ bitOf F v p₁ i)) →
      (∀ i < width, bitOf F v p₂ i = limbBit F v x.limb2 128 (start + i)) →
      (∀ i, bitOf F v m₂ i = (bitOf F v m₁ i ^^ bitOf F v p₂ i)) →
      (∀ i < width, bitOf F v p₃ i = limbBit F v x.limb3 192 (start + i)) →
      (∀ i, bitOf F v m₃ i = (bitOf F v m₂ i ^^ bitOf F v p₃ i)) →
      ∀ i < width, bitOf F v m₃ i = x.bits F v (i + start) := by
    intro F v h₀ h₁ hm₁ h₂ hm₂ h₃ hm₃ i hi
    rw [hm₃, hm₂, hm₁, h₀ i hi, h₁ i hi, h₂ i hi, h₃ i hi, Nat.add_comm i start]
    rfl
  cases m₃ with
  | none =>
    dsimp only
    refine ChipSpec.last (constant_spec width 0) wf fun r F v h₀ h₁ hm₁ h₂ hm₂ h₃ hm₃ hr => ?_
    exact number_congr width fun i hi => by
      rw [← key F v h₀ h₁ hm₁ h₂ hm₂ h₃ hm₃ i hi, hr]; simp [bitOf]
  | some word =>
    dsimp only
    refine ChipSpec.done wf fun F v h₀ h₁ hm₁ h₂ hm₂ h₃ hm₃ => ?_
    exact number_congr width fun i hi => by
      rw [← key F v h₀ h₁ hm₁ h₂ hm₂ h₃ hm₃ i hi]; rfl

/-- A value has no bit from 255 up. -/
theorem Limbs.bits_high (x : Limbs) (F : BuildState) (v : Nat → Bits) {i : Nat} (hi : 255 ≤ i) :
    x.bits F v i = false := by
  have h₀ : ¬(0 ≤ i ∧ i < 0 + 64) := by omega
  have h₁ : ¬(64 ≤ i ∧ i < 64 + 64) := by omega
  have h₂ : ¬(128 ≤ i ∧ i < 128 + 64) := by omega
  have h₃ : ¬(192 ≤ i ∧ i < 192 + 63) := by omega
  simp only [Limbs.bits, limbBit, h₀, h₁, h₂, h₃, decide_false, Bool.false_and, Bool.xor_false]

/-- Chunks of `W` bits total the number, up to a multiple of `2 ^ W - 1`. -/
theorem chunks_sum (f : Bits) (W : Nat) : ∀ n : Nat, ∃ q : Int,
    (number f (n * W) : Int) =
      ((List.range n).map fun i => (number (fun t => f (t + i * W)) W : Int)).sum +
        (2 ^ W - 1) * q
  | 0 => ⟨0, by simp [number]⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := chunks_sum f W n
    obtain ⟨q', hq'⟩ := two_pow_cyclic (k := W) (n * W)
    have hone : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have hpow : (2 : Int) ^ (n * W) = 1 + (2 ^ W - 1) * q' := by
      have := congrArg (fun n : Nat => (n : Int)) hq'
      simpa [Int.natCast_sub hone, Nat.mul_mod_left] using this
    have hsplit := number_add f (n * W) W
    rw [show (n + 1) * W = n * W + W from by rw [Nat.add_mul, Nat.one_mul], hsplit,
      List.range_succ, List.map_append, List.sum_append]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [hq, hpow]
    exact ⟨q + q' * (number (fun t => f (t + n * W)) W : Int), by grind⟩

/-- Adding a chunk adds the value's bits from `i * width`. -/
theorem addChunk_spec {width : Nat} (s : Summands width) (hw : 0 < width) (x : Limbs) (i : Nat) :
    AddsSpec s (s.addChunk x i) (fun F v =>
      (number (fun t => x.bits F v (t + i * width)) width : Int)) := by
  unfold Summands.addChunk
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (chunk_spec x (i * width) width) wf fun word st wf => ?_
  refine Logic.last (add_spec s hw word 0 false) wf trivial
    fun r t _ _ hwrap => ⟨hwrap, fun F v _ _ hword hadd => ?_⟩
  obtain ⟨w, e⟩ := hadd
  refine ⟨w, ?_⟩
  dsimp only at hword e ⊢
  rw [e, hword]
  simp

/-- **The fold's check**: where the chip holds, the fold is the value modulo `2 ^ width - 1`. -/
theorem checkFold_spec {width : Nat} (hw : 0 < width) (x : Limbs) (fold : Vec width) :
    ChipSpec (checkFold x fold) (fun _ F v => ∃ w : Int,
      (valueOf F v fold : Int) = x.value F v + (2 ^ width - 1) * w) := by
  unfold checkFold
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (foldlM_adds (fun s i => addChunk_spec s hw x i)
    (List.range ((255 + width - 1) / width)) _) wf trivial fun s₁ st wf _ h₁ => ?_
  have hcyclic : s₁.wrap = .cyclic := h₁
  refine ChipSpec.last (check_claimed_spec s₁ hcyclic hw fold) wf fun _ F v hsum hcheck => ?_
  obtain ⟨w₁, e₁⟩ := hsum
  obtain ⟨w₂, e₂⟩ := hcheck
  obtain ⟨q, hq⟩ := chunks_sum (x.bits F v) width ((255 + width - 1) / width)
  have hstart : ({ wrap := .cyclic } : Summands width).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  have hm₀ : ({ wrap := .cyclic } : Summands width).modulus = 2 ^ width - 1 := rfl
  -- The chunks cover the value's 255 bits, and it has no others.
  have hcover : 255 ≤ (255 + width - 1) / width * width := by
    have hdiv := Nat.div_add_mod (255 + width - 1) width
    have hmod := Nat.mod_lt (255 + width - 1) hw
    rw [Nat.mul_comm]
    omega
  have hvalue : number (x.bits F v) ((255 + width - 1) / width * width) = x.value F v := by
    have hsplit := number_add (x.bits F v) 255 ((255 + width - 1) / width * width - 255)
    rw [show 255 + ((255 + width - 1) / width * width - 255) =
      (255 + width - 1) / width * width from by omega] at hsplit
    rw [hsplit, number_zero _ fun i _ => x.bits_high F v (Nat.le_add_left 255 i), Nat.mul_zero,
      Nat.add_zero]
    rfl
  rw [hvalue] at hq
  rw [hstart, hm₀] at e₁
  dsimp only at e₁
  rw [e₁] at e₂
  exact ⟨w₁ - w₂ - q, by rw [hq, Int.mul_sub, Int.mul_sub]; omega⟩

/-- A residue of `k + 1` bits is its low `k` bits and its top bit. -/
theorem value_split (F : BuildState) (v : Nat → Bits) (x : Vec (k + 1)) (low : Vec k)
    (top : Vec 1) (hlow : F.val v low.expr = fun i => F.val v x.expr (i + 0))
    (htop : F.val v top.expr = fun i => F.val v x.expr (i + k)) :
    (valueOf F v x : Int) = (valueOf F v low : Int) + 2 ^ k * (valueOf F v top : Int) := by
  have h₁ : valueOf F v low = number (F.val v x.expr) k := by rw [valueOf, hlow]; rfl
  have h₂ : valueOf F v top = (F.val v x.expr k).toNat := by rw [valueOf, htop]; simp [number]
  rw [h₁, h₂]
  show ((number (F.val v x.expr) k + (F.val v x.expr k).toNat * 2 ^ k : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [Int.mul_comm]

/-- **The cyclic residue's check**: where the chip holds, the residue is the two halves' sum
modulo `2 ^ k - 1`. -/
theorem checkCyclicResidue_spec (hk : 0 < k) (low high cyclic : Vec k) :
    ChipSpec (checkCyclicResidue low high cyclic) (fun _ F v => ∃ w : Int,
      (valueOf F v cyclic : Int) = valueOf F v low + valueOf F v high + (2 ^ k - 1) * w) := by
  unfold checkCyclicResidue
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (add_spec ({ wrap := .cyclic } : Summands k) hk low 0 false) wf trivial
    fun s₁ st wf _ h₁ => ?_
  refine Logic.step (add_spec s₁ hk high 0 false) wf trivial fun s₂ st wf _ h₂ => ?_
  have hc₁ : s₁.wrap = .cyclic := h₁
  have hc₂ : s₂.wrap = .cyclic := h₂.trans hc₁
  have hm₁ : s₁.modulus = 2 ^ k - 1 := by simp [Summands.modulus, hc₁]
  refine ChipSpec.last (check_claimed_spec s₂ hc₂ hk cyclic) wf fun _ F v e₁ e₂ e => ?_
  obtain ⟨w₁, e₁⟩ := e₁
  obtain ⟨w₂, e₂⟩ := e₂
  obtain ⟨w, e⟩ := e
  have hstart : ({ wrap := .cyclic } : Summands k).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  have hm₀ : ({ wrap := .cyclic } : Summands k).modulus = 2 ^ k - 1 := rfl
  dsimp only at e₁ e₂
  simp only [Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.one_mul] at e₁ e₂
  rw [hstart, hm₀] at e₁
  rw [hm₁] at e₂
  exact ⟨w₁ + w₂ - w, by rw [Int.mul_sub, Int.mul_add]; omega⟩

theorem negacyclicResidue_algebra {low high neg K t₁ t₂ t₃ w₁ w₂ w₃ w : Int}
    (e₁ : t₁ = 0 + low + (K + 1) * w₁) (e₂ : t₂ = t₁ + K * high + (K + 1) * w₂)
    (e₃ : t₃ = t₂ + -1 * neg + (K + 1) * w₃) (e : t₃ = (K + 1) * w) :
    neg = low - high + (K + 1) * (high + w₁ + w₂ + w₃ - w) := by
  subst e₁ e₂ e₃
  grind

/-- **The negacyclic residue's check**: where the chip holds, the residue is the low half less
the high half modulo `2 ^ k + 1`. -/
theorem checkNegacyclicResidue_spec (hk : 0 < k) (low high : Vec k) (negacyclic : Vec (k + 1)) :
    ChipSpec (checkNegacyclicResidue low high negacyclic) (fun _ F v => ∃ w : Int,
      (valueOf F v negacyclic : Int) =
        valueOf F v low - valueOf F v high + (2 ^ k + 1) * w) := by
  unfold checkNegacyclicResidue
  refine Logic.Spec.intro fun st wf _ => ?_
  refine Logic.step (add_spec ({ wrap := .negacyclic } : Summands k) hk low 0 false) wf trivial
    fun s₁ st wf _ h₁ => ?_
  refine Logic.step (add_spec s₁ hk high k false) wf trivial fun s₂ st wf _ h₂ => ?_
  refine ChipSpec.step (slice_spec negacyclic 0 k) wf fun negLow st wf => ?_
  refine ChipSpec.step (slice_spec negacyclic k 1) wf fun negTop st wf => ?_
  refine Logic.step (addResidue_spec s₂ hk negLow negTop 0 true) wf trivial
    fun s₃ st wf _ h₃ => ?_
  have hn₁ : s₁.wrap = .negacyclic := h₁
  have hn₂ : s₂.wrap = .negacyclic := h₂.trans hn₁
  have hn₃ : s₃.wrap = .negacyclic := h₃.trans hn₂
  have hm : ∀ s : Summands k, s.wrap = .negacyclic → s.modulus = 2 ^ k + 1 := by
    intro s hs; simp [Summands.modulus, hs]
  refine ChipSpec.last (check_spec s₃ hk) wf fun _ F v e₁ e₂ hlow htop e₃ e => ?_
  obtain ⟨w₁, e₁⟩ := e₁
  obtain ⟨w₂, e₂⟩ := e₂
  obtain ⟨w₃, e₃⟩ := e₃
  obtain ⟨w, e⟩ := e
  have hstart : ({ wrap := .negacyclic } : Summands k).total F v = 0 := by
    simp [Summands.total, piecesTotal]
  have hvalue := value_split F v negacyclic negLow negTop hlow htop
  dsimp only at e₁ e₂ e₃
  simp only [Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.one_mul] at e₁ e₂ e₃
  rw [hstart, hm _ rfl] at e₁
  rw [hm _ hn₁] at e₂
  rw [hm _ hn₂, ← hvalue] at e₃
  rw [hm _ hn₃] at e
  exact ⟨_, negacyclicResidue_algebra e₁ e₂ e₃ e⟩

theorem residues_algebra {value fold low high cyclic neg K w₀ w₁ w₂ : Int}
    (hfold : fold = value + (K * K - 1) * w₀) (hsplit : fold = low + K * high)
    (hc : cyclic = low + high + (K - 1) * w₁) (hn : neg = low - high + (K + 1) * w₂) :
    cyclic = value + (K - 1) * ((K + 1) * w₀ - high + w₁) ∧
      neg = value + (K + 1) * ((K - 1) * w₀ - high + w₂) := by
  subst hc hn
  constructor <;> grind

/-- **The residues' check**: where the chip holds, the two residues are the value modulo
`2 ^ j - 1` and modulo `2 ^ j + 1`. -/
theorem checkResidues_spec {j : Nat} (hj : 0 < j) (x : Limbs) (residues : Residues j) :
    ChipSpec (checkResidues x residues) (fun _ F v => ∃ w₁ w₂ : Int,
      (valueOf F v residues.cyclic : Int) = x.value F v + (2 ^ j - 1) * w₁ ∧
        (valueOf F v residues.negacyclic : Int) = x.value F v + (2 ^ j + 1) * w₂) := by
  unfold checkResidues
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (checkFold_spec (by omega) x residues.fold) wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec residues.fold 0 j) wf fun low st wf => ?_
  refine ChipSpec.step (slice_spec residues.fold j j) wf fun high st wf => ?_
  refine ChipSpec.step (checkCyclicResidue_spec hj low high residues.cyclic) wf fun _ st wf => ?_
  refine ChipSpec.last (checkNegacyclicResidue_spec hj low high residues.negacyclic) wf
    fun _ F v hfold hlow hhigh hcyclic hneg => ?_
  obtain ⟨w₀, e₀⟩ := hfold
  obtain ⟨w₁, e₁⟩ := hcyclic
  obtain ⟨w₂, e₂⟩ := hneg
  have hsplit : (valueOf F v residues.fold : Int) =
      (valueOf F v low : Int) + 2 ^ j * (valueOf F v high : Int) := by
    have h := number_add (F.val v residues.fold.expr) j j
    have hl : valueOf F v low = number (F.val v residues.fold.expr) j := by
      rw [valueOf, hlow]; rfl
    have hh : valueOf F v high = number (fun i => F.val v residues.fold.expr (i + j)) j := by
      rw [valueOf, hhigh]
    rw [hl, hh]
    show ((number (F.val v residues.fold.expr) (2 * j) : Nat) : Int) = _
    rw [show number (F.val v residues.fold.expr) (2 * j) =
      number (F.val v residues.fold.expr) (j + j) from congrArg _ (Nat.two_mul j), h]
    simp
  have hpow : (2 : Int) ^ (2 * j) = 2 ^ j * 2 ^ j := by rw [Nat.two_mul, Int.pow_add]
  rw [hpow] at e₀
  obtain ⟨hc, hn⟩ := residues_algebra e₀ hsplit e₁ e₂
  exact ⟨_, _, hc, hn⟩

/-! ## The remainder is below the modulus -/

/-- A number of one bit is the bit. -/
theorem number_one (f : Bits) : number f 1 = (f 0).toNat := by simp [number]

/-- Whether one number's low bits are below another's, a bit at a time. -/
theorem number_lt_succ (f g : Bits) (n : Nat) :
    decide (number f (n + 1) < number g (n + 1)) =
      if g n then (!f n || decide (number f n < number g n))
      else (!f n && decide (number f n < number g n)) := by
  have hf := number_lt f n
  have hg := number_lt g n
  cases hfn : f n <;> cases hgn : g n <;> simp [number, hfn, hgn] <;> omega

/-- A value's bit below 128 is its first or second limb's. -/
theorem Limbs.bits_low (x : Limbs) (F : BuildState) (v : Nat → Bits) {i : Nat} (hi : i < 128) :
    x.bits F v i = if i < 64 then F.val v x.limb0.expr i else F.val v x.limb1.expr (i - 64) := by
  have h₂ : ¬(128 ≤ i ∧ i < 128 + 64) := by omega
  have h₃ : ¬(192 ≤ i ∧ i < 192 + 63) := by omega
  by_cases h : i < 64
  · have h₁ : ¬(64 ≤ i ∧ i < 64 + 64) := by omega
    simp [Limbs.bits, limbBit, h₁, h₂, h₃, h]
  · have h₁ : 64 ≤ i ∧ i < 64 + 64 := by omega
    simp [Limbs.bits, limbBit, h₁, h₂, h₃, h]

/-- A step of the scan: the bit decides, unless the two numbers agree there. -/
theorem belowStep_spec (r : Limbs) (bound : Nat) (one less : Vec 1) {i : Nat} (hi : i < 128) :
    ChipSpec (belowStep r bound one less i) (fun out F v => F.val v one.expr 0 = true →
      F.val v out.expr 0 = if bound.testBit i then (!r.bits F v i || F.val v less.expr 0)
        else (!r.bits F v i && F.val v less.expr 0)) := by
  unfold belowStep
  have hbit : ChipSpec (lowBit r i) (fun bit F v => F.val v bit.expr 0 = r.bits F v i) := by
    unfold lowBit
    by_cases h : i < 64
    · rw [ite_eq_left h]
      exact (slice_spec r.limb0 i 1).mono fun bit F v hb => by
        rw [hb, r.bits_low F v hi]; simp [h]
    · rw [ite_eq_right h]
      exact (slice_spec r.limb1 (i - 64) 1).mono fun bit F v hb => by
        rw [hb, r.bits_low F v hi]; simp [h]
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step hbit wf fun bit st wf => ?_
  cases hbound : bound.testBit i with
  | true =>
    simp only [↓reduceIte]
    refine ChipSpec.step (xor_spec less one) wf fun notLess st wf => ?_
    refine ChipSpec.step (and_spec bit notLess) wf fun both st wf => ?_
    refine ChipSpec.last (xor_spec both one) wf fun out F v hb hnotLess hboth hout hone => ?_
    simp only [hout, hboth 0 (by decide), hnotLess, hb, hone]
    cases r.bits F v i <;> cases F.val v less.expr 0 <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ChipSpec.step (xor_spec bit one) wf fun notBit st wf => ?_
    refine ChipSpec.last (and_spec notBit less) wf fun out F v hb hnotBit hout hone => ?_
    simp only [hout 0 (by decide), hnotBit, hb, hone]
    cases r.bits F v i <;> cases F.val v less.expr 0 <;> rfl

/-- The scan says whether the value's low bits are below the bound's. -/
theorem below_spec (r : Limbs) (bound : Nat) (one less : Vec 1) : ∀ n : Nat, n ≤ 128 →
    ChipSpec ((List.range n).foldlM (belowStep r bound one) less) (fun out F v =>
      F.val v one.expr 0 = true → F.val v less.expr 0 = false →
        F.val v out.expr 0 =
          decide (number (r.bits F v) n < number (fun i => bound.testBit i) n))
  | 0, _ => by
    simp only [List.range_zero, List.foldlM_nil]
    exact Logic.Spec.intro fun st wf _ => ChipSpec.done wf fun F v _ hless => by
      simp [number, hless]
  | n + 1, hn => by
    rw [List.range_succ, List.foldlM_append]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (below_spec r bound one less n (by omega)) wf fun soFar st wf => ?_
    refine ChipSpec.last (belowStep_spec r bound one soFar (by omega)) wf
      fun out F v hsoFar hout hone hless => ?_
    rw [hout hone, hsoFar hone hless, number_lt_succ]

/-- A number whose top bit, if set, has `n` zeros below it and its low `m` bits below `t`, is
below `2 ^ (m + n) + t`. -/
theorem number_below (f : Bits) (m n t : Nat)
    (hzeros : f (m + n) = true → ∀ i < n, f (i + m) = false)
    (hless : f (m + n) = true → number f m < t) :
    number f (m + n + 1) < 2 ^ (m + n) + t := by
  have hlow := number_lt f (m + n)
  rw [number]
  cases htop : f (m + n) with
  | false => simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]; omega
  | true =>
    have hsplit := number_add f m n
    rw [number_zero _ (hzeros htop), Nat.mul_zero, Nat.add_zero] at hsplit
    have := hless htop
    simp only [Bool.toNat_true, Nat.one_mul]
    omega

/-- What the product's checks need of a modulus `p`: it is `2^254` and a number below `2^126`,
and the signed digits each check takes for it come to it, modulo that check's modulus. The
kernel decides each for a given modulus. -/
class Modulus (p : Nat) : Prop where
  top : 2 ^ 254 ≤ p
  low : p - 2 ^ 254 < 2 ^ 126
  digits : ∀ j ∈ pairWidths, 0 < j ∧
    (digitsValue (shortDigits p (2 ^ j - 1)) - p) % (2 ^ j - 1) = 0 ∧
    (digitsValue (shortDigits p (2 ^ j + 1)) - p) % (2 ^ j + 1) = 0
  digitsLow : (digitsValue (shortDigits p (2 ^ 60)) - p) % 2 ^ 60 = 0

theorem Modulus.below (p : Nat) [Modulus p] : p < 2 ^ 255 := by
  have h₁ := Modulus.top (p := p)
  have h₂ := Modulus.low (p := p)
  omega

/-- The base field's prime is a modulus of the product's checks. -/
instance : Modulus prime where
  top := by decide +kernel
  low := by decide +kernel
  digits := by decide +kernel
  digitsLow := by decide +kernel

-- The value's bound is `number_below` at 126 and 128, applied once: a tactic that rewrites
-- inside a goal about `number f 254` leaves the kernel comparing such terms, which it does by
-- unfolding them bit by bit, and stalls. The modulus's two facts are `Modulus`'s.
/-- **The remainder is canonical**: where the chip holds, the value is below the modulus. -/
theorem canonical_spec {p : Nat} [Modulus p] (r : Limbs) :
    ChipSpec (canonical p r) (fun _ F v => r.value F v < p) := by
  unfold canonical
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (slice_spec r.limb3 62 1) wf fun top st wf => ?_
  refine ChipSpec.step (broadcast_spec top 2) wf fun top2 st wf => ?_
  refine ChipSpec.step (slice_spec r.limb1 62 2) wf fun mid st wf => ?_
  refine ChipSpec.step (assertAndZero_spec top2 mid) wf fun _ st wf => ?_
  refine ChipSpec.step (broadcast_spec top 64) wf fun top64 st wf => ?_
  refine ChipSpec.step (assertAndZero_spec top64 r.limb2) wf fun _ st wf => ?_
  refine ChipSpec.step (broadcast_spec top 62) wf fun top62 st wf => ?_
  refine ChipSpec.step (slice_spec r.limb3 0 62) wf fun high st wf => ?_
  refine ChipSpec.step (assertAndZero_spec top62 high) wf fun _ st wf => ?_
  refine ChipSpec.step (constant_spec 1 1) wf fun one st wf => ?_
  refine ChipSpec.step (constant_spec 1 0) wf fun zero st wf => ?_
  refine ChipSpec.step (below_spec r (p - 2 ^ 254) one zero 126 (by decide)) wf
    fun less st wf => ?_
  refine ChipSpec.step (xor_spec less one) wf fun notLess st wf => ?_
  refine ChipSpec.last (assertAndZero_spec top notLess) wf
    fun _ F v htop htop2 hmid hmidZero htop64 hlimb2 htop62 hhigh hhighZero hone hzero hless
      hnotLess hfinal => ?_
  have facts : r.bits F v 254 = true →
      (∀ i, 126 ≤ i → i < 254 → r.bits F v i = false) ∧
        number (r.bits F v) 126 < p - 2 ^ 254 := by
    intro htopBit
    have htopVal : F.val v top.expr 0 = true := by
      have : r.bits F v 254 = F.val v r.limb3.expr 62 := by
        simp [Limbs.bits, limbBit]
      rw [htop]; simpa [this] using htopBit
    refine ⟨?_, ?_⟩
    · intro i hlo hhi
      by_cases h₁ : i < 128
      · have := hmidZero (i - 126) (by omega)
        rw [htop2, hmid, htopVal] at this
        rw [r.bits_low F v (by omega)]
        simpa [show ¬ i < 64 from by omega, show i - 126 + 62 = i - 64 from by omega] using this
      · by_cases h₂ : i < 192
        · have := hlimb2 (i - 128) (by omega)
          rw [htop64, htopVal] at this
          have hin : 128 ≤ i ∧ i < 192 := by omega
          have h₀ : ¬ i < 64 := by omega
          have h₁' : ¬(64 ≤ i ∧ i < 128) := by omega
          have h₃ : ¬(192 ≤ i ∧ i < 255) := by omega
          simpa [Limbs.bits, limbBit, hin, h₀, h₁', h₃] using this
        · have := hhighZero (i - 192) (by omega)
          rw [htop62, hhigh, htopVal] at this
          have hin : 192 ≤ i ∧ i < 255 := by omega
          have h₀ : ¬ i < 64 := by omega
          have h₁' : ¬(64 ≤ i ∧ i < 128) := by omega
          have h₂' : ¬(128 ≤ i ∧ i < 192) := by omega
          simpa [Limbs.bits, limbBit, hin, h₀, h₁', h₂'] using this
    have hscan := hless (by rw [hone]; decide) (by rw [hzero]; decide)
    have hlessVal : F.val v less.expr 0 = true := by
      have := hfinal 0 (by decide)
      simp only [htopVal, hnotLess, hone, Bool.true_and] at this
      cases hl : F.val v less.expr 0 with
      | true => rfl
      | false => rw [hl] at this; simp at this
    rw [hlessVal, number_testBit, Nat.mod_eq_of_lt
      (Modulus.low (p := p))] at hscan
    simpa using hscan.symm
  have key := number_below (r.bits F v) 126 128 (p - 2 ^ 254)
    (fun htopBit i hi => (facts htopBit).1 (i + 126) (Nat.le_add_left 126 i)
      (Nat.add_lt_add_right hi 126))
    (fun htopBit => (facts htopBit).2)
  exact Nat.lt_of_lt_of_le key
    (show 2 ^ (126 + 128) + (p - 2 ^ 254) ≤ p from by
      have := Modulus.top (p := p)
      omega)

/-! ## The product -/

/-- A congruence of residues is the same congruence of the values they are residues of. -/
theorem product_of_residues {A B Q R a b q r p M α β γ δ w : Int} (ha : a = A + M * α)
    (hb : b = B + M * β) (hq : q = Q + M * γ) (hr : r = R + M * δ)
    (h : a * b = p * q + r + M * w) :
    A * B = p * Q + R + M * (p * γ + δ + w - α * B - β * A - M * α * β) := by
  subst ha hb hq hr
  grind

attribute [local irreducible] shortDigits in
/-- **One width's checks**: where the chip holds, `a * b = p * q + r` modulo `2 ^ j - 1` and
modulo `2 ^ j + 1`, for the values. -/
theorem checkPair_spec {p : Nat} [Modulus p] (a b q r : Limbs) (pair : PairResidues)
    (hw : pair.width ∈ pairWidths) :
    ChipSpec (checkPair p a b q r pair) (fun _ F v => ∃ w₁ w₂ : Int,
      (a.value F v : Int) * b.value F v =
        p * q.value F v + r.value F v + (2 ^ pair.width - 1) * w₁ ∧
      (a.value F v : Int) * b.value F v =
        p * q.value F v + r.value F v + (2 ^ pair.width + 1) * w₂) := by
  obtain ⟨hj, hd₁, hd₂⟩ := Modulus.digits (p := p) pair.width hw
  unfold checkPair
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (checkResidues_spec hj a pair.a) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj b pair.b) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj q pair.q) wf fun _ st wf => ?_
  refine ChipSpec.step (checkResidues_spec hj r pair.r) wf fun _ st wf => ?_
  refine ChipSpec.step (cyclicCheck_spec hj hd₁ pair.a.cyclic pair.b.cyclic pair.q.cyclic
    pair.r.cyclic) wf fun _ st wf => ?_
  refine ChipSpec.last (negacyclicCheck_spec hj hd₂ pair.a.negacyclic pair.b.negacyclic
    pair.q.negacyclic pair.r.negacyclic) wf fun _ F v ha hb hq hr hc hn => ?_
  obtain ⟨a₁, a₂, ha₁, ha₂⟩ := ha
  obtain ⟨b₁, b₂, hb₁, hb₂⟩ := hb
  obtain ⟨q₁, q₂, hq₁, hq₂⟩ := hq
  obtain ⟨r₁, r₂, hr₁, hr₂⟩ := hr
  obtain ⟨wc, hc⟩ := hc
  obtain ⟨wn, hn⟩ := hn
  exact ⟨_, _, product_of_residues ha₁ hb₁ hq₁ hr₁ hc, product_of_residues ha₂ hb₂ hq₂ hr₂ hn⟩

/-- A program run for each of a list: what each run says holds of each. -/
theorem forEach_spec {γ : Type} {body : γ → BuilderM Unit}
    {ψ : γ → BuildState → (Nat → Bits) → Prop} : ∀ xs : List γ,
    (∀ x ∈ xs, ChipSpec (body x) (fun _ F v => ψ x F v)) →
      ChipSpec (xs.foldlM (fun _ x => body x) ()) (fun _ F v => ∀ x ∈ xs, ψ x F v)
  | [], _ => by
    simp only [List.foldlM_nil]
    exact Logic.Spec.intro fun st wf _ => ChipSpec.done wf fun F v x hx => by simp at hx
  | x :: xs, h => by
    simp only [List.foldlM_cons]
    refine Logic.Spec.intro fun st wf _ => ?_
    refine ChipSpec.step (h x (by simp)) wf fun _ st wf => ?_
    refine ChipSpec.last (forEach_spec xs fun y hy => h y (by simp [hy])) wf
      fun _ F v hx hrest y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hrest y hy'

/-- A number's low `m` bits are the number, up to a multiple of `2 ^ m`. -/
theorem number_low (f : Bits) (m n : Nat) :
    (number f m : Int) =
      (number f (m + n) : Int) + 2 ^ m * -(number (fun i => f (i + m)) n : Int) := by
  rw [number_add f m n]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, Int.mul_neg]
  omega

/-- The low 60 bits of a value's first limb are the value modulo `2 ^ 59`. -/
theorem Limbs.value_low (x : Limbs) (F : BuildState) (v : Nat → Bits) (low : Vec 60)
    (h : F.val v low.expr = fun i => F.val v x.limb0.expr (i + 0)) :
    ∃ rest : Int, (valueOf F v low : Int) = x.value F v + 2 ^ 59 * rest := by
  have hlow : valueOf F v low = number (x.bits F v) 60 := by
    rw [valueOf, h]
    exact number_congr 60 fun i hi => by
      rw [x.bits_low F v (by omega)]; simp [show i < 64 from by omega]
  have hsplit := number_low (x.bits F v) 60 195
  rw [show (2 : Int) ^ 60 = 2 ^ 59 * 2 from Int.pow_succ 2 59, Int.mul_assoc] at hsplit
  exact ⟨_, by rw [hlow]; exact hsplit⟩

/-- The least common multiple of numbers that all divide `n` divides it. -/
theorem lcm_dvd_of_all : ∀ (ms : List Nat) (acc n : Nat), acc ∣ n → (∀ m ∈ ms, m ∣ n) →
    ms.foldl Nat.lcm acc ∣ n
  | [], _, _, hacc, _ => hacc
  | m :: ms, acc, n, hacc, hall =>
    lcm_dvd_of_all ms (Nat.lcm acc m) n (Nat.lcm_dvd hacc (hall m (by simp)))
      fun x hx => hall x (by simp [hx])

/-- The moduli of the chip's congruences: `2 ^ 59`, and `2 ^ j - 1` and `2 ^ j + 1` for each
width. -/
def moduli : List Nat := 2 ^ 59 :: pairWidths.flatMap fun j => [2 ^ j - 1, 2 ^ j + 1]

/-- The moduli's least common multiple exceeds both sides of the product's equation. -/
theorem moduli_lcm : 2 ^ 510 + 2 ^ 255 ≤ moduli.foldl Nat.lcm 1 := by decide +kernel

/-- Two numbers below the moduli's least common multiple that agree modulo every modulus are
equal. -/
theorem eq_of_moduli (x y : Nat) (hx : x < 2 ^ 510 + 2 ^ 255) (hy : y < 2 ^ 510 + 2 ^ 255)
    (h : ∀ m ∈ moduli, ∃ w : Int, (x : Int) = y + m * w) : x = y := by
  have hdvd : ∀ m ∈ moduli, m ∣ ((x : Int) - y).natAbs := fun m hm => by
    obtain ⟨w, hw⟩ := h m hm
    exact Int.ofNat_dvd_left.mp ⟨w, by omega⟩
  have hlcm := lcm_dvd_of_all moduli 1 _ (Nat.one_dvd _) hdvd
  have hbound : ((x : Int) - y).natAbs < moduli.foldl Nat.lcm 1 :=
    Nat.lt_of_lt_of_le (by omega) moduli_lcm
  have hzero := Nat.eq_zero_of_dvd_of_lt hlcm hbound
  omega

attribute [local irreducible] shortDigits in
/-- **The field product's checks**: where the chip holds, `a * b = p * q + r` and `r < p`, given
residues for every width. -/
theorem checkProduct_spec {p : Nat} [Modulus p] (a b q r : Limbs) (pairs : List PairResidues)
    (hwidths : pairs.map (·.width) = pairWidths) :
    ChipSpec (checkProduct p a b q r pairs) (fun _ F v =>
      a.value F v * b.value F v = p * q.value F v + r.value F v ∧
        r.value F v < p) := by
  unfold checkProduct
  refine Logic.Spec.intro fun st wf _ => ?_
  refine ChipSpec.step (canonical_spec r) wf fun _ st wf => ?_
  refine ChipSpec.step (slice_spec a.limb0 0 60) wf fun a₀ st wf => ?_
  refine ChipSpec.step (slice_spec b.limb0 0 60) wf fun b₀ st wf => ?_
  refine ChipSpec.step (slice_spec q.limb0 0 60) wf fun q₀ st wf => ?_
  refine ChipSpec.step (slice_spec r.limb0 0 60) wf fun r₀ st wf => ?_
  refine ChipSpec.step (lowCheck_spec (by decide) Modulus.digitsLow a₀ b₀ q₀ r₀) wf
    fun _ st wf => ?_
  refine ChipSpec.last (forEach_spec pairs fun pair hpair =>
    checkPair_spec a b q r pair (by rw [← hwidths]; exact List.mem_map_of_mem hpair)) wf
    fun _ F v hcanon ha₀ hb₀ hq₀ hr₀ hlow hpairs => ?_
  refine ⟨?_, hcanon⟩
  obtain ⟨α, hα⟩ := a.value_low F v a₀ ha₀
  obtain ⟨β, hβ⟩ := b.value_low F v b₀ hb₀
  obtain ⟨γ, hγ⟩ := q.value_low F v q₀ hq₀
  obtain ⟨δ, hδ⟩ := r.value_low F v r₀ hr₀
  obtain ⟨w, hw⟩ := hlow
  have hlow' := product_of_residues hα hβ hγ hδ hw
  have hA : a.value F v < 2 ^ 255 := number_lt _ 255
  have hB : b.value F v < 2 ^ 255 := number_lt _ 255
  have hQ : q.value F v < 2 ^ 255 := number_lt _ 255
  have hR : r.value F v < 2 ^ 255 := number_lt _ 255
  have hP : p < 2 ^ 255 := Modulus.below p
  have hsquare : 2 ^ 255 * 2 ^ 255 = 2 ^ 510 := by decide +kernel
  have hx : a.value F v * b.value F v < 2 ^ 510 + 2 ^ 255 := by
    have := Nat.mul_lt_mul'' hA hB
    omega
  have hy : p * q.value F v + r.value F v < 2 ^ 510 + 2 ^ 255 := by
    have := Nat.mul_lt_mul'' hP hQ
    omega
  refine eq_of_moduli _ _ hx hy fun m hm => ?_
  simp only [Int.natCast_add, Int.natCast_mul]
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

/-! ## The chip

The chip's statement is about its committed vectors alone: the four values are read from the
inputs the chip names, so a caller needs nothing of the builder's state. -/

/-- The bits of a 255-bit value in limbs of 64 bits, the last of 63: bit `i` is bit `i % 64` of
limb `i / 64`. -/
def limbsBits (limb : Nat → Bits) : Bits := fun i => decide (i < 255) && limb (i / 64) (i % 64)

/-- The number whose limbs' bits are `limb 0` to `limb 3`. -/
def limbsValue (limb : Nat → Bits) : Nat := number (limbsBits limb) 255

/-- The limbs of `x` are the inputs `name0` to `name3`. -/
def Limbs.Named (x : Limbs) (name : String) (F : BuildState) (v : Nat → Bits) : Prop :=
  F.Input v (name ++ "0") x.limb0 ∧ F.Input v (name ++ "1") x.limb1 ∧
    F.Input v (name ++ "2") x.limb2 ∧ F.Input v (name ++ "3") x.limb3

theorem limbs_spec (name : String) : ChipSpec (limbs name) (fun x F v => x.Named name F v) := by
  unfold limbs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (input_spec _ 64) wf fun limb0 s wf => ?_
  refine ChipSpec.step (input_spec _ 64) wf fun limb1 s wf => ?_
  refine ChipSpec.step (input_spec _ 64) wf fun limb2 s wf => ?_
  refine ChipSpec.step (input_spec _ 63) wf fun limb3 s wf => ?_
  exact ChipSpec.done wf fun _ _ h0 h1 h2 h3 => ⟨h0, h1, h2, h3⟩

/-- The value of limbs that are named inputs of the state a chip finishes as is the value of
the chip's inputs of those names. -/
theorem Limbs.Named.value {x : Limbs} {name : String} {F : BuildState} {v : Nat → Bits}
    {chip : Chip} (h : x.Named name F v) (hF : F.finish = chip)
    (hsound : chip.Sound = true) :
    x.value F v = limbsValue fun limb => v (chip.input (name ++ toString limb)) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e0 := h0.val_eq (hF ▸ hsound)
  have e1 := h1.val_eq (hF ▸ hsound)
  have e2 := h2.val_eq (hF ▸ hsound)
  have e3 := h3.val_eq (hF ▸ hsound)
  rw [hF] at e0 e1 e2 e3
  refine number_congr 255 fun i hi => ?_
  have hcases : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  simp only [Limbs.bits, limbBit, limbsBits, e0, e1, e2, e3, hi, decide_true, Bool.true_and]
  have r0 : Nat.repr 0 = "0" := by decide
  have r1 : Nat.repr 1 = "1" := by decide
  have r2 : Nat.repr 2 = "2" := by decide
  have r3 : Nat.repr 3 = "3" := by decide
  rcases hcases with hd | hd | hd | hd <;> rw [hd]
  · simp [r0, show i < 64 from by omega, show ¬64 ≤ i from by omega,
      show ¬128 ≤ i from by omega, show ¬192 ≤ i from by omega, show i % 64 = i from by omega]
  · simp [r1, show ¬i < 64 from by omega, show 64 ≤ i from by omega,
      show i < 128 from by omega, show ¬128 ≤ i from by omega, show ¬192 ≤ i from by omega,
      show i % 64 = i - 64 from by omega]
  · simp [r2, show ¬i < 64 from by omega, show ¬i < 128 from by omega,
      show 128 ≤ i from by omega, show i < 192 from by omega, show ¬192 ≤ i from by omega,
      show i % 64 = i - 128 from by omega]
  · simp [r3, show ¬i < 64 from by omega, show ¬i < 128 from by omega,
      show ¬i < 192 from by omega, show 192 ≤ i from by omega,
      show i % 64 = i - 192 from by omega]

theorem residueInputs_spec (name : String) (j : Nat) :
    ChipSpec (residueInputs name j) (fun _ _ _ => True) := by
  unfold residueInputs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (input_spec _ _) wf fun fold s wf => ?_
  refine ChipSpec.step (input_spec _ _) wf fun cyclic s wf => ?_
  refine ChipSpec.step (input_spec _ _) wf fun negacyclic s wf => ?_
  exact ChipSpec.done wf fun _ _ _ _ _ => trivial

/-- One width's residue inputs are of that width. The width is a fact of the run alone, so a
later step's proof may use it before any constraint is assumed. -/
theorem pairInputs_spec (j : Nat) :
    chipLogic.Spec (fun _ => True) (pairInputs j) (fun _ pair _ => pair.width = j)
      (fun _ _ _ => True) := by
  unfold pairInputs
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun a s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun b s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun q s wf => ?_
  refine ChipSpec.step (residueInputs_spec _ j) wf fun r s wf => ?_
  exact Logic.done wf rfl fun _ _ _ _ _ _ _ _ => trivial

/-- The residue inputs of a list of widths are of those widths, in order. -/
theorem pairsInputs_spec : ∀ widths : List Nat,
    chipLogic.Spec (fun _ => True) (widths.mapM pairInputs)
      (fun _ pairs _ => pairs.map (·.width) = widths) (fun _ _ _ => True)
  | [] => by
    rw [List.mapM_nil]
    exact Logic.Spec.intro fun s wf _ => Logic.done wf rfl fun _ _ _ _ => trivial
  | j :: widths => by
    rw [List.mapM_cons]
    refine Logic.Spec.intro fun s wf _ => ?_
    refine Logic.step (pairInputs_spec j) wf trivial fun pair s wf _ hpair => ?_
    refine Logic.step (pairsInputs_spec widths) wf trivial fun pairs s wf _ hpairs => ?_
    exact Logic.done wf (by rw [List.map_cons, hpair, hpairs]) fun _ _ _ _ _ _ => trivial

/-- **The field product's program.** Its inputs `a`, `b`, `q` and `r`, in limbs, satisfy
`a * b = p * q + r` and `r < p`. -/
theorem program_spec (p : Nat) [Modulus p] :
    ChipSpec (program p) (fun _ F v => ∃ a b q r : Limbs,
      a.Named "a" F v ∧ b.Named "b" F v ∧ q.Named "q" F v ∧ r.Named "r" F v ∧
        a.value F v * b.value F v = p * q.value F v + r.value F v ∧
        r.value F v < p) := by
  unfold program inputs checks
  simp only [bind_assoc, pure_bind]
  refine Logic.Spec.intro fun s wf _ => ?_
  refine ChipSpec.step (limbs_spec "a") wf fun a s wf => ?_
  refine ChipSpec.step (limbs_spec "b") wf fun b s wf => ?_
  refine ChipSpec.step (limbs_spec "q") wf fun q s wf => ?_
  refine ChipSpec.step (limbs_spec "r") wf fun r s wf => ?_
  refine Logic.step (pairsInputs_spec pairWidths) wf trivial fun pairs s wf _ hwidths => ?_
  exact ChipSpec.last (checkProduct_spec a b q r pairs hwidths) wf
    fun _ F v ha hb hq hr _ hproduct => ⟨a, b, q, r, ha, hb, hq, hr, hproduct⟩

theorem productChip_sound (p : Nat) : (productChip p).Sound = true := (soundChecks p).2.1

/-- The value in the chip's inputs `name0` to `name3`, on committed vectors `v`. -/
def inputValue (p : Nat) (v : Nat → Bits) (name : String) : Nat :=
  limbsValue fun limb => v (limbId p name limb)

/-- **Soundness of the product chip.** If its constraints hold on committed vectors `v`, the
values in its inputs satisfy `a * b = p * q + r` and `r < p`: `r` is the product of `a` and `b`
modulo `p`. -/
theorem product_sound (p : Nat) [Modulus p] (v : Nat → Bits) (h : (productChip p).Holds v) :
    inputValue p v "a" * inputValue p v "b" = p * inputValue p v "q" + inputValue p v "r" ∧
      inputValue p v "r" < p := by
  obtain ⟨-, F, hF, a, b, q, r, ha, hb, hq, hr, hproduct⟩ :=
    (program_spec p).holds_declared (productChip_eq p).symm (productChip_sound p) v h
  have hsound := productChip_sound p
  rw [ha.value hF hsound, hb.value hF hsound, hq.value hF hsound, hr.value hF hsound] at hproduct
  exact hproduct

end Gadgets.FieldProduct
