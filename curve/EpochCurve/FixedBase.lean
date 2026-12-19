import EpochCurve.CompleteAddition
import EpochCurve.PositionTables
import Epoch.Proofs.Gadgets.FixedBase

/-!
# The fixed base multiplication multiplies

`fixedMultiply_sound`: with each window's table holding the multiples of a point `G` of the
curve that the window's digits stand for, the result holds `[k] G` for the number `k` the
scalar's values hold, whatever it is. `tablesOf_windowEntry`: the tables made by doubling `G`
(`windowEntry`) are such tables.

The chord additions need nothing of the windows: where two points are equal the chord has no
witness, so soundness covers the case. That it does not arise is completeness.
-/

namespace Gadgets.FixedBase

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.TableAddition
  Gadgets.CompleteAddition Pallas Pallas.Group

/-- A multiple in the group is the specification's multiple of its point. -/
theorem forget_nsmul (g : G) : ∀ n : Nat, forget (n • g) = (forget g).multiple n
  | 0 => by rw [zero_nsmul]; rfl
  | n + 1 => by rw [succ_nsmul, forget_add, forget_nsmul g n]; rfl

/-- A multiple of a point of the curve, from the group's. -/
theorem multiple_eq {P : Point} (hP : P.onCurve) (n : Nat) :
    P.multiple n = forget (n • lift P hP) := by
  rw [forget_nsmul, forget_lift]

theorem multiple_onCurve {P : Point} (hP : P.onCurve) (n : Nat) : (P.multiple n).onCurve := by
  rw [multiple_eq hP]; exact forget_onCurve _

theorem multiple_add {P : Point} (hP : P.onCurve) (a b : Nat) :
    (P.multiple a).add (P.multiple b) = P.multiple (a + b) := by
  rw [multiple_eq hP, multiple_eq hP, multiple_eq hP, ← forget_add, add_nsmul]

theorem multiple_multiple {P : Point} (hP : P.onCurve) (a b : Nat) :
    (P.multiple a).multiple b = P.multiple (b * a) := by
  have hlift : lift (P.multiple a) (multiple_onCurve hP a) = a • lift P hP := by
    cases h : a • lift P hP with
    | zero =>
      have hid : P.multiple a = .identity := by rw [multiple_eq hP, h]; rfl
      simp only [hid]; rfl
    | some x y hxy =>
      have hpoint : P.multiple a = .affine x y := by rw [multiple_eq hP, h]; rfl
      simp only [hpoint]; rfl
  rw [multiple_eq (multiple_onCurve hP a), hlift, ← mul_nsmul, multiple_eq hP, Nat.mul_comm]

/-- The tables are those of the windows of `G`: window `w`'s holds `[d 2^(8 w)] G` at `d`. -/
def TablesOf (tables : Nat → String × (Nat → Nat)) (G : Point) : Prop :=
  ∀ w < 32, ∀ d < 2 ^ 8, (tables w).2 d = pointEntry (G.multiple (d * 2 ^ (8 * w)))

/-- A point doubled `j` times is its multiple by `2^j`. -/
theorem positionPoint_multiple {P : Point} (hP : P.onCurve) : ∀ j : Nat,
    positionPoint (fun _ => P) j 0 = P.multiple (2 ^ j)
  | 0 => by
    show P = (Point.identity.add P)
    rfl
  | j + 1 => by
    show (positionPoint (fun _ => P) j 0).add (positionPoint (fun _ => P) j 0) = _
    rw [positionPoint_multiple hP j, multiple_add hP, Nat.pow_succ, Nat.mul_two]

/-- **The tables made by doubling are a point's.** -/
theorem tablesOf_windowEntry {G : Point} (hG : G.onCurve) (name : Nat → String) :
    TablesOf (fun w => (name w, windowEntry G w)) G := fun w _ d _ => by
  show pointEntry ((positionPoint (fun _ => G) (8 * w) 0).multiple d) = _
  rw [positionPoint_multiple hG, multiple_multiple hG]

/-- What window `w` of the scalar adds to the product: its digit's multiple of `2^(8 w)`. -/
def windowPart (k w : Nat) : Nat := k / 2 ^ (8 * w) % 2 ^ 8 * 2 ^ (8 * w)

/-- The windows from `s`, `n` of them, add up to the scalar's bits from `8 s` to
`8 (s + n) - 1`. -/
theorem windowParts_sum (k : Nat) : ∀ n s : Nat,
    k % 2 ^ (8 * s) + ((List.range' s n).map (windowPart k)).sum = k % 2 ^ (8 * (s + n))
  | 0, s => by simp
  | n + 1, s => by
    have hstep : k % 2 ^ (8 * s) + windowPart k s = k % 2 ^ (8 * (s + 1)) := by
      unfold windowPart
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * s))]
    rw [List.range'_succ, List.map_cons, List.sum_cons, ← Nat.add_assoc, hstep,
      windowParts_sum k n (s + 1)]
    congr 2
    omega

/-- A window's entry holds the window's part of the product. -/
theorem entryPoint_sound {tables : Nat → String × (Nat → Nat)} {G : Point}
    (htables : TablesOf tables G) (scalar : FieldValue) {w : Nat} (hw : w < 32) :
    Spec (entryPoint (tables w).1 (tables w).2 (windowDigit scalar w)) (fun r env =>
      Encodes env r (G.multiple (windowPart (scalar.value env) w))) :=
  (entryPoint_spec _ _ _).mono fun r env ⟨hx, hy⟩ => by
    rw [windowDigit_value env scalar hw, htables w hw _ (Nat.mod_lt _ (Nat.two_pow_pos 8))] at hx hy
    obtain ⟨ex, ey⟩ := pointEntry_coordinates
      (G.multiple (scalar.value env / 2 ^ (8 * w) % 2 ^ 8 * 2 ^ (8 * w)))
    exact ⟨hx.trans ex, hy.trans ey⟩

/-- **The windows' sums.** Where the constraints hold on a sum that holds a multiple of `G`,
the result holds that multiple plus the windows' parts. -/
theorem windowSums_sound {tables : Nat → String × (Nat → Nat)} {G : Point} (hG : G.onCurve)
    (htables : TablesOf tables G) (scalar : FieldValue) :
    ∀ (windows : List Nat), (∀ w ∈ windows, w < 32) → ∀ sum : PointValue,
      Spec (windowSums tables scalar sum windows) (fun r env => ∀ n : Nat,
        Encodes env sum (G.multiple n) → Encodes env r (G.multiple
          (n + (windows.map (windowPart (scalar.value env))).sum)))
  | [], _, sum => Spec.pure fun _ n h => by simpa using h
  | w :: windows, hwindows, sum => by
    unfold windowSums
    refine Spec.seq (entryPoint_sound htables scalar (hwindows w (List.mem_cons_self ..)))
      fun entry => ?_
    refine Spec.seq (chordAdd_sound entry sum) fun next => ?_
    refine (windowSums_sound hG htables scalar windows
      (fun v hv => hwindows v (List.mem_cons_of_mem _ hv)) next).mono
      fun r env h hchord hentry n hn => ?_
    have hnext := hchord _ _ (multiple_onCurve hG _) (multiple_onCurve hG _) hentry hn
    rw [multiple_add hG] at hnext
    have hr := h _ hnext
    rw [List.map_cons, List.sum_cons]
    rw [show n + (windowPart (scalar.value env) w +
        (windows.map (windowPart (scalar.value env))).sum) =
      windowPart (scalar.value env) w + n +
        (windows.map (windowPart (scalar.value env))).sum by omega]
    exact hr

/-- **The fixed base multiplication is sound.** With the tables those of the windows of a
point `G` of the curve: where the constraints hold, the result holds `[k] G`, for `k` the number
the scalar's values hold. -/
theorem fixedMultiply_sound {tables : Nat → String × (Nat → Nat)} {G : Point} (hG : G.onCurve)
    (htables : TablesOf tables G) (scalar : FieldValue) :
    Spec (fixedMultiply tables scalar) (fun r env =>
      Encodes env r (G.multiple (scalar.value env))) := by
  unfold fixedMultiply
  refine composite_spec ?_
  refine Spec.seq (entryPoint_sound htables scalar (by decide : 0 < 32)) fun first => ?_
  refine Spec.seq (windowSums_sound hG htables scalar (List.range' 1 30)
    (fun w hw => by rw [List.mem_range'_1] at hw; omega) first) fun sum => ?_
  refine Spec.seq (entryPoint_sound htables scalar (by decide : 31 < 32)) fun last => ?_
  refine (completeAdd_sound last sum).mono fun r env hadd hlast hsum hfirst => ?_
  have hresult := hadd _ _ (multiple_onCurve hG _) (multiple_onCurve hG _) hlast
    (hsum _ hfirst)
  rw [multiple_add hG] at hresult
  have hlt : scalar.value env < 2 ^ 255 := number_lt _ 255
  have hall := windowParts_sum (scalar.value env) 32 0
  rw [show List.range' 0 32 = 0 :: (List.range' 1 30 ++ [31]) from rfl, List.map_cons,
    List.sum_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.mul_zero, Nat.pow_zero, Nat.mod_one,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide)))]
    at hall
  rw [show windowPart (scalar.value env) 31 + (windowPart (scalar.value env) 0 +
      ((List.range' 1 30).map (windowPart (scalar.value env))).sum) = scalar.value env by omega]
    at hresult
  exact hresult

end Gadgets.FixedBase
