import Epoch.Proofs.Gadgets.Chord

/-!
# The double-and-add step's relation

`DoubleAddRelation`: every equation of the step that is not one of its three products, which the
step's flags and choices give (`doubleAddRelation_of_flags`).
-/

namespace Gadgets.DoubleAdd

open Arithmetization Arithmetization.Builder Gadgets.FieldProduct Gadgets.Chord

/-- The point `(x, y)` is opposite the entry `(u, v)`: the entry is not at infinity, and they
have the same `x` and different `y`. -/
def Opposite (x y u v : Nat) : Prop := v ≠ 0 ∧ x = u ∧ y ≠ v

instance (x y u v : Nat) : Decidable (Opposite x y u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The `x` of the point plus the entry, by the line of slope `first`; the point's own `x` where
the entry is at infinity. -/
def middleX (p x u v first : Nat) : Nat := if v ≠ 0 then chordX p x u first else x

/-- The point plus the entry has the point's `x`: with the point's negation's `y`, as the chip's
other checks leave it, so that adding the point again gives the point at infinity. -/
def Back (p x u v first : Nat) : Prop := v ≠ 0 ∧ middleX p x u v first = x

instance (p x u v first : Nat) : Decidable (Back p x u v first) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- What the double-and-add chip's constraints say of its values, for the point `(x, y)`, the
entry `(u, v)`, the tangent's numerator at the entry, the slopes `first` and `total`, and the
three products it is given:

* the two slopes are below the prime;
* `run`, `runTotal`, `second` and `step` are what the caller multiplies: the first line's run,
  the second line's, the second slope `total - first`, and `x - sumX`;
* with the entry and the point finite and not opposite, `firstProduct` is the first line's rise,
  or the tangent's numerator where the point has the entry's `x`;
* with the point finite, not opposite the entry, and the sum not coming back to the point's `x`,
  `totalProduct` is `2 * y`, or `3 * x^2` where the entry is at infinity;
* the result is the entry for a point at infinity, the point for opposite points, the point at
  infinity where the sum comes back, and otherwise the second line's third point, with
  `sumY = secondProduct - y`. -/
def DoubleAddRelation (p x y u v tangent first total firstProduct totalProduct secondProduct
    run runTotal second step sumX sumY : Nat) : Prop :=
  first < p ∧ total < p ∧
    run = (if x = u then (y + y) % p else (u + p - x) % p) ∧
    runTotal = (if v ≠ 0 then (x + p - middleX p x u v first) % p else (y + y) % p) ∧
    second = (total + p - (if v ≠ 0 then first else 0)) % p ∧
    step = (x + p - chordX p (middleX p x u v first) x second) % p ∧
    (v ≠ 0 → y ≠ 0 → ¬Opposite x y u v →
      firstProduct = if x = u then tangent else (v + p - y) % p) ∧
    (y ≠ 0 → ¬Opposite x y u v → ¬Back p x u v first →
      totalProduct = if v ≠ 0 then (y + y) % p
        else (x * x % p + (x * x % p + x * x % p) % p) % p) ∧
    (sumX, sumY) =
      if y = 0 then (u, v) else if Opposite x y u v then (x, y)
      else if Back p x u v first then (0, 0)
      else (chordX p (middleX p x u v first) x second, (secondProduct + p - y) % p)

/-- The chip's flags and choices give `DoubleAddRelation`. -/
theorem doubleAddRelation_of_flags
    {p X Y U V TT F₁ Tot M₁ M₂ M₃ rise twiceY numerator ux run base Sq₁ t₁ t₂ middle gap dbl
      triple numeratorTotal runTotal kept second Sq₂ s₁ sumXc step sumYc kx ky cx cy rx
      ry : Nat}
    {finite entryFinite sameX differY opposite active back secondActive : Bool}
    (hfinite : finite = decide (Y ≠ 0)) (hentry : entryFinite = decide (V ≠ 0))
    (hsameX : sameX = decide (X = U)) (hdifferY : differY = decide (Y ≠ V))
    (hopposite : opposite = (entryFinite && (sameX && differY)))
    (hactive : active = (finite && !opposite))
    (hrise : rise = (V + p - Y) % p) (htwice : twiceY = (Y + Y) % p)
    (hnumerator : numerator = if sameX then TT else rise) (hux : ux = (U + p - X) % p)
    (hrun : run = if sameX then twiceY else ux) (hF₁ : F₁ < p)
    (hM₁ : (entryFinite && active) = true → M₁ = numerator)
    (hbase : base = if entryFinite then F₁ else X) (hSq₁ : Sq₁ = base * base % p)
    (ht₁ : t₁ = (Sq₁ + p - X) % p) (ht₂ : t₂ = (t₁ + p - U) % p)
    (hmiddle : middle = if entryFinite then t₂ else X)
    (hback : back = (entryFinite && decide (middle = X)))
    (hsecondActive : secondActive = (active && !back))
    (hgap : gap = (X + p - middle) % p) (hdbl : dbl = (Sq₁ + Sq₁) % p)
    (htriple : triple = (Sq₁ + dbl) % p)
    (hnumeratorTotal : numeratorTotal = if entryFinite then twiceY else triple)
    (hrunTotal : runTotal = if entryFinite then gap else twiceY) (hTot : Tot < p)
    (hM₂ : secondActive = true → M₂ = numeratorTotal)
    (hkept : kept = if entryFinite then F₁ else 0) (hsecond : second = (Tot + p - kept) % p)
    (hSq₂ : Sq₂ = second * second % p) (hs₁ : s₁ = (Sq₂ + p - middle) % p)
    (hsumXc : sumXc = (s₁ + p - X) % p) (hstep : step = (X + p - sumXc) % p)
    (hsumYc : sumYc = (M₃ + p - Y) % p)
    (hkx : kx = if !back then sumXc else 0) (hky : ky = if !back then sumYc else 0)
    (hcx : cx = if opposite then X else kx) (hcy : cy = if opposite then Y else ky)
    (hrx : rx = if finite then cx else U) (hry : ry = if finite then cy else V) :
    DoubleAddRelation p X Y U V TT F₁ Tot M₁ M₂ M₃ run runTotal second step rx ry := by
  have hmid : middle = middleX p X U V F₁ := by
    rw [hmiddle, ht₂, ht₁, hSq₁, hbase, hentry]
    by_cases hv : V ≠ 0 <;> simp [middleX, chordX, hv]
  have hopp : opposite = decide (Opposite X Y U V) := by
    rw [hopposite, hentry, hsameX, hdifferY]
    by_cases hv : V = 0 <;> by_cases hx : X = U <;> by_cases hy : Y = V <;>
      simp [Opposite, hv, hx, hy]
  have hbk : back = decide (Back p X U V F₁) := by
    rw [hback, hentry, hmid]
    by_cases hv : V = 0 <;> by_cases hm : middleX p X U V F₁ = X <;> simp [Back, hv, hm]
  have hsx : sumXc = chordX p (middleX p X U V F₁) X second := by
    rw [hsumXc, hs₁, hSq₂, hmid]; rfl
  subst hfinite hentry hsameX hdifferY hactive hsecondActive hrise htwice hnumerator hux hrun
    hgap hrunTotal hkept hsecond hstep hsumYc hkx hky hcx hcy hrx hry
  rw [hopp] at hM₁ hM₂ ⊢
  rw [hbk] at hM₂ ⊢
  rw [hsx]
  refine ⟨hF₁, hTot, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · by_cases hx : X = U <;> simp [hx]
  · by_cases hv : V ≠ 0 <;> simp [hv, hmid]
  · by_cases hv : V ≠ 0 <;> simp [hv]
  · intro hv hy hno
    have := hM₁ (by simp [hv, hy, hno])
    rw [this]
    by_cases hx : X = U <;> simp [hx]
  · intro hy hno hnb
    have := hM₂ (by simp [hy, hno, hnb])
    rw [this, hnumeratorTotal, htriple, hdbl, hSq₁, hbase]
    by_cases hv : V ≠ 0 <;> simp [hv]
  · by_cases hy : Y = 0
    · simp [hy]
    · by_cases hno : Opposite X Y U V
      · simp [hy, hno]
      · by_cases hnb : Back p X U V F₁ <;> simp [hy, hno, hnb]

/-- A flag's complement is the flag of the opposite statement. -/
theorem flag_not {b c one : Bool} {P : Prop} [Decidable P] (hc : c = (b ^^ one))
    (hone : one = true) (hb : b = true ↔ ¬P) : c = decide P := by
  subst hone
  cases b <;> simp_all

end Gadgets.DoubleAdd
