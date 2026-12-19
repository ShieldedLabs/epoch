import EpochCurve.PositionTables
import Epoch.Proofs.Gadgets.Sinsemilla

/-!
# The Sinsemilla hash is the specification's, and is defined

`hashMessage_sound`: where the constraints of a Sinsemilla hash by tables hold, its result holds
the specification's point (`RecoveryJoinSplit.sinsemillaHash`), and the protocol's own sequence
of incomplete additions is defined for the message (`RecoveryJoinSplit.Sequential.hash`).

The protocol's sequence takes the point `a` and the generator `s` of a digit to `(a + s) + a`.
Its two additions are defined where `a` and `s` have different `x` and neither is the point at
infinity, and likewise `a + s` and `a`: that is, `a ≠ 0`, `a ≠ s`, `a ≠ -s` and `2 a + s ≠ 0`,
the generator being a point of the curve other than the point at infinity.

With `k` digits after this one, the table step adds `T = 2^k s` to `P = 2^(k+1) a`. It checks
that `P` is not the point at infinity, that the `x` of `P` is not that of `2 T`, and that `P` is
not `-T` (`StepDefined`, from the step's equations). Each is the multiple by a power of two of
one of the sequence's conditions, so where the step's hold, the sequence's do: `P ≠ 0` gives
`a ≠ 0`; `P ≠ 2 T` and `P ≠ -2 T` give `a ≠ s` and `a ≠ -s`; `P + T ≠ 0` gives `2 a + s ≠ 0`
(`chain_eq_positional`). Nothing of the group's order is used in this direction.

The first digit has no step: its entry of the start table is `2^(n-1) ((Q + s) + Q)` already.
That its two additions are defined is a fact about the generators and `Q` alone, for each of
the 1024 digits (`FirstDefined`), and a hypothesis here.

The argument is ShieldedLabs/epoch-joinsplit's (`Proofs/Hash/Sinsemilla`).
-/

namespace Gadgets.Sinsemilla

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.TableAddition Pallas
  Pallas.Addition Pallas.Group RecoveryJoinSplit

/-! ## The hypotheses on the generators -/

/-- Each of the 1024 generators is a point of the curve, and not the point at infinity. -/
def GeneratorsFinite (S : Nat → Point) : Prop := ∀ m < 1024, (S m).onCurve ∧ S m ≠ .identity

/-- The two additions of a first digit are defined, for each of the 1024 digits: `Q` and the
digit's generator have different `x`, and so have their sum and `Q`. -/
def FirstDefined (S : Nat → Point) (Q : Point) : Prop :=
  ∀ m < 1024, Sequential.distinctX Q (S m) = true ∧ Sequential.distinctX (Q.add (S m)) Q = true

/-! ## Points with different `x` -/

/-- Two points of the curve have different `x`, neither being the point at infinity, exactly
when neither is zero and they are neither equal nor opposite. -/
theorem distinctX_iff (a b : G) : Sequential.distinctX (forget a) (forget b) = true ↔
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b := by
  cases a with
  | zero => simp [forget, Sequential.distinctX, show (0 : G) = .zero from rfl]
  | some x y ha =>
    cases b with
    | zero => simp [forget, Sequential.distinctX, show (0 : G) = .zero from rfl]
    | some u v hb =>
      have h : y * y = x * x * x + 5 := (nonsingular x y).mp ha
      have k : v * v = u * u * u + 5 := (nonsingular u v).mp hb
      have ny : curve.negY u v = -v := by simp [curve, WeierstrassCurve.Affine.negY]
      have neg : -(.some u v hb : G) = .some u (curve.negY u v) _ := rfl
      rw [neg]
      have test (p q : Base) : (p != q) = true ↔ p ≠ q := bne_iff_ne
      rw [show Sequential.distinctX (forget (.some x y ha)) (forget (.some u v hb)) = true ↔
        x ≠ u from test x u]
      simp only [show (0 : G) = .zero from rfl, ny]
      by_cases e : x = u
      · subst u
        have sq : y ^ 2 = v ^ 2 := by simpa only [pow_two] using h.trans k.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq | eq <;> simp [eq]
      · simp [e]

/-! ## What a step's checks show -/

/-- What a table step's checks show of its point `P` and its entry `T`: `P` and the entry's
double have different `x`, neither being the point at infinity, and `P` is not opposite to
`T`. -/
def StepDefined (P T : Point) : Prop :=
  Sequential.distinctX P (T.add T) = true ∧ P.add T ≠ .identity

/-- **The step's equations show its checks**, for a point `P`, a table's entry `T` that is not
the point at infinity, and the entry's double. -/
theorem stepSum_defined (P T : Point) (hP : P.onCurve) (hT : T.onCurve)
    (hfinite : T ≠ .identity) {s sumX sumY : Nat}
    (h : StepSum baseModulus (coordinates P).1.val (coordinates P).2.val
      (coordinates T).1.val (coordinates T).2.val (coordinates (T.add T)).1.val
      (coordinates (T.add T)).2.val s sumX sumY) : StepDefined P T := by
  obtain ⟨hy, hx, hparity, -, -⟩ := h
  cases P with
  | identity => exact absurd ZMod.val_zero hy
  | affine x y =>
    cases T with
    | identity => exact absurd rfl hfinite
    | affine u v =>
      refine ⟨?_, ?_⟩
      · have hdouble := double_affine_ne_identity u v hT
        cases htwice : (Point.affine u v).add (.affine u v) with
        | identity => exact absurd htwice hdouble
        | affine twiceX twiceY =>
          rw [htwice] at hx
          show (x != twiceX) = true
          exact bne_iff_ne.mpr fun e => hx (congrArg ZMod.val e)
      · by_cases hxu : x = u
        · subst hxu
          have hsame : y = v := affine_eq_of_parity hP hT (hparity rfl)
          subst hsame
          exact double_affine_ne_identity x y hP
        · intro hadd
          simp [Point.add, hxu] at hadd

/-- Every entry of a generator that is a point of the curve, not the point at infinity, is
one too. -/
theorem positionPoint_onCurve {S : Nat → Point} {m : Nat}
    (h : (S m).onCurve ∧ S m ≠ .identity) :
    ∀ j, (positionPoint S j m).onCurve ∧ positionPoint S j m ≠ .identity
  | 0 => h
  | j + 1 =>
    have ih := positionPoint_onCurve h j
    ⟨Group.add_onCurve _ _ ih.1 ih.1, double_ne_identity ih.1 ih.2⟩

-- The prime stays a name.
attribute [local irreducible] prime in
/-- **One step of a hash, with its checks.** With the step's two tables those of positions `j`
and `j + 1`: where the step's constraints hold on values that hold a point `P` of the curve, its
result holds `P` plus the entry `T` the digit names, and `P` and `T` pass the step's checks. -/
theorem hashStep_defined (name nameTwice : String) (entry entryTwice : Nat → Nat)
    (S : Nat → Point) (j : Nat) (hS : GeneratorsFinite S)
    (hentry : ∀ m < 1024, entry m = positionEntry S j m)
    (htwice : ∀ m < 1024, entryTwice m = positionEntry S (j + 1) m)
    (point : PointValue) (digit : Value 10) :
    Spec (hashStep name nameTwice entry entryTwice point digit) (fun r env =>
      ∀ P : Point, P.onCurve → Encodes env point P →
        Encodes env r (P.add (positionPoint S j (digitIn env digit))) ∧
          StepDefined P (positionPoint S j (digitIn env digit))) :=
  (hashStep_spec name nameTwice entry entryTwice point digit).mono
    fun r env h P hP ⟨hx, hy⟩ => by
      have hprime : prime = baseModulus := by unfold prime; rfl
      have hlt : ∀ z : F, z.val < prime := fun z => by rw [hprime]; exact ZMod.val_lt z
      have hd : digitIn env digit < 1024 := number_lt _ 10
      obtain ⟨hT, hfinite⟩ := positionPoint_onCurve (hS _ hd) j
      obtain ⟨ex, ey⟩ := pointEntry_coordinates (positionPoint S j (digitIn env digit))
      obtain ⟨tx, ty⟩ := pointEntry_coordinates (positionPoint S (j + 1) (digitIn env digit))
      unfold entryX entryY at h
      rw [hentry _ hd, htwice _ hd] at h
      unfold positionEntry at h
      rw [ex, ey, tx, ty] at h
      obtain ⟨s, -, hsum⟩ := h (by rw [hx]; exact hlt _) (by rw [hy]; exact hlt _) (hlt _)
        (hlt _)
      rw [hx, hy, hprime] at hsum
      exact ⟨stepSum_correct P _ hP hT hfinite hsum, stepSum_defined P _ hP hT hfinite hsum⟩

/-! ## The steps -/

/-- The point a hash's steps reach from `P` over digits, most significant position first: each
digit adds its generator, doubled as many times as there are digits after it. -/
def positionalPoint (S : Nat → Point) : Point → List Nat → Point
  | P, [] => P
  | P, d :: ds => positionalPoint S (P.add (positionPoint S ds.length d)) ds

/-- Every step of a hash from `P` over digits passes its checks. -/
def StepsDefined (S : Nat → Point) : Point → List Nat → Prop
  | _, [] => True
  | P, d :: ds =>
    StepDefined P (positionPoint S ds.length d) ∧
      StepsDefined S (P.add (positionPoint S ds.length d)) ds

/-- **A hash's steps, with their checks.** With every table that of its position: where the
steps' constraints hold on values that hold a point `P` of the curve, the result holds the point
the steps reach from `P`, and every step passes its checks. -/
theorem hashSteps_defined (tables : Nat → String × (Nat → Nat)) (S : Nat → Point)
    (hS : GeneratorsFinite S) :
    ∀ (digits : List (Value 10)) (point : PointValue),
      PositionTablesOf tables S (digits.length + 1) →
      Spec (hashSteps tables point digits) (fun r env => ∀ P : Point, P.onCurve →
        Encodes env point P →
          Encodes env r (positionalPoint S P (digits.map (digitIn env))) ∧
            StepsDefined S P (digits.map (digitIn env)))
  | [], point, _ => Spec.pure fun _ _ _ h => ⟨h, trivial⟩
  | digit :: digits, point, htables => by
    unfold hashSteps
    refine Spec.seq (hashStep_defined _ _ _ _ S digits.length hS
      (htables _ (by rw [List.length_cons]; omega))
      (htables _ (by rw [List.length_cons]; omega)) point digit) fun next => ?_
    refine (hashSteps_defined tables S hS digits next fun j hj =>
      htables j (by rw [List.length_cons]; omega)).mono fun r env h hstep P hP hpoint => ?_
    obtain ⟨hnext, hdefined⟩ := hstep P hP hpoint
    have hT := (positionPoint_onCurve (hS _ (number_lt (digit.term.eval env) 10))
      digits.length).1
    obtain ⟨hr, hrest⟩ := h _ (Group.add_onCurve _ _ hP hT) hnext
    simp only [List.map_cons, positionalPoint, StepsDefined, List.length_map]
    exact ⟨hr, hdefined, hrest⟩

/-! ## The protocol's sequence -/

/-- A table's entry is its generator's multiple by a power of two, in the curve's group. -/
theorem positionPoint_nsmul {S : Nat → Point} {m : Nat} (s : G) (hs : forget s = S m) :
    ∀ j, positionPoint S j m = forget (2 ^ j • s)
  | 0 => by rw [pow_zero, one_nsmul, hs]; rfl
  | j + 1 => by
    show (positionPoint S j m).add (positionPoint S j m) = _
    rw [positionPoint_nsmul s hs j, ← forget_add, pow_succ, mul_two, add_nsmul]

/-- The protocol's sequence gives the Sinsemilla point, where it is defined. -/
theorem sinsemillaPoint_of_chain (p : Parameters) : ∀ (ds : List Nat) (a z : Point),
    Sequential.chain p a ds = some z → sinsemillaPoint p.sinsemilla a ds = z
  | [], _, _, h => Option.some.inj h
  | d :: ds, a, z, h => by
    rw [Sequential.chain] at h
    split at h
    · exact sinsemillaPoint_of_chain p ds _ z h
    · cases h

/-- **Steps that pass their checks are a defined sequence.** From the point `g` of the curve's
group, over digits whose generators are points of the curve, none the point at infinity: if
every step from `2^n g` passes its checks, `n` being the number of digits, the protocol's
sequence from `g` is defined, and reaches the point the steps reach. -/
theorem chain_eq_positional (p : Parameters) : ∀ (ds : List Nat) (g : G),
    (∀ d ∈ ds, (p.sinsemilla d).onCurve ∧ p.sinsemilla d ≠ .identity) →
    StepsDefined p.sinsemilla (forget (2 ^ ds.length • g)) ds →
    Sequential.chain p (forget g) ds =
      some (positionalPoint p.sinsemilla (forget (2 ^ ds.length • g)) ds)
  | [], g, _, _ => by
    show some (forget g) = some (forget (2 ^ 0 • g))
    rw [pow_zero, one_nsmul]
  | d :: ds, g, hS, hdefined => by
    obtain ⟨hcurve, hfinite⟩ := hS d (List.mem_cons_self ..)
    obtain ⟨s, hs⟩ : ∃ s : G, forget s = p.sinsemilla d := ⟨lift _ hcurve, forget_lift _ _⟩
    have hs0 : s ≠ 0 := fun h => hfinite (by rw [← hs, h]; rfl)
    have hT := positionPoint_nsmul s hs ds.length
    -- The step's point is `2^k (g + g)`, and its sum `2^k (g + s + g)`.
    have hacc : 2 ^ (ds.length + 1) • g = 2 ^ ds.length • (g + g) := by
      rw [pow_succ, mul_nsmul', two_nsmul]
    have hnext : (forget (2 ^ (ds.length + 1) • g)).add (forget (2 ^ ds.length • s)) =
        forget (2 ^ ds.length • (g + s + g)) := by
      rw [← forget_add, hacc, ← nsmul_add, add_right_comm g g s]
    have hstep : StepDefined (forget (2 ^ (ds.length + 1) • g))
        (positionPoint p.sinsemilla ds.length d) ∧
        StepsDefined p.sinsemilla ((forget (2 ^ (ds.length + 1) • g)).add
          (positionPoint p.sinsemilla ds.length d)) ds := hdefined
    rw [hT, hnext] at hstep
    obtain ⟨⟨hdouble, hsum⟩, hrest⟩ := hstep
    rw [hnext] at hsum
    rw [← forget_add, ← nsmul_add, hacc, distinctX_iff] at hdouble
    obtain ⟨hzero, -, hsame, hopposite⟩ := hdouble
    -- The sequence's conditions, each from the step's by a multiple.
    have hg : g ≠ 0 := fun h => hzero (by rw [h, add_zero, nsmul_zero])
    have hgs : g ≠ s := fun h => hsame (by rw [h])
    have hgn : g ≠ -s := fun h => hopposite (by rw [h, ← neg_add, neg_nsmul])
    have hnz : g + s + g ≠ 0 := fun h => hsum (by rw [h, nsmul_zero]; rfl)
    have hcondition : (Sequential.distinctX (forget g) (forget s) &&
        Sequential.distinctX (forget (g + s)) (forget g)) = true := by
      rw [Bool.and_eq_true]
      exact ⟨(distinctX_iff _ _).mpr ⟨hg, hs0, hgs, hgn⟩,
        (distinctX_iff _ _).mpr ⟨fun h => hgn (eq_neg_of_add_eq_zero_left h), hg,
          fun h => hs0 (by simpa using h), fun h => hnz (by rw [h, neg_add_cancel])⟩⟩
    show (if (Sequential.distinctX (forget g) (p.sinsemilla d) &&
        Sequential.distinctX ((forget g).add (p.sinsemilla d)) (forget g)) = true then
      Sequential.chain p (((forget g).add (p.sinsemilla d)).add (forget g)) ds else none) =
      some (positionalPoint p.sinsemilla ((forget (2 ^ (ds.length + 1) • g)).add
        (positionPoint p.sinsemilla ds.length d)) ds)
    rw [hT, hnext, ← hs, ← forget_add, ← forget_add, ite_eq_left hcondition]
    exact chain_eq_positional p ds (g + s + g)
      (fun d hd => hS d (List.mem_cons_of_mem _ hd)) hrest

/-! ## The hash -/

/-- **A hash over its digits is defined.** With the start table that of a hash of the digits'
number from `Q`, and the tables those of the positions: where the hash's constraints hold, the
protocol's sequence from `Q` over the digits is defined, and the result holds its point. -/
theorem hashDigits_defined (p : Parameters) (Q : Point) (hQ : Q.onCurve)
    (hS : GeneratorsFinite p.sinsemilla) (hfirst : FirstDefined p.sinsemilla Q)
    (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (first : Value 10) (rest : List (Value 10))
    (hstart : StartTableOf start p.sinsemilla Q (rest.length + 1))
    (htables : PositionTablesOf tables p.sinsemilla (rest.length + 1)) :
    Spec (hashDigits start tables first rest) (fun r env =>
      ∃ z, Sequential.chain p Q ((first :: rest).map (digitIn env)) = some z ∧
        Encodes env r z) := by
  unfold hashDigits
  refine Spec.seq (entryPoint_spec start.1 start.2 first) fun point => ?_
  refine (hashSteps_defined tables p.sinsemilla hS rest point htables).mono
    fun r env h ⟨hx, hy⟩ => ?_
  have hd : digitIn env first < 1024 := number_lt _ 10
  obtain ⟨hcurve, -⟩ := hS _ hd
  obtain ⟨hQS, hQSQ⟩ := hfirst _ hd
  obtain ⟨q, hq⟩ : ∃ q : G, forget q = Q := ⟨lift Q hQ, forget_lift _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : G, forget s = p.sinsemilla (digitIn env first) :=
    ⟨lift _ hcurve, forget_lift _ _⟩
  -- The start table's entry is `2^k ((Q + s) + Q)`, with `k` the number of digits after it.
  have hentry : start.2 (digitIn env first) =
      pointEntry (forget (2 ^ rest.length • (q + s + q))) := by
    rw [hstart _ hd]
    unfold startEntry
    rw [Nat.add_sub_cancel, positionPoint_nsmul (S := fun _ => Q) q hq,
      positionPoint_nsmul s hs, ← forget_add, pow_succ, mul_nsmul', two_nsmul, ← nsmul_add,
      add_right_comm q q s]
  obtain ⟨ex, ey⟩ := pointEntry_coordinates (forget (2 ^ rest.length • (q + s + q)))
  rw [hentry] at hx hy
  obtain ⟨hr, hdefined⟩ := h _ (forget_onCurve _) ⟨hx.trans ex, hy.trans ey⟩
  have hchain := chain_eq_positional p (rest.map (digitIn env)) (q + s + q)
    (fun d hd => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hd
      exact hS _ (number_lt (v.term.eval env) 10))
    (by rw [List.length_map]; exact hdefined)
  rw [List.length_map] at hchain
  refine ⟨_, ?_, hr⟩
  show (if (Sequential.distinctX Q (p.sinsemilla (digitIn env first)) &&
      Sequential.distinctX (Q.add (p.sinsemilla (digitIn env first))) Q) = true then
    Sequential.chain p ((Q.add (p.sinsemilla (digitIn env first))).add Q)
      (rest.map (digitIn env)) else none) = _
  rw [ite_eq_left (by rw [hQS, hQSQ]; rfl), ← hq, ← hs, ← forget_add, ← forget_add, hchain]

/-- **The Sinsemilla hash is sound, and defined.** For generators that are points of the
curve, none the point at infinity, and a point `Q` of the curve whose first additions are
defined, with the start table and the position tables those of the hash: where the constraints
hold, the result holds the specification's hash of the bits the message holds, and the
protocol's sequence of incomplete additions is defined for them. -/
theorem hashMessage_sound (p : Parameters) (Q : Point) (hQ : Q.onCurve)
    (hS : GeneratorsFinite p.sinsemilla) (hfirst : FirstDefined p.sinsemilla Q)
    (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat)) (message : Message)
    (hsize : 0 < messageSize message)
    (hstart : StartTableOf start p.sinsemilla Q (digitCount (messageSize message)))
    (htables : PositionTablesOf tables p.sinsemilla (digitCount (messageSize message))) :
    Spec (hashMessage start tables message) (fun r env =>
      Encodes env r (sinsemillaHash p Q (messageBits env message)) ∧
        (Sequential.hash p Q (messageBits env message)).isSome = true) := by
  unfold hashMessage
  refine composite_spec ?_
  have hcount : ((List.range' 1 (digitCount (messageSize message) - 1)).map
      (messageDigit message)).length + 1 = digitCount (messageSize message) := by
    rw [List.length_map, List.length_range']
    unfold digitCount
    omega
  refine (hashDigits_defined p Q hQ hS hfirst start tables _ _ (by rw [hcount]; exact hstart)
    (by rw [hcount]; exact htables)).mono fun r env ⟨z, hchain, hr⟩ => ?_
  rw [messageDigits_value env message hsize] at hchain
  have hvalue := sinsemillaPoint_of_chain p _ _ _ hchain
  refine ⟨?_, ?_⟩
  · unfold sinsemillaHash
    rw [hvalue]
    exact hr
  · unfold Sequential.hash
    rw [hchain]
    rfl

/-! ## The JoinSplit's two hashes -/

/-- **The incoming viewing key's hash is the specification's, and is defined**: where the
constraints hold on values that hold the `x` of `ak` and `nk`, the result holds the Sinsemilla
hash of their bits from `qIvk` (the `h` of `RecoveryJoinSplit.keys`), and the hash is defined
(the first part of `RecoveryJoinSplit.Sequential.defined`). -/
theorem incomingViewingKeyHash_sound (p : Parameters) (hQ : p.qIvk.onCurve)
    (hS : GeneratorsFinite p.sinsemilla) (hfirst : FirstDefined p.sinsemilla p.qIvk)
    (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (hstart : StartTableOf start p.sinsemilla p.qIvk 51)
    (htables : PositionTablesOf tables p.sinsemilla 51) (ak nk : FieldValue) :
    Spec (incomingViewingKeyHash start tables ak nk) (fun r env => ∀ akX nkValue : Base,
      ak.value env = akX.val → nk.value env = nkValue.val →
        Encodes env r (sinsemillaHash p p.qIvk (bits akX.val 255 ++ bits nkValue.val 255)) ∧
          (Sequential.hash p p.qIvk (bits akX.val 255 ++ bits nkValue.val 255)).isSome =
            true) := by
  have hsize : messageSize (Message.ofField ak ++ Message.ofField nk) = 510 := by
    rw [messageSize_append, messageSize_ofField, messageSize_ofField]
  unfold incomingViewingKeyHash
  refine (hashMessage_sound p p.qIvk hQ hS hfirst start tables _ (by rw [hsize]; decide)
    (by rw [hsize]; exact hstart) (by rw [hsize]; exact htables)).mono
    fun r env h akX nkValue hak hnk => ?_
  rw [messageBits_append, messageBits_ofField, messageBits_ofField, hak, hnk] at h
  exact h

/-- **A note commitment's hash is the specification's, and is defined**: where the constraints
hold on values that hold the bits of a note's fields, `rho` and the note's `psi`, the result
holds the Sinsemilla hash of the note's bits from `qNote` (that of
`RecoveryJoinSplit.openNote`), and the hash is defined (as `RecoveryJoinSplit.Sequential.defined`
asks of each note). -/
theorem noteCommitmentHash_sound (p : Parameters) (hQ : p.qNote.onCurve)
    (hS : GeneratorsFinite p.sinsemilla) (hfirst : FirstDefined p.sinsemilla p.qNote)
    (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (hstart : StartTableOf start p.sinsemilla p.qNote 109)
    (htables : PositionTablesOf tables p.sinsemilla 109) (fields : Message)
    (hfields : messageSize fields = 576) (rho psi : FieldValue) :
    Spec (noteCommitmentHash start tables fields rho psi) (fun r env =>
      ∀ (o : Opening) (pk : Point) (rhoValue : Base),
        messageBits env fields = bits (ofLittleEndian (noteFields o pk)) 576 →
        rho.value env = rhoValue.val → psi.value env = (notePsi o rhoValue).val →
          Encodes env r (sinsemillaHash p p.qNote (noteBits o pk rhoValue)) ∧
            (Sequential.hash p p.qNote (noteBits o pk rhoValue)).isSome = true) := by
  have hsize : messageSize (fields ++ (Message.ofField rho ++ Message.ofField psi)) = 1086 := by
    rw [messageSize_append, messageSize_append, messageSize_ofField, messageSize_ofField,
      hfields]
  unfold noteCommitmentHash
  refine (hashMessage_sound p p.qNote hQ hS hfirst start tables _ (by rw [hsize]; decide)
    (by rw [hsize]; exact hstart) (by rw [hsize]; exact htables)).mono
    fun r env h o pk rhoValue hbits hrho hpsi => ?_
  rw [messageBits_append, messageBits_append, messageBits_ofField, messageBits_ofField, hbits,
    hrho, hpsi, ← List.append_assoc] at h
  exact h

end Gadgets.Sinsemilla
