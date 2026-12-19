import EpochCurve.PositionTables

/-!
# A hash over tables is the Sinsemilla recurrence

The Sinsemilla recurrence takes a point `a` and a generator `s` to `(a + s) + a`. In a group
that is twice `a` plus `s`, so over `n` digits the recurrence from `q` gives `q` doubled `n`
times plus each generator doubled as many times as there are digits after it: what a hash over
tables adds up (`hashDigits_sound`).

The recurrence's identity (`Positional.hash_eq_sum`) is ShieldedLabs/epoch-joinsplit's.
-/

namespace Pallas.Positional

/-- The Sinsemilla recurrence in an additive structure. -/
def hash {G : Type} [Add G] (q : G) : List G → G
  | [] => q
  | s :: ss => hash (q + s + q) ss

/-- `x` doubled `j` times. -/
def twice {G : Type} [Add G] (x : G) : Nat → G
  | 0 => x
  | j + 1 => twice (x + x) j

/-- Add each element doubled as many times as there are elements after it. -/
def sum {G : Type} [Add G] (acc : G) : List G → G
  | [] => acc
  | s :: ss => sum (acc + twice s ss.length) ss

theorem twice_add {G : Type} [Add G] (comm : ∀ a b : G, a + b = b + a)
    (assoc : ∀ a b c : G, a + b + c = a + (b + c)) (x y : G) :
    ∀ j, twice (x + y) j = twice x j + twice y j
  | 0 => rfl
  | j + 1 => by
    show twice (x + y + (x + y)) j = twice (x + x) j + twice (y + y) j
    rw [← twice_add comm assoc (x + x) (y + y) j]
    congr 1
    rw [assoc x y, ← assoc y x, comm y x, assoc x y, ← assoc x x]

/-- With commutative and associative addition, the recurrence from `q` over `n` elements is `q`
doubled `n` times plus the positional sum. -/
theorem hash_eq_sum {G : Type} [Add G] (comm : ∀ a b : G, a + b = b + a)
    (assoc : ∀ a b c : G, a + b + c = a + (b + c)) :
    ∀ (ss : List G) (q : G), hash q ss = sum (twice q ss.length) ss
  | [], _ => rfl
  | s :: ss, q => by
    show hash (q + s + q) ss = sum (twice (q + q) ss.length + twice s ss.length) ss
    rw [hash_eq_sum comm assoc ss, ← twice_add comm assoc]
    congr 2
    rw [assoc q s, comm s q, ← assoc q q]

end Pallas.Positional

namespace Gadgets.TableAddition

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Pallas Pallas.Addition
  Pallas.Group Pallas.Positional

/-- The specification's addition, as an `Add`, so that the recurrence's definitions read on
points. -/
local instance : Add Point := ⟨Point.add⟩

theorem forget_twice (g : G) : ∀ j, forget (twice g j) = twice (forget g) j
  | 0 => rfl
  | j + 1 => by
    show forget (twice (g + g) j) = twice (forget g + forget g) j
    rw [forget_twice (g + g) j, forget_add]
    rfl

theorem forget_hash : ∀ (gs : List G) (g : G),
    forget (hash g gs) = hash (forget g) (gs.map forget)
  | [], _ => rfl
  | s :: ss, g => by
    show forget (hash (g + s + g) ss) = hash (forget g + forget s + forget g) (ss.map forget)
    rw [forget_hash ss, forget_add, forget_add]
    rfl

theorem forget_sum : ∀ (gs : List G) (acc : G),
    forget (sum acc gs) = sum (forget acc) (gs.map forget)
  | [], _ => rfl
  | s :: ss, acc => by
    show forget (sum (acc + twice s ss.length) ss) =
      sum (forget acc + twice (forget s) (ss.map forget).length) (ss.map forget)
    rw [forget_sum ss, forget_add, forget_twice, List.length_map]
    rfl

/-- **The recurrence on points of the curve** is the first point doubled once for each element,
plus the positional sum. -/
theorem pointHash_eq_sum (q : Point) (hq : q.onCurve) (ss : List Point)
    (hss : ∀ s ∈ ss, s.onCurve) : hash q ss = sum (twice q ss.length) ss := by
  -- Lift to the curve's group, where addition is commutative and associative.
  have hlist : ∃ gs : List G, gs.map forget = ss := by
    induction ss with
    | nil => exact ⟨[], rfl⟩
    | cons s ss ih =>
      obtain ⟨gs, hgs⟩ := ih fun t ht => hss t (List.mem_cons_of_mem _ ht)
      exact ⟨lift s (hss s (List.mem_cons_self ..)) :: gs, by
        rw [List.map_cons, forget_lift, hgs]⟩
  obtain ⟨gs, rfl⟩ := hlist
  have h := congrArg forget (hash_eq_sum (G := G) add_comm add_assoc gs (lift q hq))
  rw [forget_hash, forget_sum, forget_twice, forget_lift] at h
  rw [List.length_map]
  exact h

/-- The Sinsemilla point is the recurrence over the digits' generators. -/
theorem sinsemillaPoint_eq_hash (S : Nat → Point) : ∀ (digits : List Nat) (q : Point),
    sinsemillaPoint S q digits = hash q (digits.map S)
  | [], _ => rfl
  | d :: digits, q => by
    show sinsemillaPoint S ((q.add (S d)).add q) digits = hash (q + S d + q) (digits.map S)
    exact sinsemillaPoint_eq_hash S digits _

/-- A table's entry is its generator doubled as many times as the table's position. -/
theorem positionPoint_eq_twice (S : Nat → Point) (hS : ∀ m, (S m).onCurve) (m : Nat) :
    ∀ j, positionPoint S j m = twice (S m) j
  | 0 => rfl
  | j + 1 => by
    show (positionPoint S j m).add (positionPoint S j m) = twice (S m + S m) j
    rw [positionPoint_eq_twice S hS m j]
    -- `twice (x + x) j = twice x j + twice x j` in the curve's group.
    have h := congrArg forget (twice_add (G := G) add_comm add_assoc (lift (S m) (hS m))
      (lift (S m) (hS m)) j)
    rw [forget_add, forget_twice, forget_twice, forget_add, forget_lift] at h
    exact h.symm

/-- What a hash's steps reach is the positional sum of the digits' generators. -/
theorem stepsPoint_eq_sum (S : Nat → Point) (hS : ∀ m, (S m).onCurve) (env : Env) :
    ∀ (digits : List (Value 10)) (P : Point),
      stepsPoint S env P digits = sum P (digits.map fun d => S (digitIn env d))
  | [], _ => rfl
  | d :: digits, P => by
    show stepsPoint S env (P.add (positionPoint S digits.length (digitIn env d))) digits =
      sum (P + twice (S (digitIn env d)) (digits.map fun d => S (digitIn env d)).length)
        (digits.map fun d => S (digitIn env d))
    rw [stepsPoint_eq_sum S hS env digits, positionPoint_eq_twice S hS, List.length_map]
    rfl

/-- **A hash over tables is sound.** With the start table holding, for each first digit, the
hash's first point `Q` doubled once for each digit plus that digit's generator at the top
position, and every other table that of its position: where the hash's constraints hold, the
result holds the Sinsemilla point from `Q` over the digits. -/
theorem hashDigits_sound (start : String × (Nat → Nat)) (tables : Nat → String × (Nat → Nat))
    (S : Nat → Point) (Q : Point) (hQ : Q.onCurve) (hS : ∀ m, (S m).onCurve ∧ S m ≠ .identity)
    (first : Value 10) (rest : List (Value 10))
    (hstart : ∀ m < 1024, start.2 m =
      pointEntry ((twice Q (rest.length + 1)).add (positionPoint S rest.length m)))
    (htables : ∀ j, ∀ m < 1024, (tables j).2 m = pointEntry (positionPoint S j m)) :
    Spec (hashDigits start tables first rest) (fun r env =>
      Encodes env r (sinsemillaPoint S Q ((first :: rest).map (digitIn env)))) := by
  unfold hashDigits
  refine Spec.seq (entryPoint_spec start.1 start.2 first) fun p => ?_
  refine (hashSteps_sound tables S hS htables rest p).mono fun r env h ⟨hx, hy⟩ => ?_
  have hS' : ∀ m, (S m).onCurve := fun m => (hS m).1
  have hd : digitIn env first < 1024 := number_lt _ 10
  -- The start table's entry is a point of the curve, and the steps go on from it.
  have htwice : (twice Q (rest.length + 1)).onCurve := by
    have h := forget_onCurve (twice (lift Q hQ) (rest.length + 1))
    rwa [forget_twice, forget_lift] at h
  have hP := add_onCurve _ _ htwice (positionPoint_finite hS rest.length (digitIn env first)).1
  obtain ⟨ex, ey⟩ := pointEntry_coordinates
    ((twice Q (rest.length + 1)).add (positionPoint S rest.length (digitIn env first)))
  rw [hstart _ hd] at hx hy
  have hresult := h _ hP ⟨hx.trans ex, hy.trans ey⟩
  -- The steps' point is the recurrence's.
  rw [stepsPoint_eq_sum S hS', positionPoint_eq_twice S hS'] at hresult
  rw [sinsemillaPoint_eq_hash, pointHash_eq_sum Q hQ _ (by
    intro s hs
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hs
    exact hS' d)]
  simp only [List.map_cons, List.length_cons, List.length_map, List.map_map, sum]
  exact hresult

end Gadgets.TableAddition
