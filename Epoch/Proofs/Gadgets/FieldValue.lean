import Epoch.Gadgets.FieldValue
import Epoch.Proofs.Gadgets.FieldLimbs
import Epoch.Proofs.Arithmetization.Log

/-!
# Pallas field values in a circuit program, proved

`assertProduct a b r` makes `r` the product of `a` and `b` modulo the prime: the field product
chip's statement about its committed vectors (`product_sound`), read at the values a
program passes to the call.
-/

namespace Gadgets.FieldProduct

open Arithmetization

/-- The number a field value of a circuit program holds in `env`. -/
def FieldValue.value (env : Env) (x : FieldValue) : Nat :=
  limbsValue fun
    | 0 => x.low[0].term.eval env
    | 1 => x.low[1].term.eval env
    | 2 => x.low[2].term.eval env
    | _ => x.top[0].term.eval env

/-- The values passed for the first of two joined lists of segments are that list's inputs. -/
theorem inputsAre_join {env : Env} {k : Nat} :
    ∀ {first second : List Segment} (x : Values first) (y : Values second),
      InputsAre env k (first ++ second) (joinValues x y) → InputsAre env k first x
  | [], _, (), _, _ => trivial
  | _ :: _, _, (_, rest), y, h => ⟨h.1, inputsAre_join rest y h.2⟩

/-- A call's input `name`, whose limbs are the vectors passed as `x`, holds `x`'s number. -/
theorem inputValue_of_inputs {p : Nat} {env : Env} {k : Nat} {name : String} (x : FieldValue)
    (hlow : ∀ i : Fin 3, ∀ row < 64,
      env (.call k (#v[limbId p name 0, limbId p name 1, limbId p name 2])[i]) row =
        x.low[i].term.eval env row)
    (htop : ∀ i : Fin 1, ∀ row < 63,
      env (.call k (#v[limbId p name 3])[i]) row = x.top[i].term.eval env row) :
    inputValue p (fun id => env (.call k id)) name = x.value env := by
  refine number_congr 255 fun i hi => ?_
  have hrow : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcases : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  simp only [limbsBits, hi, decide_true, Bool.true_and]
  rcases hcases with hd | hd | hd | hd <;> rw [hd]
  · exact hlow 0 _ hrow
  · exact hlow 1 _ hrow
  · exact hlow 2 _ hrow
  · exact htop 0 _ (by omega)

/-- A call's vectors `name0` to `name3`, equal to the vectors of `x`, hold `x`'s number. -/
theorem chipValue_of_values {env : Env} {k : Nat} {id : String → Nat} {name : String}
    (x : FieldValue)
    (hlow : ∀ i : Fin 3, ∀ row < 64,
      env (.call k (#v[id (name ++ "0"), id (name ++ "1"), id (name ++ "2")])[i]) row =
        x.low[i].term.eval env row)
    (htop : ∀ i : Fin 1, ∀ row < 63,
      env (.call k (#v[id (name ++ "3")])[i]) row = x.top[i].term.eval env row) :
    chipValue (fun id => env (.call k id)) id name = x.value env := by
  have t0 : toString (0 : Nat) = "0" := by decide
  have t1 : toString (1 : Nat) = "1" := by decide
  have t2 : toString (2 : Nat) = "2" := by decide
  have t3 : toString (3 : Nat) = "3" := by decide
  refine number_congr 255 fun i hi => ?_
  have hrow : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcases : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  simp only [limbsBits, hi, decide_true, Bool.true_and]
  rcases hcases with hd | hd | hd | hd <;> rw [hd]
  · rw [t0]; exact hlow 0 _ hrow
  · rw [t1]; exact hlow 1 _ hrow
  · rw [t2]; exact hlow 2 _ hrow
  · rw [t3]; exact htop 0 _ (by omega)

/-- A constant field value holds its constant, cut to 255 bits. -/
theorem FieldValue.constant_value (env : Env) (n : Nat) :
    (FieldValue.constant n).value env = n % 2 ^ 255 := by
  rw [← number_testBit n 255]
  refine number_congr 255 fun i hi => ?_
  have hrow : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcases : i / 64 = 0 ∨ i / 64 = 1 ∨ i / 64 = 2 ∨ i / 64 = 3 := by omega
  simp only [limbsBits, hi, decide_true, Bool.true_and]
  rcases hcases with hd | hd | hd | hd <;> rw [hd]
  · show (Value.constant 64 n).term.eval env (i % 64) = _
    rw [eval_constant]; simp only [hrow, decide_true, Bool.true_and]
    congr 1; omega
  · show (Value.constant 64 (n / 2 ^ 64)).term.eval env (i % 64) = _
    rw [eval_constant, Nat.testBit_div_two_pow]; simp only [hrow, decide_true, Bool.true_and]
    congr 1; omega
  · show (Value.constant 64 (n / 2 ^ 128)).term.eval env (i % 64) = _
    rw [eval_constant, Nat.testBit_div_two_pow]; simp only [hrow, decide_true, Bool.true_and]
    congr 1; omega
  · show (Value.constant 63 (n / 2 ^ 192)).term.eval env (i % 64) = _
    rw [eval_constant, Nat.testBit_div_two_pow]
    simp only [show i % 64 < 63 from by omega, decide_true, Bool.true_and]
    congr 1; omega

/-- The remainder of a division, from its equation. -/
theorem remainder_eq {a b p q r : Nat} (h : a * b = p * q + r) (hr : r < p) :
    r = a * b % p := by
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- **A product modulo `p`, in a circuit program.** `assertProductModulo name p a b r` makes `r`
the product of `a` and `b` modulo `p`. -/
theorem assertProductModulo_spec (name : String) (p : Nat) [Modulus p] (a b r : FieldValue) :
    Spec (assertProductModulo name p a b r)
      (fun _ env => r.value env = a.value env * b.value env % p) := by
  unfold assertProductModulo
  refine Spec.seq (Spec.true _) fun q => ?_
  refine Spec.seq (Spec.true _) fun residues => ?_
  refine Spec.seq (callTyped_spec (product name p) _) fun _ => Spec.pure
    fun env ⟨k, _, hholds, hinputs⟩ _ _ => ?_
  obtain ⟨ha, hat, hb, hbt, hq, hqt, hr, hrt, -⟩ := inputsAre_join _ _ hinputs
  obtain ⟨hproduct, hbelow⟩ := product_sound p (fun id => env (.call k id)) hholds
  rw [inputValue_of_inputs a ha hat, inputValue_of_inputs b hb hbt,
    inputValue_of_inputs q hq hqt, inputValue_of_inputs r hr hrt] at hproduct
  rw [inputValue_of_inputs r hr hrt] at hbelow
  exact remainder_eq hproduct hbelow

/-- **The field product, in a circuit program.** `assertProduct a b r` makes `r` the product of
`a` and `b` modulo the prime. -/
theorem assertProduct_spec (a b r : FieldValue) :
    Spec (assertProduct a b r) (fun _ env => r.value env = a.value env * b.value env % prime) :=
  assertProductModulo_spec _ prime a b r

end Gadgets.FieldProduct
