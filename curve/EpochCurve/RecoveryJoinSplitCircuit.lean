import EpochCurve.RecoveryJoinSplit
import Epoch.Proofs.Circuits.RecoveryJoinSplit

/-!
# Soundness of the Recovery JoinSplit circuit

For every chip system `C` the circuit lowers to, every witness that satisfies `C` on the
encoding of a statement `s` decodes to a transfer that the Recovery JoinSplit relation
(`RecoveryJoinSplit.opens`) holds of with `s` (`sound`); so `s` is valid in the specification's
own terms (`valid_of_satisfies`).

The proof takes the program's soundness (`program_sound`) to the lowered system
(`assemble_sound`), and shows that the statement the program's public values hold is the encoded
one (`statement_eq`).

## What the theorems assume

* `OnCurve p`: the parameters' points are on the curve.
* `TablesFor T p`: the circuit's window tables and its two Sinsemilla hash programs are the
  parameters'.
* `(circuit T).lower = some C`: the circuit lowers, and `C` is the system it lowers to.

## What they do not cover

* Completeness: that a transfer the relation holds of has a satisfying witness. The reduction's
  witness encoding is a placeholder.
* That the circuit lowers for concrete tables. That is checked by running the lowering, not
  proved.
* The signature hash. It is part of the public input and no constraint reads it: the proof's
  transcript binds it, as the specification says.

## The decoded transfer

The transfer is chosen classically from the program's soundness, which states that a transfer
exists: the points and the `rho` of each note are quantified there, not computed from the
handles. So the reduction is not computable, and `sound` is no more than the statement that a
satisfying witness implies a transfer exists.
-/

namespace Circuits.RecoveryJoinSplit

open R1CS (ChipSystem)
open Arithmetization Gadgets.JoinSplit
open _root_.RecoveryJoinSplit (Parameters)

-- The specification's relation stays a name: nothing here computes it.
attribute [local irreducible] _root_.RecoveryJoinSplit.opens

open Classical in
/-- The transfer that witness `W` of `C`, on public input `pub`, holds: one that the program's
values hold with their statement, chosen classically where there is one. -/
noncomputable def extract (p : Parameters) (T : Tables) (C : ChipSystem)
    (pub : R1CS.PublicInput C.publicWords) (W : R1CS.Witness C.wordLog) :
    Option _root_.RecoveryJoinSplit.Transfer :=
  if h : ProgramHolds p (assembledVal (program T) publics
      ⟨vectorBits (circuit T) C W, publicBits C pub⟩) (handles T) then
    some (Classical.choose (Classical.choose_spec h))
  else none

/-- The reduction from the Recovery JoinSplit statement to the chip system `C`. Completeness is
not covered here, so the witness encoding is a placeholder. -/
noncomputable def reduction (p : Parameters) (T : Tables) (C : ChipSystem) :
    R1CS.Reduction C.toSystem _root_.RecoveryJoinSplit.Statement
      _root_.RecoveryJoinSplit.Transfer where
  encodePublic  := encodePublic C
  encodeWitness := fun _ _ _ => 0
  decodeWitness := fun s W => extract p T C (encodePublic C s) W

/-- **Soundness of the Recovery JoinSplit circuit.** For parameters whose points are on the
curve, tables that are those parameters', and every chip system `C` the circuit lowers to, every
witness that satisfies `C` on the encoding of statement `s` decodes to a transfer that the
Recovery JoinSplit relation holds of with `s`. -/
theorem sound {T : Tables} {p : Parameters} (hp : OnCurve p) (hT : TablesFor T p)
    (C : ChipSystem) (hC : (circuit T).lower = some C) :
    (reduction p T C).Sound (fun s t => _root_.RecoveryJoinSplit.opens p s t) := by
  intro s (W : R1CS.Witness C.wordLog) hsat
  obtain ⟨hlog, hpubs⟩ := assemble_sound (program T) publics hC (encodePublic C s) W hsat
  have hpw := publicWords_eq T hC
  -- The environment the witness gives.
  let env := assembledVal (program T) publics
    ⟨vectorBits (circuit T) C W, publicBits C (encodePublic C s)⟩
  rw [← handles_eq] at hpubs
  have hholds : ProgramHolds p env (handles T) := by
    rw [handles_eq]; exact program_sound hp hT {} env hlog
  -- Public value `j`'s bits are public word `j`'s, those of `s`'s number `j`.
  have hbits : ∀ j < 33, ∀ row < 64,
      publicBits C (encodePublic C s) j row = (publicNat s j).testBit row := by
    intro j hj row hrow
    simp only [publicBits, hpw, hj, ↓reduceDIte, encodePublic, BitVec.getLsbD_ofNat, hrow,
      decide_true, Bool.true_and]
  have hpublicBits : PublicBits env s := fun j hj row hrow => hbits j hj row hrow
  have hpublics : PublicsHold env (handles T) s := by
    intro j t ht row hw hrow
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ht
    have := congrArg (·.getLsbD row) (hpubs j hj)
    simp only [getLsbD_toWord, hw, decide_true, Bool.true_and] at this
    exact this.symm.trans (hbits j (by rw [length_publics] at hj; exact hj) row hrow)
  -- The statement the program's values hold is `s`.
  obtain ⟨hopens, hanchor, hnullifier₀, hnullifier₁, hcommitment₀, hcommitment₁, hnet,
    hsigHash⟩ := Classical.choose_spec (Classical.choose_spec hholds)
  have hstatement := statement_eq hpublicBits hpublics hanchor hnullifier₀ hnullifier₁
    hcommitment₀ hcommitment₁ hnet hsigHash
  have hsame : ∀ s' t, _root_.RecoveryJoinSplit.opens p s' t → s' = s →
      _root_.RecoveryJoinSplit.opens p s t := fun _ _ h e => e ▸ h
  exact ⟨Classical.choose (Classical.choose_spec hholds), dite_eq_left hholds,
    hsame _ _ hopens hstatement⟩

/-- **A statement with a satisfying witness is valid.** For every chip system `C` the circuit
lowers to, a statement on whose encoding some witness satisfies `C` admits a transfer. -/
theorem valid_of_satisfies {T : Tables} {p : Parameters} (hp : OnCurve p) (hT : TablesFor T p)
    (C : ChipSystem) (hC : (circuit T).lower = some C)
    (s : _root_.RecoveryJoinSplit.Statement) (W : R1CS.Witness C.wordLog)
    (hsat : C.Satisfies (encodePublic C s) W) : _root_.RecoveryJoinSplit.valid p s := by
  obtain ⟨t, -, hopens⟩ := sound hp hT C hC s W hsat
  exact ⟨t, hopens⟩

end Circuits.RecoveryJoinSplit

