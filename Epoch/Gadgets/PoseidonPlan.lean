import Epoch.Spec.Poseidon

/-!
# Poseidon's partial rounds in a basis where they share one matrix

A partial round takes `v` to `M (S(v₀ + k₀), v₁ + k₁, v₂ + k₂)`, for the S-box `S(x) = x^5`.
Carry `w = T v` for `T` a block-diagonal matrix of a number `γ` and a 2 by 2 block `A`. Since
`S(γ x) = γ^5 S(x)`, the round in `w` is
`w ↦ N (S(w₀ + (T k)₀), w₁ + (T k)₁, w₂ + (T k)₂)` for any `N` with
`N diag(γ^5, A) = T M`. `γ` and `A` are chosen so that `N` has a row `(1, 0, ·)`, a row
`(0, 1, ·)` and a small entry: one chip then checks every partial round, with a row that starts
with one (`Gadgets.PowerRound`). The state enters the basis after the first four full rounds and
leaves it before the last four.

`T`, its inverse and `N` are data here, computed as ShieldedLabs/epoch-joinsplit's `Fixed.plan`
does. What makes them right is a few identities the kernel checks, from which the permutation in
the basis is the specification's (`planned_eq_permute`, in the `curve` package).
-/

namespace Poseidon.Plan

open Pallas

/-- `T`, by rows: the basis the partial rounds run in. -/
def basisEntries : Array Nat := #[
    0x3eb1d419dc3cf634c9dbcb2bba8b52f840240b41e456c477ae3876a254a9da2, 0x0,
    0x0, 0x0,
    0x34154846c51a567dd0711e7622a748b7d6865a76e63bf2e13f64c5b832239c62,
    0xd267f8630bdaded4951cce62ed90f7c3589fddcc3829c70a1f08c692d79d7b1,
    0x0, 0x9f76bf4d6596dbc266c080d1d75f6664d3137e9b80c86b73588528b925d4b,
    0x28e73dced5567aa817c8f139cd47b23c2594575910ceec95d58b61084e62853f]

/-- The inverse of `T`, by rows. -/
def unbasisEntries : Array Nat := #[
    0x1f28b5c92428cc7d50cd8cf83fade5aaf289e0dcc6ed54cbb2ca982c1abf9a84, 0x0,
    0x0, 0x0,
    0x19cf1dd1ad16f20f36db93607ed72727f098e7881d9ffb16d362529dfbab1d5b,
    0x201befd78cd0d7be9f9bd04ecc4e4d764030ce18583e43acf0749e233d5cc781,
    0x0, 0x1643d44faea9f8e52a42ff26e3b53b95dd1bcc14f7dfd050eb36a84e892be165,
    0x1751ca2ec34b02fa124e41340ca44699517e32166d5450d38cb48323c44d1cc1]

/-- `N`, by rows: the partial rounds' matrix in the basis. -/
def mixEntries : Array Nat := #[
    0x38251de0b359db59ab200797b9aa5c3db571934cad1bf784f5e87fb50d1a6caf, 0x5,
    0x12e4801d4b7b3b0ffd1e77f4e423b3ffece101ba79f51162f1d07b38a46a65bb, 0x1,
    0x0, 0xb07cee1212b2d9323d0caadb7cd133d106c800869edaa0c0edf8cb388af8174,
    0x0, 0x1,
    0x21c2456202ab3c150547303f63b5ac36cc38c99a3208e3e1bc58d33a34ecd91e]

/-- Entry `(i, j)` of `T`. -/
def basis (i j : Nat) : Base := field (basisEntries.getD (3 * i + j) 0)

/-- Entry `(i, j)` of the inverse of `T`. -/
def unbasis (i j : Nat) : Base := field (unbasisEntries.getD (3 * i + j) 0)

/-- Entry `(i, j)` of `N`. -/
def mix (i j : Nat) : Base := field (mixEntries.getD (3 * i + j) 0)

/-- A partial round in the basis: add the round's constants in the basis, the S-box on the
first element, the matrix `N`. -/
def plannedRound (r : Nat) (w : State) : State :=
  let x := add w (apply basis (roundConstant r))
  apply mix #v[sbox x[0], x[1], x[2]]

/-- `n` partial rounds in the basis, from round `r`. -/
def plannedRounds : Nat → Nat → State → State
  | 0, _, w => w
  | n + 1, r, w => plannedRounds n (r + 1) (plannedRound r w)

/-- The permutation with its partial rounds in the basis. -/
def planned (s : State) : State :=
  fullRounds 4 60 (apply unbasis (plannedRounds 56 4 (apply basis (fullRounds 4 0 s))))

end Poseidon.Plan
