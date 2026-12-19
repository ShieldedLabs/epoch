import Epoch.Spec.Orchard

/-!
# The check of one of Orchard's Sinsemilla generators

What the Recovery JoinSplit's soundness needs of each of Sinsemilla's generators, as one check
the kernel evaluates on the literal coordinates (`generatorDefined`). The modules beside this
one evaluate it on the 1024 generators, 256 to a module so that each stays small;
`Epoch/Proofs/Spec/Orchard.lean` collects them.
-/

namespace Pallas

/-- Whether a point is on the curve can be computed. -/
instance Point.decidableOnCurve : (P : Point) → Decidable P.onCurve
  | .identity => isTrue trivial
  | .affine x y => inferInstanceAs (Decidable (y * y = x * x * x + field 5))

end Pallas

namespace RecoveryJoinSplit.Orchard

open Pallas

/-- The generator with coordinates `pair` is a point of the curve, and from each of Orchard's
two Sinsemilla start points the two additions of a first digit with this generator are defined:
the start point and the generator have different `x`, and so have their sum and the start
point. -/
def generatorDefined (pair : Nat × Nat) : Bool :=
  decide (affine pair).onCurve &&
    Sequential.distinctX parameters.qIvk (affine pair) &&
    Sequential.distinctX (parameters.qIvk.add (affine pair)) parameters.qIvk &&
    Sequential.distinctX parameters.qNote (affine pair) &&
    Sequential.distinctX (parameters.qNote.add (affine pair)) parameters.qNote

end RecoveryJoinSplit.Orchard
