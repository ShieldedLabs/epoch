import EpochCurve.RecoveryJoinSplitPublic
import Epoch.Proofs.Spec.Orchard

/-!
# The Recovery JoinSplit circuit is sound for Orchard's parameters

Orchard's parameters meet the two hypotheses of the circuit's soundness: their points are on
the curve (`onCurve_orchard`) and their Sinsemilla hashes can be defined
(`sinsemillaDefined_orchard`), both from the kernel's evaluation of the literal data in
`Epoch/Proofs/Spec/Orchard.lean`. So for Orchard a statement with a satisfying witness is valid
with no hypothesis on the parameters (`Circuits.RecoveryJoinSplit.valid_of_satisfies_orchard`),
and bytes on whose public input the circuit's system is satisfiable are the encoding of a valid
statement (`Circuits.RecoveryJoinSplit.valid_of_satisfies_bytes_orchard`).
-/

namespace Gadgets.JoinSplit

open RecoveryJoinSplit.Orchard

/-- **Orchard's points are points of the curve.** The generators' fact is given with `@`, as it
stands: elaborated as an application, Lean reduces `parameters.sinsemilla m` at a variable `m`,
which counts the 1024 literal generators and passes its recursion limit. -/
theorem onCurve_orchard : OnCurve parameters where
  spendGenerator := points_onCurve.1
  nullifierGenerator := points_onCurve.2.1
  ivkBlinder := points_onCurve.2.2.1
  noteBlinder := points_onCurve.2.2.2.1
  qIvk := points_onCurve.2.2.2.2.1
  qNote := points_onCurve.2.2.2.2.2
  sinsemilla := @sinsemilla_onCurve

/-- **Orchard's Sinsemilla hashes can be defined.** -/
theorem sinsemillaDefined_orchard : SinsemillaDefined parameters where
  generators := sinsemilla_finite
  qIvk := qIvk_firstDefined
  qNote := qNote_firstDefined

end Gadgets.JoinSplit

namespace Circuits.RecoveryJoinSplit

open Arithmetization Gadgets.JoinSplit

/-- **For Orchard, a statement with a satisfying witness is valid**: for every chip system the
circuit with the tables of Orchard's parameters lowers to, a witness that satisfies the system
on a statement's encoding shows that the statement admits a transfer. -/
theorem valid_of_satisfies_orchard (C : R1CS.ChipSystem)
    (hC : (circuit (Tables.ofParameters _root_.RecoveryJoinSplit.Orchard.parameters)).lower =
      some C)
    (s : _root_.RecoveryJoinSplit.Statement) (W : R1CS.Witness C.wordLog)
    (hsat : C.Satisfies (encodePublic C s) W) :
    _root_.RecoveryJoinSplit.valid _root_.RecoveryJoinSplit.Orchard.parameters s :=
  valid_of_satisfies_ofParameters onCurve_orchard sinsemillaDefined_orchard C hC s W hsat

/-- **For Orchard, bytes with a satisfying witness are a valid statement's**: for every chip
system the circuit with the tables of Orchard's parameters lowers to, if some witness satisfies
the system on the public input of 200 bytes, those bytes are the encoding of a statement that
admits a transfer. The one hypothesis left is that the circuit lowers. -/
theorem valid_of_satisfies_bytes_orchard (C : R1CS.ChipSystem)
    (hC : (circuit (Tables.ofParameters _root_.RecoveryJoinSplit.Orchard.parameters)).lower =
      some C)
    (bytes : List _root_.RecoveryJoinSplit.Byte) (hbytes : bytes.length = 200)
    (W : R1CS.Witness C.wordLog) (hsat : C.Satisfies (publicOfBytes C bytes) W) :
    ∃ s : _root_.RecoveryJoinSplit.Statement, s.encode = bytes ∧
      _root_.RecoveryJoinSplit.valid _root_.RecoveryJoinSplit.Orchard.parameters s :=
  valid_of_satisfies_bytes_ofParameters onCurve_orchard sinsemillaDefined_orchard C hC bytes
    hbytes W hsat

end Circuits.RecoveryJoinSplit
