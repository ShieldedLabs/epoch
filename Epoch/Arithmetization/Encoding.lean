import Epoch.Arithmetization.Log
import Epoch.Arithmetization.Lowering

/-!
# Encoding a witness

What witness generation computes, as definitions a reduction can use: from bits for a program's
private inputs, the environment its log computes call by call (`computedEnv`), the assignment that
gives the assembled circuit's invocations their calls' vectors (`assignmentOf`), and the witness
and public input that hold it where lowering's layout puts each bit (`Circuit.encodeWitness`,
`encodePublicBits`). `Epoch/Proofs/Arithmetization/AssemblyCompleteness.lean` proves that they
satisfy the lowered circuit (`assemble_complete`). These define the witness a reduction encodes;
`Arithmetization.Witness` computes the same on machine words, unproved.
-/

namespace Arithmetization

open R1CS

/-! ## The computed environment -/

/-- The bits a call with `inputs` passes for its input vector `id`, in `env`. -/
def inputBits (env : Env) (segments : List Segment) (inputs : Values segments) : Nat → Bits :=
  fun id => match ((Segment.flatten segments).zip inputs.terms).find? (·.1.1 == id) with
    | some (_, t) => t.eval env
    | none => fun _ => false

mutual
/-- `env` after entry `e`: a call's vectors are what its chip computes from what it passes. -/
def Entry.compute (env : Env) : Entry → Env
  | .privateInput .. => env
  | .call T k inputs => fun
    | .call k' id =>
      if k' = k then T.chip.compute (inputBits env T.interface.inputs inputs) id
      else env (.call k' id)
    | .privateInput id => env (.privateInput id)
  | .composite _ entries => Entry.computeAll env entries

/-- `env` after `entries`, in order. -/
def Entry.computeAll (env : Env) : List Entry → Env
  | [] => env
  | e :: es => Entry.computeAll (e.compute env) es
end

/-- The environment of private inputs `privates`, with no calls yet. -/
def privatesEnv (privates : Nat → Bits) : Env
  | .privateInput id => privates id
  | .call .. => fun _ => false

/-- The environment witness generation computes for program `program` from private inputs
`privates`. -/
def computedEnv {α : Type} (program : CircuitM α) (privates : Nat → Bits) : Env :=
  Entry.computeAll (privatesEnv privates) (program {}).2.2

/-! ## Encoding an assignment -/

/-- The region and invocation of `C` whose words hold word `u`, the first if any. -/
def ownerOf (C : ChipSystem) (u : Nat) : Option (Nat × Nat) :=
  (List.range C.regions.size).findSome? fun r =>
    match C.regions[r]? with
    | some reg =>
      if reg.wordBase ≤ u ∧ u < reg.wordEnd then some (r, (u - reg.wordBase) / reg.chip.numWords)
      else none
    | none => none

/-- The bit an invocation's column `q` holds under assignment `a`: the bit of the committed
vector whose columns hold it, if any. -/
def columnValue (S : Circuit) (a : Assignment) (r inv q : Nat) : Bool :=
  let chip := (S.regions[r]!).chip
  ((List.range chip.committedWidths.length).findSome? fun id =>
    if chip.column id ≤ q ∧ q < chip.column id + chip.committedWidths.getD id 0 then
      some (a.vec ⟨r, inv, id⟩ (q - chip.column id))
    else none).getD false

/-- The witness of `C`, lowered from `S`, holding assignment `a`: each invocation vector's bits at
its columns. -/
def Circuit.encodeWitness (S : Circuit) (C : ChipSystem) (a : Assignment) : Witness C.wordLog :=
  fun u => pack64 fun lane => match ownerOf C u.val with
    | some (r, inv) => match C.regions[r]? with
      | some reg => columnValue S a r inv ((u.val - reg.wordBase - inv * reg.chip.numWords) * 64 +
          lane.val)
      | none => false
    | none => false

/-- The public input of `C` holding assignment `a`'s public bits. -/
def encodePublicBits (C : ChipSystem) (a : Assignment) : PublicInput C.publicWords :=
  fun j => pack64 fun i => a.pubBits j i

/-- The assignment of environment `env` to the assembled circuit `F`: each invocation vector holds
its call's bits, except that one a private input lives in holds the private input's, and each
public value holds its term's bits below its width. -/
def assignmentOf (F : CircuitBuilder) (H : Homes) (env : Env) (ts : List Term) : Assignment where
  vec v := match (List.range F.privateInputs.size).find? (fun pid => F.home? pid == some v) with
    | some pid => env (.privateInput pid)
    | none => match H.toList.findIdx? (· == (v.region, v.invocation)) with
      | some k => env (.call k v.committed)
      | none => fun _ => false
  pubBits j := fun i => match ts[j]? with
    | some t => decide (i < t.width) && t.eval env i
    | none => false

/-- The witness of a program's lowered circuit, from private inputs `privates`: the environment
witness generation computes, as the assembled circuit's assignment, encoded. -/
def assembledWitness {α : Type} (program : CircuitM α) (publics : α → List Term)
    (C : R1CS.ChipSystem) (privates : Nat → Bits) : R1CS.Witness C.wordLog :=
  (assemble program publics).encodeWitness C
    (assignmentOf (assembled program publics).1 (assembled program publics).2
      (computedEnv program privates) (publics (program {}).1))

/-- The public input of a program's lowered circuit, from private inputs `privates`: each public
term's bits in the environment witness generation computes. -/
def assembledPublic {α : Type} (program : CircuitM α) (publics : α → List Term)
    (C : R1CS.ChipSystem) (privates : Nat → Bits) : R1CS.PublicInput C.publicWords :=
  encodePublicBits C
    (assignmentOf (assembled program publics).1 (assembled program publics).2
      (computedEnv program privates) (publics (program {}).1))

end Arithmetization
