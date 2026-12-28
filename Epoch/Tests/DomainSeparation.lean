import Epoch.Spec.Transaction.Tree

/-!
# Domain keys and tweakable-hash keys

The specifications keep the domain-separated hash apart from the signature's tweakable hash by
the last two bytes of their keys: no domain key ends in two zero bytes, and every tweakable-hash
key does, since its hash address ends `0x0000` (`specs/statements/transaction`,
"Domain-separated hash"; `specs/signature`, "Hashing" and "Tweakable hash"). So no key of one
is a key of the other, whatever public seed a prover chooses.

This tests the first over every domain the specifications name: `nk`, `ivk`, `apk`, `cm`,
`node.0` to `node.31`, `sig.seed`, `sig.prf` and `sig.pkseed`. No tweakable hash is specified in
Lean here, so the second is not tested. It is a test of the specification, run by compiled
evaluation, not a proof.
-/

namespace Transaction.DomainSeparation

/-- Every domain name the specifications use. -/
def domains : List String :=
  ["nk", "ivk", "apk", "cm", "sig.seed", "sig.prf", "sig.pkseed"] ++
    (List.range 32).map nodeDomain

#guard domains.length == 39

-- No domain key ends in two zero bytes, as bytes and as the words the hash takes.
#guard domains.all fun name => (domainKey name)[30] != 0 || (domainKey name)[31] != 0
#guard domains.all fun name => (Blake3.keyWords (domainKey name))[7] >>> 16 != 0

end Transaction.DomainSeparation
