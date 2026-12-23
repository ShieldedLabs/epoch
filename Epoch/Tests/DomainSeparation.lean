import Epoch.Spec.Transaction.Tree
import Epoch.Spec.Chains

/-!
# Domain keys and tweakable-hash keys

The specifications keep the domain-separated hash apart from the signature's tweakable hash by
the last two bytes of their keys: no domain key ends in two zero bytes, and every tweakable-hash
key does, since its hash address ends `0x0000` (`specs/statements/transaction`,
"Domain-separated hash"; `specs/signature`, "Hashing" and "Tweakable hash"). So no key of one
is a key of the other, whatever public seed a prover chooses.

This tests the first over every domain the specifications name: `nk`, `ivk`, `apk`, `cm`,
`node.0` to `node.31`, `sig.seed`, `sig.prf` and `sig.pkseed`; and the second over a sample of
the chains example's hash addresses (`Examples.Chains.addressWords`). It is a test of the
specification, run by compiled evaluation, not a proof.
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

/-- A sample of hash addresses: every type, and leaves and fields at their extremes and in
between. -/
def addresses : List (Vector Blake3.Word 4) :=
  (List.range 9).flatMap fun type => [0, 1, 0x1234, 0xffff].flatMap fun leaf =>
    [0, 1, 0xffff].flatMap fun a => [0, 1, 0x12345678, 0xffffffff].map fun b =>
      Examples.Chains.addressWords type leaf a b

-- Every one ends in 16 zero bits, so the key it ends, after the seed's 4 words, does.
#guard addresses.length == 432
#guard addresses.all fun adrs => adrs[3] >>> 16 == 0

end Transaction.DomainSeparation
