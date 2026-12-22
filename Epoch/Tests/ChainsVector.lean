import Epoch.Spec.Chains

/-!
# A chains test vector

The specification's `Relation` against an independent implementation, on one signature. The
seed and the message are the first 16 bytes of `BLAKE3("seed")` and of `BLAKE3("message")`,
chain `i`'s value the first 16 bytes of `BLAKE3("value i")`, each written here as its
little-endian words, and the leaf is `0x1234`. The counter, 80, is the first for which the
digits are 0, 1, 2 and 3 in some order, so that a chain is entered at every position. The key
was computed for these inputs by an independent implementation, in Rust, with the `blake3`
crate's keyed hash on bytes, and any implementation can recompute it from them.

The BLAKE3 vectors test the hash; this tests what is around it: the addresses' words, the
tweaked hash's key and lengths, the digits' bits, and which steps a chain takes from its digit.
It is a test of the specification, run by compiled evaluation, not a proof.
-/

namespace Examples.Chains.Vector

/-- The statement: the seed, the message and the key. -/
def statement : Statement where
  seed := #v[0x54c16e60, 0x714e63e4, 0xb667bcc6, 0x19174461]
  message := #v[0xda66d74b, 0xf276dbba, 0x873bb146, 0xcaee097e]
  key := #v[0x9e1ae81c, 0x8b4524de, 0x7361f349, 0x93f6463d,
    0x2ccf1fd4, 0x2d2d651f, 0x8206b170, 0x87bb889e]

/-- The signature: its leaf, its counter and each chain's value. -/
def signature : Signature where
  leaf := 0x1234
  counter := 80
  values := #v[
    #v[0x81095320, 0x4b25da8b, 0x7186b258, 0xab12cdcc],
    #v[0xe438b97b, 0xcf5afa4f, 0x08379130, 0x8d361066],
    #v[0xf8a04ed7, 0x36baa689, 0x0e7e2ac6, 0x2ca2ed0c],
    #v[0xf9c2542e, 0xf537f8f6, 0x8fd39d5e, 0x070eee07]]

/-- Whether the relation holds is computed. -/
instance (x : Statement) (w : Signature) : Decidable (Relation x w) := by
  unfold Relation
  infer_instance

#guard (digits statement signature).toList.map (·.toNat) == [3, 2, 1, 0]
#guard decide (Relation statement signature)
#guard !decide (Relation { statement with key := statement.key.set 0 0 } signature)

/-- The signature with another counter, whose digits do not sum to what they must. -/
def otherCounter : Signature := { signature with counter := 0 }

/-- The key the chains' ends of `w` hash to: the relation's second part, for a statement that
fails the first alone. -/
def keyOf (x : Statement) (w : Signature) : Vector Blake3.Word 8 :=
  tweak x.seed (addressWords 5 w.leaf 0 0)
    ((List.ofFn fun i : Fin chains =>
      (chainEnd x.seed w.leaf i.val (digits x w)[i].toNat w.values[i]).toList).flatten) 64

-- Digits of another sum are refused, though the chains' ends hash to the key.
#guard ((digits statement otherCounter).toList.map (·.toNat)).sum != digitSum
#guard keyOf statement signature == statement.key
#guard !decide (Relation { statement with key := keyOf statement otherCounter } otherCounter)

-- The public input: the seed, the message, then the key, a pair of words to a public word.
#guard (List.ofFn fun j : Fin 8 => (encodePublic statement j).toNat) ==
  [0x714e63e454c16e60, 0x19174461b667bcc6, 0xf276dbbada66d74b, 0xcaee097e873bb146,
    0x8b4524de9e1ae81c, 0x93f6463d7361f349, 0x2d2d651f2ccf1fd4, 0x87bb889e8206b170]

end Examples.Chains.Vector
