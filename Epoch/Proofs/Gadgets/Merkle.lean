import Epoch.Gadgets.Merkle
import Epoch.Proofs.Gadgets.Compression
import Epoch.Proofs.Gadgets.Swap

/-!
# Merkle nodes and paths are the statement's

`node_spec`: a node's words are the keyed hash of its children's, in the order its bit says.
`notePath_spec`: a path's root's bytes are the transaction statement's Merkle root above the
leaf's bytes, with the siblings and bits the path's calls hold.
-/

namespace Gadgets.Blake3

open Arithmetization

/-! ## Blocks of two digests -/

theorem getD_halves (x y : Vector (BitVec 32) 8) {j : Nat} (hj : j < 16) :
    (x.toList ++ y.toList).getD j 0 = if h : j < 8 then x[j] else y[j - 8]'(by omega) := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left (by simpa using h)]; simp [h]
  · rename_i h
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show j - 8 < 8 from by omega]

/-- The block of two digests is the block of their words. -/
theorem halves_eq_block (x y : Vector (BitVec 32) 8) :
    halves x y = _root_.Blake3.block (x.toList ++ y.toList) := by
  simp only [halves]
  apply Vector.ext; intro j hj
  simp only [_root_.Blake3.block, Vector.getElem_ofFn, getD_halves x y hj]

/-! ## Merkle nodes -/

/-- The node above `left` and `right` under `key`: the keyed hash of the 64 bytes. -/
def keyedNode (key left right : Vector (BitVec 32) 8) : Vector (BitVec 32) 8 :=
  _root_.Blake3.hashWords key _root_.Blake3.KEYED_HASH (left.toList ++ right.toList) 64

/-- A node is one compression. -/
theorem keyedNode_eq (key left right : Vector (BitVec 32) 8) :
    keyedNode key left right =
      _root_.Blake3.chainingValue key (_root_.Blake3.block (left.toList ++ right.toList)) 0 64#32
        (BitVec.ofNat 32 nodeFlags) := by
  rw [keyedNode, _root_.Blake3.hashWords_eq_foldl _ _ _ _ (by decide)]
  simp [_root_.Blake3.blockCount, _root_.Blake3.chunkStep, nodeFlags]

theorem wordsOf_halves (env : Env) (x y : Vector (Value 32) 8) :
    wordsOf env (halves x y) = halves (wordsOf env x) (wordsOf env y) := by
  refine Vector.ext fun j hj => ?_
  rw [getElem_wordsOf]
  simp only [halves, Vector.getElem_ofFn]
  by_cases h : j < 8
  · simp only [h, ↓reduceDIte]; rfl
  · simp only [h, ↓reduceDIte]; rfl

/-- What a Merkle node means: the node above the child and the sibling under the key, in the
order the bit says. -/
def nodeWords (inputs : Wires.Meaning NodeInputs) : Vector (BitVec 32) 8 :=
  let (key, child, sibling, bit) := inputs
  if bit.getLsbD 0 then keyedNode key sibling child else keyedNode key child sibling

/-- **The Merkle node program**: its result is the node its inputs mean. -/
theorem node_spec (inputs : NodeInputs) :
    Spec (node inputs) fun out env => Wires.read env out = nodeWords (Wires.read env inputs) := by
  obtain ⟨key, child, sibling, bit⟩ := inputs
  unfold node
  refine Spec.seq (swap_spec bit child sibling) fun swapped =>
    (compress_spec _).mono fun r env h hswap => ?_
  have hbit : (wordOf env bit).getLsbD 0 = bit.term.eval env 0 := by simp
  show wordsOf env r = if (wordOf env bit).getLsbD 0 then
      keyedNode (wordsOf env key) (wordsOf env sibling) (wordsOf env child)
    else keyedNode (wordsOf env key) (wordsOf env child) (wordsOf env sibling)
  rw [show wordsOf env r = _ from h, hbit]
  simp only [compressWords, Wires.read]
  show _root_.Blake3.chainingValue (wordsOf env key) (wordsOf env (halves swapped.1 swapped.2))
      (wordOf env (Value.constant 64 0)) (wordOf env (Value.constant 32 64))
      (wordOf env (Value.constant 32 nodeFlags)) = _
  rw [wordsOf_halves, halves_eq_block, wordOf_constant, wordOf_constant, wordOf_constant]
  have hleft : wordsOf env swapped.1 =
      if bit.term.eval env 0 then wordsOf env sibling else wordsOf env child := by
    apply Vector.ext; intro i hi
    have := (hswap ⟨i, hi⟩).1
    cases hb : bit.term.eval env 0 <;> simpa [hb] using this
  have hright : wordsOf env swapped.2 =
      if bit.term.eval env 0 then wordsOf env child else wordsOf env sibling := by
    apply Vector.ext; intro i hi
    have := (hswap ⟨i, hi⟩).2
    cases hb : bit.term.eval env 0 <;> simpa [hb] using this
  rw [hleft, hright]
  cases bit.term.eval env 0 <;> simp [keyedNode_eq]

/-- One layer of a Merkle root over words: the node above `node` and the sibling, in the order
the bit says. -/
def layerStep (node : Vector (BitVec 32) 8)
    (layer : Vector (BitVec 32) 8 × Vector (BitVec 32) 8 × Bool) : Vector (BitVec 32) 8 :=
  if layer.2.2 then keyedNode layer.1 layer.2.1 node else keyedNode layer.1 node layer.2.1

/-- A node's bytes are BLAKE3 `keyed_hash` of its children's bytes, under the key's. -/
theorem digest_keyedNode (key : Vector _root_.Blake3.Byte 32) (left right : Vector (BitVec 32) 8) :
    _root_.Blake3.digest (keyedNode (_root_.Blake3.keyWords key) left right) =
      _root_.Blake3.keyedHash key
        ((_root_.Blake3.digest left).toList ++ (_root_.Blake3.digest right).toList) := by
  rw [_root_.Blake3.toList_digest, _root_.Blake3.toList_digest, ← List.flatMap_append,
    _root_.Blake3.keyedHash_flatMap]
  simp [keyedNode]

/-- The tree's layers from height `l`, each a key, sibling and bit, hash `x` to the Merkle root
from there, in bytes, if each key is its layer's and each bit is its position's. -/
theorem foldl_layers (pos : Nat) :
    ∀ (layers : List (Vector (BitVec 32) 8 × Vector (BitVec 32) 8 × Bool)) (l : Nat)
      (x : Vector (BitVec 32) 8),
      (∀ i (h : i < layers.length),
        layers[i].1 = _root_.Blake3.keyWords
          (Transaction.domainKey (Transaction.nodeDomain (l + i))) ∧
        layers[i].2.2 = pos.testBit (l + i)) →
      _root_.Blake3.digest (layers.foldl layerStep x) =
        Transaction.merkleRootFrom l (_root_.Blake3.digest x) pos
          (layers.map fun layer => _root_.Blake3.digest layer.2.1)
  | [], _, _, _ => rfl
  | (key, sibling, bit) :: rest, l, x, h => by
    obtain ⟨hk, hb⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hk hb
    subst hk hb
    rw [List.foldl_cons, List.map_cons, Transaction.merkleRootFrom, foldl_layers pos rest (l + 1)]
    · cases pos.testBit l <;> simp [layerStep, digest_keyedNode, Transaction.nodeHash]
    · intro i hi
      have := h (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- A domain key's words are its key words. -/
theorem wordsOf_domainKeyValues (env : Env) (name : String) :
    wordsOf env (domainKeyValues name) =
      _root_.Blake3.keyWords (_root_.Transaction.domainKey name) := by
  apply Vector.ext; intro i hi
  simp [wordsOf, domainKeyValues, wordOf_constant]

/-- **One layer of a Merkle path.** The node's words are the layer above the child's, with the
sibling and bit the call holds: the call rule, of the node program's specification. -/
theorem merkleStep_spec (key child : Vector (Value 32) 8) :
    Spec (merkleStep key child) fun r env => wordsOf env r.2 =
      layerStep (wordsOf env child) (wordsOf env key, wordsOf env r.1.1, r.1.2.term.eval env 0) := by
  unfold merkleStep
  refine Spec.seq (callWhere_spec_args (I := NodeInputs) (O := Vector (Value 32) 8)
    (program := node) (R := fun i o => o = nodeWords i) node_spec _ _)
    fun ⟨⟨_, _, sibling, bit⟩, out⟩ => Spec.pure fun env hout => ?_
  have hbit : (wordOf env bit).getLsbD 0 = bit.term.eval env 0 := by simp
  show wordsOf env out = if bit.term.eval env 0 then
      keyedNode (wordsOf env key) (wordsOf env sibling) (wordsOf env child)
    else keyedNode (wordsOf env key) (wordsOf env child) (wordsOf env sibling)
  rw [← hbit, show wordsOf env out = _ from hout]
  rfl

/-- The layers of a path, as words: each a key, a sibling and a bit. -/
def layersOf {n : Nat} (env : Env) (keys : Vector (Vector (Value 32) 8) n)
    (path : Vector (Vector (Value 32) 8 × Value 1) n) :
    List (Vector (BitVec 32) 8 × Vector (BitVec 32) 8 × Bool) :=
  List.ofFn fun l : Fin n =>
    (wordsOf env keys[l], wordsOf env path[l].1, path[l].2.term.eval env 0)

/-- **A Merkle path, as words.** The root's words are the leaf's, hashed up the layers. -/
theorem merklePath_words {n : Nat} (keys : Vector (Vector (Value 32) 8) n)
    (leaf : Vector (Value 32) 8) :
    Spec (merklePath keys leaf) fun r env =>
      wordsOf env r.2 = (layersOf env keys r.1).foldl layerStep (wordsOf env leaf) := by
  unfold merklePath layersOf
  exact (Spec.chainM (step := fun l node => merkleStep keys[l] node)
    (fun node env => wordsOf env node) layerStep
    (fun l layer env => (wordsOf env keys[l], wordsOf env layer.1, layer.2.term.eval env 0))
    (fun _ _ _ => True) (fun l node => (merkleStep_spec keys[l] node).mono fun _ _ h => ⟨h, trivial⟩)
    leaf).mono fun _ _ h => h.1

/-- **A path of the note commitment tree.** The root's bytes are the transaction statement's
Merkle root above the leaf's bytes, with the siblings' bytes as the path, at any position
whose bits are the path's. -/
theorem notePath_spec (n : Nat) (leaf : Vector (Value 32) 8) :
    Spec (notePath n leaf) (fun r env => ∀ pos : Nat,
        (∀ l (h : l < n), pos.testBit l = r.1[l].2.term.eval env 0) →
        _root_.Blake3.digest (wordsOf env r.2) =
          Transaction.merkleRoot (_root_.Blake3.digest (wordsOf env leaf)) pos
            (List.ofFn fun l : Fin n => _root_.Blake3.digest (wordsOf env r.1[l].1))) :=
  (merklePath_words (nodeKeys n) leaf).mono fun r env h pos hbits => by
    rw [h, Transaction.merkleRoot, foldl_layers pos _ 0]
    · simp [layersOf, List.map_ofFn, Function.comp_def]
    · intro i hi
      simp only [layersOf, List.length_ofFn] at hi
      simp [layersOf, nodeKeys, wordsOf_domainKeyValues, hbits i hi]

/-! ## An honest prover can run them -/

/-- **An honest prover can run the Merkle node program**, on inputs in scope. -/
theorem node_honest (inputs : NodeInputs) {c : Counters} {pre : Env → Prop}
    (hin : Wires.Below c inputs) :
    Honest (node inputs) c pre (fun r c' => Wires.Below c' r) fun _ _ => True := by
  obtain ⟨key, child, sibling, bit⟩ := inputs
  simp only [below_prod, below_value] at hin
  obtain ⟨hk, hc, hs, hb⟩ := hin
  unfold node
  refine Honest.seq (swap_honest bit child sibling hb hc hs) fun swapped c₁ h₁ hswapped =>
    compress_honest _ ?_
  simp only [below_prod, below_value]
  refine ⟨by scope, below_ofFn fun j => ?_, below_constant _ _ _, below_constant _ _ _,
    below_constant _ _ _⟩
  split
  · exact below_getElem hswapped.1 _ _
  · exact below_getElem hswapped.2 _ _

theorem below_nodeKeys (c : Counters) (n : Nat) (l : Nat) (h : l < n) :
    Wires.Below c (nodeKeys n)[l] :=
  below_of_getElem fun i hi => by
    simp only [nodeKeys, domainKeyValues, Vector.getElem_ofFn, Vector.getElem_map]
    exact below_constant _ _ _

/-- **One layer of a Merkle path**, holding any sibling and position bit. -/
theorem merkleStep_honest (key child : Vector (Value 32) 8) (sib : Vector (BitVec 32) 8)
    (bit : BitVec 1) {c : Counters} {pre : Env → Prop} (hk : Wires.Below c key)
    (hc : Wires.Below c child) :
    Honest (merkleStep key child) c pre
      (fun r c' => Wires.Below c' r.1 ∧ Wires.Below c' r.2)
      (fun r e => wordsOf e r.1.1 = sib ∧ wordOf e r.1.2 = bit)
      (bitsOf sib ++ [fun i => bit.getLsbD i]) := by
  unfold merkleStep
  -- What the prover gives the chip's inputs: the key, the child, and the layer.
  let given : NodeInputs :=
    (key, child, Wires.constant (α := Vector (Value 32) 8 × Value 1) (sib, bit))
  refine Honest.seq (callWhere_honest_given (I := NodeInputs) (O := Vector (Value 32) 8)
    (program := node) (P := fun _ => True) (R := fun _ _ => True)
    (ps := Wires.bits (α := Vector (Value 32) 8 × Value 1) (sib, bit))
    (node_honest _ (below_ofVectors NodeInputs)) _ _ given ?_ (fun hpos => ?_)
    fun _ _ => trivial) (fun ⟨⟨_, _, sibling, bit'⟩, out⟩ c₁ h₁ hscope =>
      Honest.pure ?_ fun e he => ?_) ?_
  · exact (below_prod _).mpr ⟨hk, (below_prod _).mpr ⟨hc, below_wiresConstant c _⟩⟩
  · -- The key and the child are given as they are; the layer is the chip's own inputs.
    -- Stated first, then given: the private inputs agree only up to computation.
    have h := argsGiven_prod (argsGiven_given hpos 0 hk)
      (argsGiven_prod (argsGiven_given hpos _ hc)
        (argsGiven_private (α := Vector (Value 32) 8 × Value 1) c.frames _ (sib, bit)))
    exact h
  · simp only [below_prod] at hscope
    obtain ⟨⟨-, -, hs, hb⟩, hout⟩ := hscope
    exact ⟨(below_prod _).mpr ⟨hs, hb⟩, hout⟩
  · have hread : (Wires.read e (sibling, bit') : Vector (BitVec 32) 8 × BitVec 1) = (sib, bit) :=
      (congrArg (fun m => m.2.2) he.1.2).trans
        (LawfulWires.read_constant (α := Vector (Value 32) 8 × Value 1) e (sib, bit))
    exact ⟨congrArg Prod.fst hread, congrArg Prod.snd hread⟩
  · show _ = ((List.ofFn fun i : Fin 8 => [fun j => sib[i].getLsbD j]).flatten ++ _) ++ []
    rw [flatten_ofFn_singleton, List.append_nil]
    rfl

/-- **A Merkle path**, holding the siblings and position bits given. -/
theorem merklePath_honest {n : Nat} (sib : Vector (Vector (BitVec 32) 8) n)
    (bit : Vector (BitVec 1) n) (keys : Vector (Vector (Value 32) 8) n)
    (leaf : Vector (Value 32) 8) {c : Counters} {pre : Env → Prop}
    (hkeys : ∀ (l : Nat) (h : l < n), Wires.Below c keys[l]) (hleaf : Wires.Below c leaf) :
    Honest (merklePath keys leaf) c pre
      (fun r c' => (∀ l : Fin n, Wires.Below c' r.1[l]) ∧ Wires.Below c' r.2)
      (fun r e => ∀ l : Fin n, wordsOf e r.1[l].1 = sib[l] ∧ wordOf e r.1[l].2 = bit[l])
      (pathInputs sib bit) := by
  unfold merklePath
  exact Honest.chainM (step := fun l node => merkleStep keys[l] node)
    (Q := fun l layer e => wordsOf e layer.1 = sib[l] ∧ wordOf e layer.2 = bit[l])
    (fun (node : Vector (Value 32) 8) c' => Wires.Below c' node)
    (fun (layer : Vector (Value 32) 8 × Value 1) c' => Wires.Below c' layer)
    (fun _ _ _ hle h => h.mono hle)
    (fun l => bitsOf sib[l] ++ [fun i => bit[l].getLsbD i]) leaf c hleaf fun l node c₁ hle hnode =>
      merkleStep_honest keys[l] node sib[l] bit[l] (by have := hkeys l l.isLt; scope) hnode

/-- **A path of the note commitment tree**, holding any siblings and position bits. -/
theorem notePath_honest {n : Nat} (sib : Vector (Vector (BitVec 32) 8) n)
    (bit : Vector (BitVec 1) n) (leaf : Vector (Value 32) 8) {c : Counters} {pre : Env → Prop}
    (hleaf : Wires.Below c leaf) :
    Honest (notePath n leaf) c pre
      (fun r c' => (∀ l : Fin n, Wires.Below c' r.1[l]) ∧ Wires.Below c' r.2)
      (fun r e => ∀ l : Fin n, wordsOf e r.1[l].1 = sib[l] ∧ wordOf e r.1[l].2 = bit[l])
      (pathInputs sib bit) :=
  merklePath_honest sib bit (nodeKeys n) leaf (below_nodeKeys c n) hleaf

end Gadgets.Blake3
