import Epoch.Gadgets.KeyedHash
import Epoch.Proofs.Gadgets.Compression
import Epoch.Proofs.Spec.Blake3
import Epoch.Spec.Transaction.Hashes

/-!
# The hash gadgets are the transaction statement's hashes

`keyedHash_spec`: the gadget's result is the specification's keyed hash of the message's words,
for at most one chunk. With it, each of the statement's hashes is, in bytes, the one the
statement defines (`incomingViewingKey_spec`, `payingKey_spec`, `noteCommitment_spec` and
`nullifier_spec`). An honest prover can run each on any inputs in scope.
-/

namespace Gadgets.Blake3

open Arithmetization

/-! ## Words -/

/-- The words a message of values holds. -/
def messageWords (env : Env) (message : List (Value 32)) : List (BitVec 32) :=
  message.map (wordOf env)

/-- Block `i` of a message's values holds block `i` of its words. -/
theorem wordsOf_messageBlock (env : Env) (message : List (Value 32)) (i : Nat) :
    wordsOf env (Vector.ofFn fun j : Fin 16 =>
        message.getD (16 * i + j.val) (Value.constant 32 0)) =
      _root_.Blake3.block ((messageWords env message).drop (16 * i)) := by
  refine Vector.ext fun j hj => ?_
  rw [getElem_wordsOf]
  simp only [_root_.Blake3.block, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_drop, messageWords, List.getElem?_map]
  cases message[16 * i + j]? with
  | none => simp [wordOf_constant]
  | some v => simp

/-! ## The keyed hash -/

/-- **One block**: the chaining value after it is the specification's. -/
theorem hashBlock_spec (message : List (Value 32)) (length : Nat) (cv : DigestValue) (i : Nat) :
    Spec (hashBlock message length cv i) fun out env => wordsOf env out =
      _root_.Blake3.chunkStep _root_.Blake3.KEYED_HASH _root_.Blake3.ROOT 0
        (messageWords env message) length true (wordsOf env cv) i :=
  (compression_spec _).mono fun out env h => by
    rw [show wordsOf env out = _ from h]
    show _root_.Blake3.chainingValue (wordsOf env cv) (wordsOf env _)
      (wordOf env (Value.constant 64 0)) (wordOf env (Value.constant 32 _))
      (wordOf env (Value.constant 32 _)) = _
    rw [wordsOf_messageBlock, wordOf_constant, wordOf_constant, wordOf_constant]
    simp [_root_.Blake3.chunkStep, blockFlags, blocksOf, _root_.Blake3.blockCount]
    rfl

/-- **The keyed hash**, of a message of at most one chunk. -/
theorem keyedHash_spec (key : DigestValue) (message : List (Value 32)) (length : Nat)
    (h : length ≤ 1024) :
    Spec (keyedHash key message length) fun out env => wordsOf env out =
      _root_.Blake3.hashWords (wordsOf env key) _root_.Blake3.KEYED_HASH
        (messageWords env message) length := by
  refine (Spec.foldlM (fun (cv : DigestValue) env => wordsOf env cv)
    (fun env cv i => _root_.Blake3.chunkStep _root_.Blake3.KEYED_HASH _root_.Blake3.ROOT 0
      (messageWords env message) length true cv i)
    (hashBlock_spec message length) (List.range (blocksOf length)) key).mono fun out env hr => ?_
  rw [_root_.Blake3.hashWords_eq_foldl _ _ _ _ h]
  exact hr

/-- An honest prover can hash any message in scope. -/
theorem keyedHash_honest (key : DigestValue) (message : List (Value 32)) (length : Nat)
    {c : Counters} {pre : Env → Prop} (hkey : Wires.Below c key)
    (hmessage : ∀ v ∈ message, v.term.Below c) :
    Honest (keyedHash key message length) c pre (fun r c' => Wires.Below c' r)
      fun _ _ => True := by
  refine Honest.foldlM (fun (cv : DigestValue) c' => Wires.Below c' cv) _ key c hkey
    fun cv i c₁ _ hle hcv => compression_honest _ ?_
  simp only [below_prod, below_value]
  refine ⟨hcv, below_ofFn fun j => ?_, below_constant _ _ _, below_constant _ _ _,
    below_constant _ _ _⟩
  rw [List.getD_eq_getElem?_getD]
  cases hv : message[16 * i + j.val]? with
  | none => exact below_constant _ _ _
  | some v => exact (hmessage v (List.mem_of_getElem? hv)).mono hle

/-! ## Messages in bytes -/

/-- The words of bytes that begin with whole words are those words, then the words of the
rest. -/
theorem wordsOfBytes_flatMap_append (ws : List _root_.Blake3.Word)
    (rest : List _root_.Blake3.Byte) :
    _root_.Blake3.wordsOfBytes (ws.flatMap _root_.Blake3.bytesOfWord ++ rest) =
      ws ++ _root_.Blake3.wordsOfBytes rest := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, _root_.Blake3.bytesOfWord, List.cons_append, List.nil_append]
    rw [_root_.Blake3.wordsOfBytes, ih, _root_.Blake3.wordOfBytes_bytesOfWord]

/-- The gadget's result in bytes: the keyed hash of the message `bytes`, whose words are those
the values hold. -/
theorem keyedHash_bytes (key : DigestValue) (message : List (Value 32)) (length : Nat)
    (h : length ≤ 1024) (bytes : Env → List _root_.Blake3.Byte)
    (hlength : ∀ env, (bytes env).length = length)
    (hwords : ∀ env, _root_.Blake3.wordsOfBytes (bytes env) = messageWords env message) :
    Spec (keyedHash key message length) fun out env => _root_.Blake3.digest (wordsOf env out) =
      _root_.Blake3.keyedHash (_root_.Blake3.digest (wordsOf env key)) (bytes env) :=
  (keyedHash_spec key message length h).mono fun out env hr => by
    rw [hr, _root_.Blake3.keyedHash, _root_.Blake3.keyWords_digest, hlength, hwords]

/-- The bytes of a digest value. -/
abbrev bytesOf (env : Env) (d : DigestValue) : _root_.Transaction.Digest :=
  _root_.Blake3.digest (wordsOf env d)

theorem messageWords_toList (env : Env) (d : DigestValue) :
    messageWords env d.toList = (wordsOf env d).toList := by
  apply List.ext_getElem (by simp [messageWords])
  intro i h₁ h₂
  have hi : i < 8 := by simpa using h₂
  simp only [messageWords, List.getElem_map, Vector.getElem_toList]
  exact (getElem_wordsOf env d i hi).symm

theorem messageWords_append (env : Env) (l₁ l₂ : List (Value 32)) :
    messageWords env (l₁ ++ l₂) = messageWords env l₁ ++ messageWords env l₂ :=
  List.map_append

/-- A domain key's words are its key words. -/
theorem wordsOf_domainKeyValues (env : Env) (name : String) :
    wordsOf env (domainKeyValues name) =
      _root_.Blake3.keyWords (_root_.Transaction.domainKey name) := by
  apply Vector.ext; intro i hi
  simp [wordsOf, domainKeyValues, wordOf_constant]

/-- A domain's key, in bytes. -/
theorem bytesOf_domainKeyValues (env : Env) (name : String) :
    bytesOf env (domainKeyValues name) = _root_.Transaction.domainKey name := by
  rw [bytesOf, wordsOf_domainKeyValues, _root_.Blake3.digest_keyWords]

/-- A 64-bit value's little-endian bytes are those of its two words. -/
theorem littleEndian_eight (v : BitVec 64) :
    _root_.Transaction.littleEndian 8 v.toNat =
      [v.extractLsb' 0 32, v.extractLsb' 32 32].flatMap _root_.Blake3.bytesOfWord := by
  apply List.ext_getElem (by
    simp [_root_.Transaction.littleEndian, _root_.Blake3.bytesOfWord])
  intro j h₁ h₂
  have hj : j < 8 := by simpa [_root_.Transaction.littleEndian] using h₁
  rw [_root_.Blake3.getElem_flatMap_bytesOfWord]
  simp only [_root_.Transaction.littleEndian, List.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hpow : 256 ^ j = 2 ^ (8 * j) := by rw [Nat.pow_mul]
  rw [BitVec.getLsbD_ofNat, hpow, Nat.testBit_div_two_pow]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hi, BitVec.testBit_toNat, Nat.add_comm] <;> (intros; omega)

/-- A diversifier's bytes, held as 88 bits, are its own. -/
theorem diversifierBytes_word (d : Vector _root_.Blake3.Byte 11) :
    diversifierBytes (diversifierWord d) = d := by
  apply Vector.ext; intro k hk
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h₁ : (8 * k + i) / 8 = k := by omega
  have h₂ : (8 * k + i) % 8 = i := by omega
  simp [diversifierBytes, diversifierWord, h₁, h₂, hk, hi, show 8 * k + i < 88 by omega]

/-- The word of four bytes in a row of a bit vector, from bit `low`, is its 32 bits from there. -/
theorem wordOfBytes_extract {w : Nat} (x : BitVec w) (low : Nat) :
    _root_.Blake3.wordOfBytes (x.extractLsb' low 8) (x.extractLsb' (low + 8) 8)
        (x.extractLsb' (low + 16) 8) (x.extractLsb' (low + 24) 8) = x.extractLsb' low 32 := by
  have h := _root_.Blake3.wordOfBytes_bytesOfWord (x.extractLsb' low 32)
  rw [← h]
  congr 1 <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.add_assoc,
      Nat.zero_add, show i < 32 by omega, show 8 + i < 32 by omega, show 16 + i < 32 by omega,
      show 24 + i < 32 by omega]

/-- The words of a diversifier's bytes are those the gadget hashes. -/
theorem wordsOfBytes_diversifier (env : Env) (d : Value 88) :
    _root_.Blake3.wordsOfBytes (diversifierBytes (wordOf env d)).toList =
      messageWords env (diversifierWords d) := by
  have hbytes : (diversifierBytes (wordOf env d)).toList =
      List.ofFn fun k : Fin 11 => (wordOf env d).extractLsb' (8 * k.val) 8 := by
    simp [diversifierBytes, Vector.toList_ofFn]
  -- The byte past the last is zero.
  have hpast : (0 : _root_.Blake3.Byte) = (wordOf env d).extractLsb' (64 + 24) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge (wordOf env d) (64 + 24 + i) (by omega)]
    simp
  rw [hbytes]
  simp only [List.ofFn_succ, List.ofFn_zero, _root_.Blake3.wordsOfBytes, diversifierWords,
    messageWords, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [wordOf_slice env _ (by decide)]
    exact wordOfBytes_extract _ 0
  · rw [wordOf_slice env _ (by decide)]
    exact wordOfBytes_extract _ 32
  · rw [hpast]
    refine (wordOfBytes_extract _ 64).trans (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    simp only [wordOf, getLsbD_toWord, eval_place, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
    by_cases h : i < 24
    · simp only [h, show 64 + i < 88 by omega, decide_true, Bool.true_and]
    · simp only [h, show ¬ 64 + i < 88 by omega, decide_false, Bool.false_and]

/-! ## The statement's hashes -/

/-- The hash of the message `bytes`, whose words are those the values hold, under a domain's
key. -/
theorem domainHash_spec (name : String) (message : List (Value 32)) (length : Nat)
    (h : length ≤ 1024) (bytes : Env → List _root_.Blake3.Byte)
    (hlength : ∀ env, (bytes env).length = length)
    (hwords : ∀ env, _root_.Blake3.wordsOfBytes (bytes env) = messageWords env message) :
    Spec (keyedHash (domainKeyValues name) message length) fun out env => bytesOf env out =
      _root_.Transaction.domainHash name (bytes env) :=
  (keyedHash_bytes _ message length h bytes hlength hwords).mono fun out env hr => by
    rw [_root_.Transaction.domainHash, ← bytesOf_domainKeyValues env name]
    exact hr

/-- **`ivk`.** -/
theorem incomingViewingKey_spec (ak nk : DigestValue) :
    Spec (incomingViewingKey ak nk) fun out env => bytesOf env out =
      _root_.Transaction.incomingViewingKey (bytesOf env ak) (bytesOf env nk) := by
  refine domainHash_spec _ _ 64 (by decide)
    (fun env => (bytesOf env ak).toList ++ (bytesOf env nk).toList) (fun env => by simp)
    fun env => ?_
  rw [_root_.Blake3.toList_digest, _root_.Blake3.toList_digest, ← List.flatMap_append,
    _root_.Blake3.wordsOfBytes_flatMap, messageWords_append, messageWords_toList,
    messageWords_toList]

/-- **`apk`.** -/
theorem payingKey_spec (ivk : DigestValue) (d : Value 88) :
    Spec (payingKey ivk d) fun out env => bytesOf env out =
      _root_.Transaction.payingKey (bytesOf env ivk) (diversifierBytes (wordOf env d)) := by
  refine domainHash_spec _ _ 43 (by decide)
    (fun env => (bytesOf env ivk).toList ++ (diversifierBytes (wordOf env d)).toList)
    (fun env => by simp) fun env => ?_
  rw [_root_.Blake3.toList_digest, wordsOfBytes_flatMap_append, wordsOfBytes_diversifier,
    messageWords_append, messageWords_toList]

/-- **`cm`.** -/
theorem noteCommitment_spec (apk : DigestValue) (value : Value 64) (rho rcm : DigestValue) :
    Spec (noteCommitment apk value rho rcm) fun out env => bytesOf env out =
      _root_.Transaction.noteCommitment (bytesOf env apk) (wordOf env value) (bytesOf env rho)
        (bytesOf env rcm) := by
  refine domainHash_spec _ _ 104 (by decide)
    (fun env => (bytesOf env apk).toList ++
      _root_.Transaction.littleEndian 8 (wordOf env value).toNat ++ (bytesOf env rho).toList ++
      (bytesOf env rcm).toList)
    (fun env => by simp [_root_.Transaction.littleEndian]) fun env => ?_
  rw [littleEndian_eight, _root_.Blake3.toList_digest, _root_.Blake3.toList_digest,
    _root_.Blake3.toList_digest, ← List.flatMap_append, ← List.flatMap_append,
    ← List.flatMap_append, _root_.Blake3.wordsOfBytes_flatMap]
  rw [messageWords_append, messageWords_append, messageWords_append, messageWords_toList,
    messageWords_toList, messageWords_toList]
  simp only [messageWords, List.map_cons, List.map_nil]
  rw [wordOf_slice env _ (by decide), wordOf_slice env _ (by decide)]

/-- **`nf`.** -/
theorem nullifier_spec (nk commitment : DigestValue) :
    Spec (nullifier nk commitment) fun out env => bytesOf env out =
      _root_.Transaction.nullifier (bytesOf env nk) (bytesOf env commitment) :=
  keyedHash_bytes _ _ 32 (by decide) (fun env => (bytesOf env commitment).toList)
    (fun env => by simp) fun env => by
      rw [_root_.Blake3.toList_digest, _root_.Blake3.wordsOfBytes_flatMap, messageWords_toList]

/-! ## An honest prover can run them -/

theorem below_domainKeyValues (c : Counters) (name : String) :
    Wires.Below c (domainKeyValues name) :=
  below_of_getElem fun i hi => by
    simp only [domainKeyValues, Vector.getElem_map]
    exact below_constant _ _ _

theorem below_toList {c : Counters} {d : DigestValue} (h : Wires.Below c d) :
    ∀ v ∈ d.toList, v.term.Below c := fun v hv => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  simpa using below_getElem h i (by simpa using hi)

theorem below_list_append {c : Counters} {l₁ l₂ : List (Value 32)}
    (h₁ : ∀ v ∈ l₁, v.term.Below c) (h₂ : ∀ v ∈ l₂, v.term.Below c) :
    ∀ v ∈ l₁ ++ l₂, v.term.Below c := fun v hv =>
  (List.mem_append.mp hv).elim (h₁ v) (h₂ v)

theorem incomingViewingKey_honest (ak nk : DigestValue) {c : Counters} {pre : Env → Prop}
    (hak : Wires.Below c ak) (hnk : Wires.Below c nk) :
    Honest (incomingViewingKey ak nk) c pre (fun r c' => Wires.Below c' r) fun _ _ => True :=
  keyedHash_honest _ _ _ (below_domainKeyValues c _)
    (below_list_append (below_toList hak) (below_toList hnk))

theorem payingKey_honest (ivk : DigestValue) (d : Value 88) {c : Counters} {pre : Env → Prop}
    (hivk : Wires.Below c ivk) (hd : d.term.Below c) :
    Honest (payingKey ivk d) c pre (fun r c' => Wires.Below c' r) fun _ _ => True :=
  keyedHash_honest _ _ _ (below_domainKeyValues c _)
    (below_list_append (below_toList hivk) (by
      simp only [diversifierWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨below_slice hd _ _, below_slice hd _ _, below_place hd _ _ _ _⟩))

theorem noteCommitment_honest (apk : DigestValue) (value : Value 64) (rho rcm : DigestValue)
    {c : Counters} {pre : Env → Prop} (hapk : Wires.Below c apk) (hv : value.term.Below c)
    (hrho : Wires.Below c rho) (hrcm : Wires.Below c rcm) :
    Honest (noteCommitment apk value rho rcm) c pre (fun r c' => Wires.Below c' r)
      fun _ _ => True :=
  keyedHash_honest _ _ _ (below_domainKeyValues c _)
    (below_list_append (below_list_append (below_list_append (below_toList hapk) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨below_slice hv _ _, below_slice hv _ _⟩)) (below_toList hrho)) (below_toList hrcm))

theorem nullifier_honest (nk commitment : DigestValue) {c : Counters} {pre : Env → Prop}
    (hnk : Wires.Below c nk) (hcm : Wires.Below c commitment) :
    Honest (nullifier nk commitment) c pre (fun r c' => Wires.Below c' r) fun _ _ => True :=
  keyedHash_honest _ _ _ hnk (below_toList hcm)

end Gadgets.Blake3
