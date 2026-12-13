/-!
# BLAKE3

The BLAKE3 hash function for messages of at most one chunk (1,024 bytes), in its `hash` and
`keyed_hash` modes with the default 32-byte output, following Section 2 of the BLAKE3
specification. Words are 32 bits, and bytes map to words little-endian. Longer messages need
the chunk tree, which is not defined here: `hash` and `keyedHash` give `none` for them.

`Epoch/Tests/Blake3Vectors.lean` checks these definitions against BLAKE3's test vectors.
-/

namespace Blake3

abbrev Word := BitVec 32
abbrev Byte := BitVec 8

/-- The initialization vector, which is also the chaining value of the `hash` mode. -/
def IV : Vector Word 8 :=
  #v[0x6A09E667#32, 0xBB67AE85#32, 0x3C6EF372#32, 0xA54FF53A#32,
     0x510E527F#32, 0x9B05688C#32, 0x1F83D9AB#32, 0x5BE0CD19#32]

/-- Domain flag: this block starts a chunk. -/
def CHUNK_START : Word := 0x01#32
/-- Domain flag: this block ends a chunk. -/
def CHUNK_END : Word := 0x02#32
/-- Domain flag: this block produces the root output. -/
def ROOT : Word := 0x08#32
/-- Domain flag: the hash is keyed. -/
def KEYED_HASH : Word := 0x10#32

/-- The message word permutation applied between rounds. -/
def MSG_PERMUTATION : Vector (Fin 16) 16 :=
  #v[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

abbrev State := Vector Word 16

/-- The quarter-round `G` on state words `a`, `b`, `c` and `d` with message words `mx` and `my`. -/
def g (s : State) (a b c d : Fin 16) (mx my : Word) : State :=
  let va := s[a] + s[b] + mx
  let vd := (s[d] ^^^ va).rotateRight 16
  let vc := s[c] + vd
  let vb := (s[b] ^^^ vc).rotateRight 12
  let va := va + vb + my
  let vd := (vd ^^^ va).rotateRight 8
  let vc := vc + vd
  let vb := (vb ^^^ vc).rotateRight 7
  ((s.set a va).set b vb |>.set c vc).set d vd

/-- One round: `G` on the four columns, then on the four diagonals. -/
def round (s : State) (m : Vector Word 16) : State :=
  let s := g s 0 4 8 12 m[0] m[1]
  let s := g s 1 5 9 13 m[2] m[3]
  let s := g s 2 6 10 14 m[4] m[5]
  let s := g s 3 7 11 15 m[6] m[7]
  let s := g s 0 5 10 15 m[8] m[9]
  let s := g s 1 6 11 12 m[10] m[11]
  let s := g s 2 7 8 13 m[12] m[13]
  g s 3 4 9 14 m[14] m[15]

/-- The message words reordered by `MSG_PERMUTATION`. -/
def permute (m : Vector Word 16) : Vector Word 16 :=
  Vector.ofFn fun i => m[MSG_PERMUTATION[i]]

/-- `n` rounds, permuting the message words after each. -/
def rounds : Nat → State → Vector Word 16 → State
  | 0, s, _ => s
  | n + 1, s, m => rounds n (round s m) (permute m)

/-- The state before the rounds. -/
def initialState (cv : Vector Word 8) (counter : BitVec 64) (blockLen flags : Word) : State :=
  #v[cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
     IV[0], IV[1], IV[2], IV[3],
     counter.extractLsb' 0 32, counter.extractLsb' 32 32, blockLen, flags]

/-- The compression function's 16 output words. -/
def compress (cv : Vector Word 8) (block : Vector Word 16) (counter : BitVec 64)
    (blockLen flags : Word) : Vector Word 16 :=
  let s := rounds 7 (initialState cv counter blockLen flags) block
  Vector.ofFn fun i =>
    if h : i.val < 8 then s[i] ^^^ s[i.val + 8]
    else s[i] ^^^ cv[i.val - 8]

/-- The first 8 output words: the next chaining value, and the 32-byte root output. -/
def chainingValue (cv : Vector Word 8) (block : Vector Word 16) (counter : BitVec 64)
    (blockLen flags : Word) : Vector Word 8 :=
  Vector.ofFn fun i => (compress cv block counter blockLen flags)[i.val]

/-! ## Bytes and words -/

/-- The word with little-endian bytes `b₀ b₁ b₂ b₃`. -/
def wordOfBytes (b₀ b₁ b₂ b₃ : Byte) : Word := b₃ ++ b₂ ++ b₁ ++ b₀

/-- Little-endian words of `bytes`, the last one zero-padded. -/
def wordsOfBytes : List Byte → List Word
  | [] => []
  | [b₀] => [wordOfBytes b₀ 0 0 0]
  | [b₀, b₁] => [wordOfBytes b₀ b₁ 0 0]
  | [b₀, b₁, b₂] => [wordOfBytes b₀ b₁ b₂ 0]
  | b₀ :: b₁ :: b₂ :: b₃ :: rest => wordOfBytes b₀ b₁ b₂ b₃ :: wordsOfBytes rest

/-- The little-endian bytes of `w`. -/
def bytesOfWord (w : Word) : List Byte :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- The first 16 words of `words`, zero-padded. -/
def block (words : List Word) : Vector Word 16 :=
  Vector.ofFn fun i => words.getD i.val 0

/-! ## Hashing one chunk -/

/-- The chaining value after the blocks of a chunk whose words are `words` and whose last
`len` bytes remain, with `mode` flags on every block. `fuel` bounds the number of blocks;
any value of at least `len / 64 + 1` gives the same result. -/
def chunkBlocks (mode : Word) :
    Nat → Vector Word 8 → List Word → Nat → Bool → Vector Word 8
  | 0, cv, _, _, _ => cv
  | fuel + 1, cv, words, len, first =>
    let startFlag := if first then CHUNK_START else 0
    if len ≤ 64 then
      chainingValue cv (block words) 0 (BitVec.ofNat 32 len)
        (mode ||| startFlag ||| CHUNK_END ||| ROOT)
    else
      chunkBlocks mode fuel
        (chainingValue cv (block words) 0 64#32 (mode ||| startFlag))
        (words.drop 16) (len - 64) false

/-- The 8-word output of hashing a message of at most one chunk, given as little-endian
`words` of `len` bytes, from chaining value `key` with `mode` flags. For `len` over 1,024 the
result is not BLAKE3. -/
def hashWords (key : Vector Word 8) (mode : Word) (words : List Word) (len : Nat) : Vector Word 8 :=
  chunkBlocks mode 16 key words len true

/-- The bytes of an 8-word output. -/
def digestBytes (d : Vector Word 8) : List Byte :=
  d.toList.flatMap bytesOfWord

/-- BLAKE3 `hash` of a message of at most 1,024 bytes, or `none` for a longer one. -/
def hash (msg : List Byte) : Option (List Byte) :=
  if msg.length ≤ 1024 then some (digestBytes (hashWords IV 0 (wordsOfBytes msg) msg.length))
  else none

/-- The 8 little-endian words of a 32-byte key. -/
def keyWords (key : List Byte) : Vector Word 8 :=
  Vector.ofFn fun i => (wordsOfBytes key).getD i.val 0

/-- BLAKE3 `keyed_hash` of a message of at most 1,024 bytes under a 32-byte key, or `none` for a
longer message. -/
def keyedHash (key : List Byte) (msg : List Byte) : Option (List Byte) :=
  if msg.length ≤ 1024 then
    some (digestBytes (hashWords (keyWords key) KEYED_HASH (wordsOfBytes msg) msg.length))
  else none

end Blake3
