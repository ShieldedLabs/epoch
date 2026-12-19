/-!
# BLAKE2b

The compression function `F` of BLAKE2b (RFC 7693), on 64-bit words, for messages shorter than
`2^64` bytes: the high word of the byte counter is zero; and the unkeyed hash of 64 bytes with a
16-byte personalization. It needs nothing but Lean's core.
-/

namespace Blake2b

abbrev Word := BitVec 64

/-- The initialization vector. -/
def IV : Vector Word 8 :=
  #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
     0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- The message schedule: round `r` takes the message's words in the order `SIGMA[r % 10]`. -/
def SIGMA : Vector (Vector (Fin 16) 16) 10 :=
  #v[#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
     #v[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
     #v[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
     #v[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
     #v[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
     #v[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
     #v[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
     #v[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
     #v[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
     #v[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

abbrev State := Vector Word 16

/-- The mixing function `G` on state words `a`, `b`, `c` and `d` with message words `mx` and
`my`. -/
def g (s : State) (a b c d : Fin 16) (mx my : Word) : State :=
  let va := s[a] + s[b] + mx
  let vd := (s[d] ^^^ va).rotateRight 32
  let vc := s[c] + vd
  let vb := (s[b] ^^^ vc).rotateRight 24
  let va := va + vb + my
  let vd := (vd ^^^ va).rotateRight 16
  let vc := vc + vd
  let vb := (vb ^^^ vc).rotateRight 63
  ((s.set a va).set b vb |>.set c vc).set d vd

/-- One round on scheduled message words: `G` on the four columns, then on the four
diagonals. -/
def round (s : State) (m : Vector Word 16) : State :=
  let s := g s 0 4 8 12 m[0] m[1]
  let s := g s 1 5 9 13 m[2] m[3]
  let s := g s 2 6 10 14 m[4] m[5]
  let s := g s 3 7 11 15 m[6] m[7]
  let s := g s 0 5 10 15 m[8] m[9]
  let s := g s 1 6 11 12 m[10] m[11]
  let s := g s 2 7 8 13 m[12] m[13]
  g s 3 4 9 14 m[14] m[15]

/-- The message's words in round `r`'s order. -/
def schedule (m : Vector Word 16) (r : Nat) : Vector Word 16 :=
  Vector.ofFn fun i => m[SIGMA[r % 10][i]]

/-- `n` rounds from round `r`. -/
def rounds : Nat → Nat → State → Vector Word 16 → State
  | 0, _, s, _ => s
  | n + 1, r, s, m => rounds n (r + 1) (round s (schedule m r)) m

/-- The state before the rounds, for the chaining value `h`, the byte counter `t` and the final
block's mask `f`: all ones for the last block, and zero otherwise. -/
def initialState (h : Vector Word 8) (t f : Word) : State :=
  #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
     IV[0], IV[1], IV[2], IV[3], IV[4] ^^^ t, IV[5], IV[6] ^^^ f, IV[7]]

/-- The compression function: the next chaining value. -/
def compress (h : Vector Word 8) (m : Vector Word 16) (t f : Word) : Vector Word 8 :=
  let s := rounds 12 0 (initialState h t f) m
  Vector.ofFn fun i => h[i] ^^^ s[i] ^^^ s[i.val + 8]

/-- The chaining value an unkeyed BLAKE2b-512 hash starts from: the initialization vector with
the parameter block's first word. -/
def initial512 : Vector Word 8 := IV.set 0 (IV[0] ^^^ 0x01010040)

/-! ## The hash -/

abbrev Byte := BitVec 8

/-- The word with little-endian bytes the first 8 of `bytes`, zero-padded. -/
def wordOfBytes (bytes : List Byte) : Word :=
  BitVec.ofNat 64 ((bytes.take 8).foldr (fun byte rest => byte.toNat + 256 * rest) 0)

/-- The first 128 of `bytes` as a block's 16 words, zero-padded. -/
def block (bytes : List Byte) : Vector Word 16 :=
  Vector.ofFn fun i => wordOfBytes (bytes.drop (8 * i.val))

/-- The chaining value an unkeyed BLAKE2b-512 hash with personalization `personal` starts from:
the personalization is the parameter block's last two words. -/
def personalized (personal : Vector Byte 16) : Vector Word 8 :=
  (initial512.set 6 (IV[6] ^^^ wordOfBytes personal.toList)).set 7
    (IV[7] ^^^ wordOfBytes (personal.toList.drop 8))

/-- The chaining value after the blocks of `bytes`, from `h`, with `done` bytes before them:
the last block, which may be short or empty, has the final mask. `fuel` bounds the blocks. -/
def absorb : Nat → Vector Word 8 → List Byte → Nat → Vector Word 8
  | 0, h, _, _ => h
  | fuel + 1, h, bytes, done =>
    if bytes.length ≤ 128 then
      compress h (block bytes) (BitVec.ofNat 64 (done + bytes.length)) (BitVec.allOnes 64)
    else
      absorb fuel (compress h (block bytes) (BitVec.ofNat 64 (done + 128)) 0) (bytes.drop 128)
        (done + 128)

/-- The 64 little-endian bytes of a chaining value. -/
def digest (h : Vector Word 8) : Vector Byte 64 :=
  Vector.ofFn fun i => (h[i.val / 8]'(by omega)).extractLsb' (8 * (i.val % 8)) 8

/-- Unkeyed BLAKE2b-512 of `message` with personalization `personal`. -/
def hash512 (personal : Vector Byte 16) (message : List Byte) : Vector Byte 64 :=
  digest (absorb (message.length / 128 + 1) (personalized personal) message 0)

end Blake2b
