// Notation for the signature scheme. Define each symbol once here.

#let cat = $parallel$ // concatenation
#let BB = $bb(B)$ // bytes

// Keys
#let sk = $sans("sk")$
#let skseed = $sans("sk")_"seed"$
#let skprf = $sans("sk")_"prf"$
#let ak = $sans("ak")$
#let rt = $sans("root")$

// Functions
#let Hd(d) = $sans("H")_mono(#d)$ // domain-separated hash
#let Bk = $"BLAKE3-keyed"$
#let Th = $sans("T")$ // tweakable hash, 16-byte output
#let Thw = $sans("T")_32$ // tweakable hash, 32-byte output
#let LE = $sans("LE")$
#let trunc = $sans("trunc")$
#let bits = $sans("bits")$
#let KeyGen = $sans("KeyGen")$
#let Sign = $sans("Sign")$
#let Verify = $sans("Verify")$

// Signature scheme
#let ctr = $sans("ctr")$
#let path = $sans("path")$
#let fpath = $sans("fpath")$
#let opk = $sans("opk")$
#let opt = $sans("opt")$
// A hash address: [TYPE, fields...]
#let ad(t, ..r) = {
  let xs = (math.mono(t),) + r.pos()
  $[#xs.join($, $)]$
}
