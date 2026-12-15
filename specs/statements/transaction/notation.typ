// Notation for the transaction statement. Define each symbol once here.

#let cat = $parallel$ // concatenation
#let BB = $bb(B)$ // bytes

// Keys and note fields
#let sk = $sans("sk")$
#let ak = $sans("ak")$
#let nk = $sans("nk")$
#let ivk = $sans("ivk")$
#let apk = $sans("a")_sans("pk")$
#let rcm = $sans("rcm")$
#let cm = $sans("cm")$
#let nf = $sans("nf")$
#let old = $upright("old")$
#let new = $upright("new")$

// Transaction-level values
#let anchor = $sans("anchor")$
#let sighash = $sans("sighash")$
#let vbal = $sans("valueBalance")$
#let enS = $sans("enableSpends")$
#let enO = $sans("enableOutputs")$
#let pos = $sans("pos")$
#let sib = $sans("sib")$

// Functions
#let Hd(d) = $sans("H")_mono(#d)$ // domain-separated hash
#let Bk = $"BLAKE3-keyed"$
#let LE = $sans("LE")$
#let MerkleRoot = $sans("MerkleRoot")$
#let KeyGen = $sans("KeyGen")$
#let Sign = $sans("Sign")$
#let Verify = $sans("Verify")$

