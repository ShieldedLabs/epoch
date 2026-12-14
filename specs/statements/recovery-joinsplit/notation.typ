// Notation for the Recovery JoinSplit statement. Define each symbol once here.

#let cat = $parallel$ // concatenation
#let BB = $bb(B)$ // bytes
#let FF = $bb(F)_q$ // base field of the Pallas curve
#let PP = $bb(P)$ // points of the Pallas curve, with the identity
#let PPs = $bb(P)^*$ // points other than the identity
#let OO = $cal(O)$ // identity
#let iadd = $∔$ // incomplete addition

// Keys
#let sk = $sans("sk")$
#let ask = $sans("ask")$
#let ak = $sans("ak")$
#let akP = $sans("ak")^PP$
#let nk = $sans("nk")$
#let rivke = $sans("rivk")_sans("ext")$
#let rivki = $sans("rivk")_sans("int")$
#let ivk = $sans("ivk")$
#let ivke = $sans("ivk")_sans("ext")$
#let ivki = $sans("ivk")_sans("int")$

// Note fields
#let gd = $sans("g")_sans("d")$
#let pkd = $sans("pk")_sans("d")$
#let rseed = $sans("rseed")$
#let rcm = $sans("rcm")$
#let cm = $sans("cm")$
#let cmx = $sans("cm")_x$
#let nf = $sans("nf")$
#let old = $upright("old")$
#let new = $upright("new")$
#let cmxn(j) = $sans("cm")^new_(x, #j)$ // extracted commitment of output j

// Transaction-level values
#let anchor = $sans("anchor")$
#let sighash = $sans("sighash")$
#let vbal = $sans("valueBalance")$
#let internal = $sans("internal")$
#let pos = $sans("pos")$
#let sib = $sans("sib")$

// Constants
#let Qivk = $Q_sans("ivk")$
#let Rivk = $R_sans("ivk")$
#let Qcm = $Q_sans("cm")$
#let Rcm = $R_sans("cm")$
#let RC = $sans("RC")$
#let MDS = $sans("MDS")$

// Functions
#let LE = $sans("LE")$
#let toint = $sans("int")$
#let Extract = $sans("Extract")$
#let rep = $sans("repr")$
#let PRF = $sans("PRF")$
#let ToBase = $sans("ToBase")$
#let ToScalar = $sans("ToScalar")$
#let Poseidon = $sans("Poseidon")$
#let SHash = $sans("SinsemillaHash")$
#let Ht(l, p) = $sans("H")_(#l, #p)$ // tree hash at a height and a position
#let Kt(l, p) = $K_(#l, #p)$ // its key
#let NoteCommit = $sans("NoteCommit")$
#let MerkleRoot = $sans("MerkleRoot")$
