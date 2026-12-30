import Epoch.Check.Export
import Epoch.Check.Witness
import Epoch.Circuits.BlincsVerify
import Epoch.Proofs.R1CS
import Epoch.Tests.BlincsVectors

/-!
# Check: Volatile Option 3 + Design X BLINCS signature verifier circuit

`lake exe check-blincs-verify` compiles the Volatile Option 3 + Design X BLINCS verifier circuit
(`Epoch/Circuits/BlincsVerify.lean`), reports exact `binius64` `ChipSystem` sizing (`w64` words,
`wordLog`, `F2-R1CS` gates, `gateLog`, copy checks, and per-chip breakdown), checks `IWK1`
exporter compatibility (`Check.Export.filesOf`), and verifies:

1. **Canonical Rust KAT acceptance**: both `shape_4_4_short` (`[4, 4]`, `4,532 B`, 1-block framed
   msg) and `volatile_10_10_14_canon` (`[10, 10, 14]`, `5,972 B`, 2-block framed msg) satisfy
   `C.toSystem.check pub W = true`.
2. **Epoch 32-byte `sighash` sizing**: reports exact compiled metrics for canonical Volatile
   `[10, 10, 14]` verifying a 32-byte Epoch `sighash` (`34 B` framed, `515` compressions).
3. **Negative tamper controls**: flipping one bit in `VK`, `msg`, `P`, FORS leaf, WOTS signature,
   or hypertree sibling causes `C.toSystem.check pub W = false`.
4. **Optional `IWK1` export**: passing `--export DIR` writes `.vk`, `.pk`, `.priv`, and `.wit`
   for `volatile_10_10_14_canon` via `Check.Export.writeCircuit`.
-/

namespace Check.BlincsVerify

open Arithmetization Circuits.BlincsVerify R1CS Tests.BlincsVectors

/-- Flips bit `bit` of byte `idx` in `bs`. -/
def flipByteBit (bs : ByteArray) (idx : Nat) (bit : UInt8) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx] ^^^ bit) h
  else bs

/-- Evaluates whether witness `(publics, privates)` satisfies compiled system `C` of `circuit`. -/
def checkSatisfied (circuit : Circuit) (C : ChipSystem) (publics : Array Nat)
    (privates : List Nat) : Except String Bool := do
  let some ws := Check.Witness.words circuit C publics privates
    | throw "private input count mismatch or unsupported call-input read"
  let pub : R1CS.PublicInput C.publicWords := fun j => BitVec.ofNat 64 (publics.getD j.val 0)
  let wsBV := ws.map (·.toBitVec)
  let W : R1CS.Witness C.wordLog := fun i => wsBV.getD i.val 0
  return C.toSystem.check pub W

/-- Prints compiled `ChipSystem` metrics and per-chip region breakdown. -/
def printMetrics (label : String) (circuit : Circuit) (C : ChipSystem) : IO Unit := do
  let mut totalWords := 0
  let mut totalGates := 0
  for reg in C.regions do
    totalWords := totalWords + reg.invocations * reg.chip.numWords
    totalGates := totalGates + reg.invocations * reg.chip.numGates
  let usedW := C.regions.foldl (fun m r => max m (r.wordBase + r.invocations * r.chip.numWords)) 0
  let (prover, errs0) := Check.Export.proverFile circuit C C.publicWords
  let errors := errs0 ++ Check.Export.packetErrors C true
  IO.println s!"=== {label} ==="
  IO.println s!"  publicWords={C.publicWords}  wordLog={C.wordLog} (2^{C.wordLog}={2 ^ C.wordLog})  wordsUsed={usedW}  sumChipWords={totalWords}"
  IO.println s!"  gateLog={C.gateLog} (2^{C.gateLog}={2 ^ C.gateLog})  sumChipGates={totalGates}  ioChecks={C.ioChecks.size}  regions={C.regions.size}"
  IO.println s!"  IWK1 prover check: errors={errors.size}  proverBytes={prover.size}"
  for e in errors do
    IO.eprintln s!"    export error: {e}"
  for reg in C.regions do
    let w := reg.invocations * reg.chip.numWords
    let g := reg.invocations * reg.chip.numGates
    IO.println s!"    chip {reg.chip.name}: inv={reg.invocations}  words/inv={reg.chip.numWords} (log {reg.chip.wordLog})  gates/inv={reg.chip.numGates} (log {reg.chip.gateLog})  totWords={w}  totGates={g}"

/-- Runs compile, `IWK1` export check, positive KAT check, and 6 negative tamper controls for one
configuration and vector. -/
def runVector (label : String) (cfg : Config) (vk ctx msg sig : ByteArray)
    (exportDir : Option String := none) : IO Bool := do
  let t0 ← IO.monoMsNow
  let circ := Circuits.BlincsVerify.circuit cfg
  let some C := circ.compile
    | IO.eprintln s!"FAIL {label}: circuit.compile returned none"; return false
  let t1 ← IO.monoMsNow
  printMetrics s!"{label} (compile {t1 - t0} ms)" circ C

  -- Verify zero `IWK1` export errors.
  let (_, errs0) := Check.Export.proverFile circ C C.publicWords
  let errs := errs0 ++ Check.Export.packetErrors C true
  if !errs.isEmpty then
    IO.eprintln s!"FAIL {label}: IWK1 export reported {errs.size} errors"
    return false

  -- Positive KAT check + negative controls.
  let pub := encodePublic cfg vk ctx msg
  let priv := witnessPrivateInputs cfg vk ctx msg sig

  let cases : List (String × Array Nat × List Nat × Bool) := [
    ("canonical KAT (must ACCEPT)", pub, priv, true),
    ("tamper VK bit 0 (must REJECT)", encodePublic cfg (flipByteBit vk 0 1) ctx msg, priv, false),
    ("tamper msg bit 0 (must REJECT)", encodePublic cfg vk ctx (flipByteBit msg 0 1), priv, false),
    ("tamper header P bit (must REJECT)", pub,
      witnessPrivateInputs cfg vk ctx msg (flipByteBit sig 10 1), false),
    ("tamper FORS leaf bit (must REJECT)", pub,
      witnessPrivateInputs cfg vk ctx msg (flipByteBit sig 70 1), false),
    ("tamper WOTS sig bit (must REJECT)", pub,
      witnessPrivateInputs cfg vk ctx msg (flipByteBit sig (68 + 2288 + 5) 1), false),
    ("tamper HT sibling bit (must REJECT)", pub,
      witnessPrivateInputs cfg vk ctx msg (flipByteBit sig (sig.size - 1) 1), false)
  ]

  let mut allOk := true
  for (cname, cpub, cpriv, expected) in cases do
    match checkSatisfied circ C cpub cpriv with
    | .ok sat =>
      let ok := sat == expected
      IO.println s!"  [{if ok then "PASS" else "FAIL"}] {cname}: satisfied={sat} (expected {expected})"
      if !ok then allOk := false
    | .error err =>
      IO.eprintln s!"  [FAIL] {cname}: error: {err}"
      allOk := false

  if let some dir := exportDir then
    let rc ← Check.Export.writeCircuit dir cfg.shape.name circ pub priv
    if rc != 0 then
      IO.eprintln s!"FAIL {label}: writeCircuit returned {rc}"
      allOk := false

  return allOk

/-- Entry point for `lake exe check-blincs-verify [--export DIR]`. -/
def main (args : List String) : IO UInt32 := do
  let exportDir : Option String := match args with
    | ["--export", dir] => some dir
    | _ => none

  -- 1. Recommended Epoch JoinSplit spend profile: BLINCS Embedded [9, 13] (`blincs#91` `226c9583`,
  --    4,756 B sig, 7 public u64 words = 24 B VK + 32 B sighash, hardcoded `"epoch.v0.spend"` ctx).
  let vkE  := decodeHex embedded9_13VkHex
  let ctxE := decodeHex embedded9_13CtxHex
  let msgE := decodeHex embedded9_13MsgHex
  let sigE := decodeHex embedded9_13SigHex
  let okE ← runVector "Epoch BLINCS Embedded [9,13] Spend (393 calls, 7 pub words)" epochEmbeddedSpend
    vkE ctxE msgE sigE exportDir

  -- 2. Compact [4, 4] KAT (`shape_4_4_short` from `blincs#91`: 38 B framed = 1-block D_MSG).
  let vk4  := decodeHex shape4_4VkHex
  let ctx4 := decodeHex shape4_4CtxHex
  let msg4 := decodeHex shape4_4MsgHex
  let sig4 := decodeHex shape4_4SigHex
  let cfg4 : Config := { shape := volatile4_4, framedBytes := 38 }
  let ok1 ← runVector "BLINCS [4,4] KAT (shape_4_4_short)" cfg4 vk4 ctx4 msg4 sig4

  -- 3. Canonical Volatile [10, 10, 14] KAT (`volatile_10_10_14_canon` from `blincs#91`: 68 B framed).
  let vkV  := decodeHex volatile10_10_14VkHex
  let ctxV := decodeHex volatile10_10_14CtxHex
  let msgV := decodeHex volatile10_10_14MsgHex
  let sigV := decodeHex volatile10_10_14SigHex
  let cfgV : Config := { shape := volatile10_10_14, framedBytes := 68 }
  let ok2 ← runVector "BLINCS Volatile [10,10,14] KAT (volatile_10_10_14_canon)" cfgV vkV ctxV msgV sigV

  if okE && ok1 && ok2 then
    IO.println "ALL EPOCH BLINCS EMBEDDED [9,13] + VOLATILE VERIFIER CIRCUIT CHECKS PASSED!"
    return 0
  else
    return 1

end Check.BlincsVerify
