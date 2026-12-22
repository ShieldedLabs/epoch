import Lean

/-!
# What the statements read

Run by CI as `lake env lean Surface.lean`, after `lake comparator` has built `Statements`.
It imports only Lean, and loads `Statements` as data, so that no syntax a module of this
repository defines can change how this file is read. It fails unless:

- the theorems `Statements.lean` states are exactly those `comparator.json` lists, so that none
  is stated and left unchecked;
- `Statements.lean` imports no proof module, directly or through another;
- every definition a statement reads, through any number of definitions, is in a module to be
  audited (`Statements.lean` and `Epoch/Spec`), outside this repository, or
  *named*: a circuit, or a system of one. A named definition's value is not read, because a
  statement says which public inputs the system accepts, whatever the system is
  (`Epoch/PRINCIPLES.md`, S6). A program a statement *assumes* accepted is not read either: a
  function `c` to `Bool` that is only in hypotheses `c … = true` of the statement itself.
  Whatever it computes, the theorem says what follows when it is `true`, so a wrong one makes
  the theorem say less of what it accepts, or fail to be proved. That it is ever `true` is
  not a theorem's to say: CI runs it;
- every audited module but `Statements.lean` imports only audited modules, so that nothing
  outside them can change how one is read;
- the statements, as elaborated, are those `Statements.pinned` records. `Statements.lean` does
  import other modules, the named systems' own, and this is what keeps them from changing how
  it is read. The record is the kernel's terms, printed without notation.

It prints the record, then a line `audit: <file> (<lines> lines)` for each audited module, their
lines in two parts, what the circuits accept and what a verifying key's bytes mean, a
line `named: <definition>` for each named definition and a line `assumed: <definition>` for each
program assumed to accept.
-/

open Lean

/-- Whether `m` is a module to be audited. -/
def audited (m : Name) : Bool :=
  m == `Statements || (`Epoch.Spec).isPrefixOf m

/-- Whether a constant of type `type` is named: a circuit or a system, or a function to one. -/
def named : Expr → Bool
  | .forallE _ _ body _ => named body
  | .const n _ => n == `R1CS.System || n == `Arithmetization.Circuit
  | _ => false

/-- The program that the hypothesis `type` assumes to accept, with its arguments: `c` and `args`
where it is `c args = true`. -/
def acceptance (type : Expr) : Option (Name × Array Expr) :=
  match type.eq? with
  | some (.const ``Bool _, program, .const ``Bool.true _) =>
    program.getAppFn.constName?.map (·, program.getAppArgs)
  | _ => none

/-- What the statement `type` reads, and the programs it assumes to accept: those for which
`program` holds, of its own hypotheses. Such a program anywhere else, under a definition, in
another hypothesis or in the conclusion, is read as anything is. -/
def readsOf (program : Name → Bool) : Expr → Array Name × Array Name
  | .forallE _ type body _ =>
    let (read, assumed) := readsOf program body
    match acceptance type with
    | some (c, args) =>
      if program c then (args.flatMap (·.getUsedConstants) ++ read, assumed.push c)
      else (type.getUsedConstants ++ read, assumed)
    | none => (type.getUsedConstants ++ read, assumed)
  | conclusion => (conclusion.getUsedConstants, #[])

/-- The constants `ci` reads: its type's, and its value's unless it is a theorem. -/
def reads (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ match ci with
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | .ctorInfo v => #[v.induct]
    | _ => #[]

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Statements }] {}
  let moduleOf (c : Name) : Name :=
    match env.getModuleIdxFor? c with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let some here := env.header.moduleNames.idxOf? `Statements
    | throw (IO.userError "Statements is not imported")
  let mut ok := true
  -- The theorems stated are those listed.
  let stated := (env.header.moduleData[here]!.constNames.zip
    env.header.moduleData[here]!.constants).filterMap fun (n, ci) =>
      match ci with | .thmInfo _ => some n | _ => none
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let listed ← IO.ofExcept (json.getObjValAs? (Array Name) "theorem_names")
  for n in stated do
    unless listed.contains n do
      ok := false
      IO.eprintln s!"stated in Statements.lean but not listed in comparator.json: {n}"
  for n in listed do
    unless stated.contains n do
      ok := false
      IO.eprintln s!"listed in comparator.json but not stated in Statements.lean: {n}"
  -- No proof module is imported, and an audited module imports only audited modules.
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Epoch.Proofs).isPrefixOf m || m == `Epoch.Theorems then
      ok := false
      IO.eprintln s!"Statements.lean imports a proof module: {m}"
    if audited m && m != `Statements then
      for i in data.imports do
        if (i.module.getRoot == `Epoch || i.module == `Statements) && !audited i.module then
          ok := false
          IO.eprintln s!"the audited module {m} imports {i.module}, which is not audited"
  -- The statements, as elaborated.
  let mut record := ""
  for n in listed do
    if let some ci := env.find? n then record := record ++ s!"{n} : {ci.type}\n"
  if record != (← IO.FS.readFile "Statements.pinned") then
    ok := false
    IO.eprintln "the statements, as elaborated, are not those Statements.pinned records"
  IO.print record
  -- What the statements read, stopping at theorems and at what is named.
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  let mut programs : NameSet := {}
  let ours (c : Name) := (moduleOf c).getRoot == `Epoch && !audited (moduleOf c)
  for n in stated do
    if let some ci := env.find? n then
      let (read, assumed) := readsOf ours ci.type
      todo := todo ++ read
      programs := assumed.foldl .insert programs
  let mut names : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let m := moduleOf c
    if !audited m && (named ci.type || c == `Arithmetization.Circuit) then
      names := names.push c
      continue
    if m.getRoot == `Epoch && !audited m then
      ok := false
      IO.eprintln s!"a statement reads {c}, in {m}, which is neither audited nor named"
    todo := todo ++ reads ci
  -- What a file's bytes mean is counted apart: it has other readers than what is proved of a
  -- circuit, which is all but the last statement.
  let mut (circuits, bytes) := (0, 0)
  for m in (env.header.moduleNames.filter audited).toList.map (·.toString) |>.mergeSort do
    let file := m.replace "." "/" ++ ".lean"
    let lines := ((← IO.FS.readFile file).splitOn "\n").length - 1
    if m == "Epoch.Spec.VK" then bytes := bytes + lines else circuits := circuits + lines
    IO.println s!"audit: {file} ({lines} lines)"
  IO.println s!"audit: {circuits} lines say what the circuits accept"
  IO.println s!"audit: {bytes} lines say what a verifying key's bytes mean"
  for c in names.toList.map (·.toString) |>.mergeSort do IO.println s!"named: {c}"
  for c in programs.toList.map (·.toString) |>.mergeSort do IO.println s!"assumed: {c}"
  unless ok do throw (IO.userError "the statements' surface is not as it should be")
