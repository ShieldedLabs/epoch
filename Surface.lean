import Lean

/-!
# What the statements read

Run by CI as `lake env lean Surface.lean`, after `lake comparator` has built `Statements`.
It imports only Lean, and loads `Statements` as data, so that no syntax a module of this
repository defines can change how this file is read. It fails unless:

- the theorems `Statements.lean` states are exactly those `comparator.json` lists, so that none
  is stated and left unchecked, and `comparator.json` checks `Epoch.Theorems` against
  `Statements` with the standard axioms and no others;
- no module of this repository that `Statements.lean` imports defines syntax, a macro or an
  elaborator, so that the file is read as Lean reads it;
- `Statements.lean` imports no proof module, directly or through another;
- every definition a statement reads, through any number of definitions, is in a module to be
  audited (`Statements.lean` and `Epoch/Spec`), outside this repository, or
  *named*: a circuit, or a system of one. A named definition's value is not read, because a
  statement says which public inputs the system accepts, whatever the system is, and a named
  definition may be nowhere else in a statement: not beside the system that `Decodes`, in a
  hypothesis or in a conclusion. A program a statement *assumes*
  accepted is not read either: `VK.check`, and only in hypotheses `VK.check … = true` of the
  statement itself. Every module that is not Lean's own counts, whichever library it is in.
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

/-- Whether `m` is a module of another package: Lean's own. Every other module is this
repository's, whichever of its libraries it is in. -/
def outside (m : Name) : Bool :=
  m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean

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

/-- The constants of `e` that are not in a system it says something of: all but those of the
system of `System.Decodes` and of `System.DecodesAsPrefix`. A named definition may be only
there, where whatever it is, the statement says what it accepts. -/
def beside (e : Expr) : Array Name :=
  let blank : Expr := .sort .zero
  (e.replace fun sub =>
    let (f, args) := (sub.getAppFn, sub.getAppArgs)
    if f.isConstOf `R1CS.System.Decodes && 3 < args.size then
      some (mkAppN f (args.set! 3 blank))
    else if f.isConstOf `R1CS.System.DecodesAsPrefix && 3 < args.size then
      some (mkAppN f (args.set! 3 blank))
    else none).getUsedConstants

/-- What the statement `type` reads; the programs it assumes to accept, which are those for
which `program` holds, of its own hypotheses; and what it reads beside the systems it says
something of (`beside`). Such a program anywhere else, under a definition, in another hypothesis
or in the conclusion, is read as anything is. -/
def readsOf (program : Name → Bool) : Expr → Array Name × Array Name × Array Name
  | .forallE _ type body _ =>
    let (read, assumed, apart) := readsOf program body
    match acceptance type with
    | some (c, args) =>
      if program c then (args.flatMap (·.getUsedConstants) ++ read, assumed.push c, apart)
      else (type.getUsedConstants ++ read, assumed, beside type ++ apart)
    | none => (type.getUsedConstants ++ read, assumed, beside type ++ apart)
  | conclusion => (conclusion.getUsedConstants, #[], beside conclusion)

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
  -- The comparator is asked what this file takes it to be asked.
  let field (name : String) : Json := (json.getObjVal? name).toOption.getD .null
  unless field "challenge_module" == "Statements" && field "solution_module" == "Epoch.Theorems"
      && field "permitted_axioms" == toJson #["propext", "Quot.sound", "Classical.choice"] do
    ok := false
    IO.eprintln "comparator.json does not check Epoch.Theorems against Statements with the \
      standard axioms"
  -- No module of this repository that the statements import defines syntax, a macro or an
  -- elaborator: one could change how `Statements.lean` is read, and leave no constant to find.
  for (m, i) in env.header.moduleNames.zipIdx do
    unless outside m do
      let defined := (Parser.parserExtension.ext.getModuleEntries env i).size +
        (Elab.macroAttribute.ext.ext.getModuleEntries env i).size +
        (Elab.Term.termElabAttribute.ext.ext.getModuleEntries env i).size +
        (Elab.Command.commandElabAttribute.ext.ext.getModuleEntries env i).size
      if defined != 0 then
        ok := false
        IO.eprintln s!"{m} defines syntax, a macro or an elaborator"
  -- No proof module is imported, and an audited module imports only audited modules.
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Epoch.Proofs).isPrefixOf m || m == `Epoch.Theorems then
      ok := false
      IO.eprintln s!"Statements.lean imports a proof module: {m}"
    if audited m && m != `Statements then
      for i in data.imports do
        if !outside i.module && !audited i.module then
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
  let mut apart : NameSet := {}
  -- The one program a statement may assume accepted.
  let program (c : Name) := c == `VK.check
  for n in stated do
    if let some ci := env.find? n then
      let (read, assumed, beside) := readsOf program ci.type
      todo := todo ++ read
      programs := assumed.foldl .insert programs
      apart := beside.foldl .insert apart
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
      if apart.contains c && c != `Arithmetization.Circuit then
        ok := false
        IO.eprintln s!"a statement reads {c} outside a system it says something of"
      continue
    if !outside m && !audited m then
      ok := false
      IO.eprintln s!"a statement reads {c}, in {m}, which is neither audited nor named"
    -- An audited definition names no circuit: only a statement does, of the system it is about.
    if audited m && !stated.contains c then
      for r in reads ci do
        if let some ri := env.find? r then
          if !audited (moduleOf r) && named ri.type then
            ok := false
            IO.eprintln s!"the audited definition {c} reads {r}, which is named"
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
