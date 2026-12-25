import Lean
import LeanRuby

open Lean
open LeanRuby.CoreToRuby
open LeanRuby.Frontend
open LeanRuby.Emit
open LeanRuby.RubyImport

structure CliOpts where
  cmd : String := "help"
  modules : List Name := []
  decls : List Name := []
  outPath : Option System.FilePath := none
  rubyModule : Option String := none
  standalone : Bool := false
  noGuards : Bool := false
  sourcePaths : List System.FilePath := []
  rbsPath : Option System.FilePath := none
  rubyCommand : String := "ruby"
  rubyLeanRoot? : Option System.FilePath := none
  namespaceName : Option String := none
  methods : List (Option String × List String) := []
  compileLevel : CompileLevel := .auto
  fragment? : Option String := none
  fuel : Nat := 100000
  runDynamic : Bool := false
  /-- Canonical (long) names of every option that was passed, to reject options a command ignores. -/
  givenFlags : List String := []

/--
Parses `Foo.Bar`, `«a.b».c` (guillemets keep dots inside one component) and numeric components
(`_private.Mod.0.f`), the way Lean prints names. Anything else is an error instead of a
silently different name.
-/
private def parseName (raw : String) : Except String Name := do
  let finishComponent (parent : Name) (component : String) (isQuoted : Bool) : Except String Name :=
    if isQuoted then .ok (.str parent component)
    else if component.isEmpty then .error s!"empty component in name `{raw}`"
    else if component.all Char.isDigit then .ok (.num parent component.toNat!)
    else .ok (.str parent component)
  let mut name : Name := .anonymous
  let mut component := ""
  let mut isQuoted := false
  let mut insideQuote := false
  for c in raw.toList do
    if insideQuote then
      if c == '»' then insideQuote := false else component := component.push c
    else if c == '«' then
      if !component.isEmpty || isQuoted then
        throw s!"unexpected `«` inside a component of name `{raw}`"
      insideQuote := true
      isQuoted := true
    else if c == '.' then
      name ← finishComponent name component isQuoted
      component := ""
      isQuoted := false
    else if isQuoted then
      throw s!"unexpected `{c}` after `»` in name `{raw}`"
    else
      component := component.push c
  if insideQuote then throw s!"unterminated `«` in name `{raw}`"
  finishComponent name component isQuoted

private def canonicalFlag? : String → Option String
  | "--module" | "-m" => some "--module"
  | "--decl" | "-d" => some "--decl"
  | "--out" | "-o" => some "--out"
  | "--ruby-module" => some "--ruby-module"
  | "--standalone" => some "--standalone"
  | "--no-guards" => some "--no-guards"
  | "--source" => some "--source"
  | "--rbs" => some "--rbs"
  | "--ruby" => some "--ruby"
  | "--ruby-lean" => some "--ruby-lean"
  | "--namespace" => some "--namespace"
  | "--methods" => some "--methods"
  | "--level" => some "--level"
  | "--fragment" => some "--fragment"
  | "--fuel" => some "--fuel"
  | "--run" => some "--run"
  | _ => none

private def flagTakesValue (canonicalFlag : String) : Bool :=
  canonicalFlag != "--standalone" && canonicalFlag != "--no-guards" && canonicalFlag != "--run"

private def allowedFlags : String → List String
  | "emit-runtime" => ["--out"]
  | "transpile" => ["--module", "--decl", "--out", "--ruby-module", "--standalone", "--no-guards"]
  | "report" => ["--module", "--decl"]
  | "import-ruby" => ["--source", "--rbs", "--out", "--ruby", "--methods", "--namespace"]
  | "import-ruby-effects" => ["--source", "--rbs", "--out", "--ruby", "--namespace"]
  | "import-ruby-dynamic" => ["--source", "--out", "--ruby", "--ruby-lean", "--namespace", "--fragment", "--fuel", "--run"]
  | "compile-ruby" => ["--level", "--source", "--rbs", "--out", "--ruby", "--ruby-lean", "--methods", "--namespace", "--fragment", "--fuel"]
  | _ => []

private def applyFlag (opts : CliOpts) (flag : String) (value : String) : Except String CliOpts :=
  match flag with
  | "--module" => return { opts with modules := opts.modules ++ [← parseName value] }
  | "--decl" => return { opts with decls := opts.decls ++ [← parseName value] }
  | "--out" => return { opts with outPath := some (System.FilePath.mk value) }
  | "--ruby-module" =>
    if isValidRubyModulePath value then return { opts with rubyModule := some value }
    else throw s!"invalid --ruby-module `{value}` (expected e.g. `Payroll` or `Verified::Payroll`)"
  | "--source" => return { opts with sourcePaths := opts.sourcePaths ++ [System.FilePath.mk value] }
  | "--rbs" => return { opts with rbsPath := some (System.FilePath.mk value) }
  | "--ruby" => return { opts with rubyCommand := value }
  | "--ruby-lean" => return { opts with rubyLeanRoot? := some (System.FilePath.mk value) }
  | "--namespace" => return { opts with namespaceName := some value }
  | "--level" =>
    match value with
    | "auto" => return { opts with compileLevel := .auto }
    | "1" => return { opts with compileLevel := .level1 }
    | "2" => return { opts with compileLevel := .level2 }
    | "3" => return { opts with compileLevel := .level3 }
    | _ => throw s!"invalid --level `{value}` (expected auto, 1, 2, or 3)"
  | "--fragment" => return { opts with fragment? := some value }
  | "--fuel" =>
    match value.toNat? with
    | some n => return { opts with fuel := n }
    | none => throw s!"invalid --fuel `{value}` (expected a non-negative integer)"
  | "--run" => return { opts with runDynamic := true }
  | "--methods" =>
    -- `Name:a?,b` for one class of several, or `a?,b` when there is a single class.
    -- The class name may itself contain `::` (`A::B:a?`), so the list starts after the last `:`.
    let (container, list) := match value.splitOn ":" with
      | [_] => (none, value)
      | parts => (some (":".intercalate parts.dropLast), parts.getLast!)
    let names := (list.splitOn ",").map String.trimAscii |>.map (·.toString) |>.filter (!·.isEmpty)
    if names.isEmpty then throw "--methods needs a comma-separated list of method names" else
    return { opts with methods := opts.methods ++ [(container, names)] }
  | "--standalone" => return { opts with standalone := true }
  | "--no-guards" => return { opts with noGuards := true }
  | _ => throw s!"unknown option: {flag}"

private def parseArgs (args : List String) : Except String CliOpts := do
  let some cmd := args.head? | return {}
  if cmd.startsWith "-" && cmd != "--help" && cmd != "-h" then
    throw s!"expected a command before option `{cmd}` (emit-runtime | transpile | report | import-ruby | import-ruby-effects | import-ruby-dynamic | compile-ruby)"
  unless ["help", "--help", "-h", "emit-runtime", "transpile", "report", "import-ruby", "import-ruby-effects", "import-ruby-dynamic", "compile-ruby"].contains cmd do
    throw s!"unknown command: {cmd}"
  let rest := args.tail.toArray
  let mut opts : CliOpts := { cmd }
  let mut i := 0
  while i < rest.size do
    let given := rest[i]!
    let some flag := canonicalFlag? given | throw s!"unknown option: {given}"
    if flagTakesValue flag then
      let some value := rest[i + 1]? | throw s!"missing value for {given}"
      if value.startsWith "-" then throw s!"missing value for {given} (got option `{value}`)"
      opts := { ← applyFlag opts flag value with givenFlags := opts.givenFlags ++ [flag] }
      i := i + 2
    else
      opts := { ← applyFlag opts flag "" with givenFlags := opts.givenFlags ++ [flag] }
      i := i + 1
  if let some unsupported := opts.givenFlags.find? (!(allowedFlags cmd).contains ·) then
    throw s!"{cmd} does not accept {unsupported}"
  return opts

private def printUsage (toStderr : Bool := false) : IO Unit := do
  let log := if toStderr then IO.eprintln else IO.println
  log "lean_ruby — Lean 4 -> Ruby Transpiler (verified Core -> RubyAST pass; frontend, printer and runtime tested only)"
  log ""
  log "Commands:"
  log "  emit-runtime [--out <path>]"
  log "  transpile --module <Lean.Module> [--decl <Name>] [--ruby-module <Mod>] [--standalone] [--no-guards] [--out <path>]"
  log "  report --module <Lean.Module> [--decl <Name>]"
  log "  import-ruby --source <file.rb>... --rbs <file.rbs> [--methods <Class:a?,b,...>...] [--ruby <ruby>] [--out <path>]   (Ruby -> Lean, pure subset)"
  log "  import-ruby-effects --source <file.rb>... --rbs <file.rbs> [--ruby <ruby>] [--out <path>]   (Level 2 effect subset)"
  log "  import-ruby-dynamic --source <file.rb> [--ruby <ruby4>] [--ruby-lean <dir>] [--namespace <Mod>] [--fragment <name>] [--fuel <n>] [--run] [--out <path>]   (Level 3 RubyCore)"
  log "  compile-ruby --source <file.rb>... [--rbs <file.rbs>] [--level auto|1|2|3] [--methods <...>] [--ruby <ruby>] [--ruby-lean <dir>] [--namespace <Mod>] [--fragment <name>] [--fuel <n>] [--out <path>]"

private def runCoreOnModules (modules : List Name) (x : CoreM α) : IO α := do
  initSearchPath (← findSysroot)
  let imports := (modules.map fun m => { module := m : Import }).toArray
  let env ← importModules imports {}
  let ctx : Core.Context := { fileName := "<lean_ruby>", fileMap := FileMap.ofString "" }
  let (res, _) ← x.toIO ctx { env := env }
  return res

private def writeOutput (out? : Option System.FilePath) (content : String) : IO Unit := do
  match out? with
  | some path =>
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile path content
    IO.eprintln s!"Wrote {path}"
  | none =>
    IO.print content

private def warnAboutUncertifiedOutput (report : TranspileReport) : IO Unit := do
  unless report.skippedDecls.isEmpty do
    IO.eprintln s!"Warning: {report.skippedDecls.length} declaration(s) were not transpiled (see `report`): {String.intercalate ", " (report.skippedDecls.map (·.name))}"
  unless report.unverifiedTheorems.isEmpty do
    IO.eprintln s!"Warning: {report.unverifiedTheorems.length} theorem(s) depend on sorry / non-standard axioms and are not certified: {String.intercalate ", " report.unverifiedTheorems}"
  unless report.unenforcedPropInvariantTypes.isEmpty do
    IO.eprintln s!"Warning: Prop invariants of these types are not enforced by the Ruby boundary guards: {String.intercalate ", " report.unenforcedPropInvariantTypes}"

private def runTranspile (opts : CliOpts) : IO UInt32 := do
  if opts.modules.isEmpty then
    IO.eprintln "Error: transpile requires at least one --module"
    return 1
  let (coreProg, report) ← runCoreOnModules opts.modules (transpileModules opts.modules opts.decls)
  let rubyProg := compileProg coreProg
  let defaultMod := opts.modules.head?.map (fun m => shortLeanName m.toString)
  let emitOpts : EmitOptions :=
    { moduleName := opts.rubyModule.orElse (fun _ => defaultMod)
      preserveModuleName := opts.rubyModule.isSome
      requireRuntime := !opts.standalone
      inlineRuntime := opts.standalone
      enforceInputTypes := !opts.noGuards
      erasedTheorems := report.erasedTheorems
      unverifiedTheorems := report.unverifiedTheorems
      exportedNames := report.exportedDecls }
  -- Why: `printProgram` turns a defective program into an empty string and exit code 0; the CLI
  -- must stop instead of writing an empty Ruby file.
  match printProgram? rubyProg emitOpts with
  | .error message =>
    IO.eprintln s!"Error: {message}"
    return 1
  | .ok rubySource => writeOutput opts.outPath rubySource
  warnAboutUncertifiedOutput report
  return 0

private def runReport (opts : CliOpts) : IO UInt32 := do
  if opts.modules.isEmpty then
    IO.eprintln "Error: report requires at least one --module"
    return 1
  let (coreProg, report) ← runCoreOnModules opts.modules (transpileModules opts.modules opts.decls)
  IO.println s!"Modules: {String.intercalate ", " report.modules}"
  IO.println s!"Exported functions ({report.exportedDecls.length}): {String.intercalate ", " report.exportedDecls}"
  IO.println s!"Lowered helpers ({report.helperDecls.length}): {String.intercalate ", " report.helperDecls}"
  IO.println s!"Core program declarations ({report.programDecls.length}): {String.intercalate ", " report.programDecls}"
  IO.println s!"ADTs / Structures ({coreProg.adts.length}): {String.intercalate ", " (coreProg.adts.map (·.name))}"
  IO.println s!"Erased theorems ({report.erasedTheorems.length}): {String.intercalate ", " report.erasedTheorems}"
  IO.println s!"Uncertified theorems ({report.unverifiedTheorems.length}):"
  for (name, axioms) in report.unverifiedTheoremAxioms do
    IO.println s!"  {name} (depends on {String.intercalate ", " axioms})"
  IO.println s!"Skipped declarations ({report.skippedDecls.length}):"
  for skipped in report.skippedDecls do
    IO.println s!"  {skipped.name}: {skipped.reason}"
  IO.println s!"Types with Prop invariants not enforced at the Ruby boundary ({report.unenforcedPropInvariantTypes.length}): {String.intercalate ", " report.unenforcedPropInvariantTypes}"
  IO.println s!"Unproved semantic obligations ({report.unprovedSemanticObligations.length}): {String.intercalate ", " report.unprovedSemanticObligations}"
  return 0

private def runImportRuby (opts : CliOpts) : IO UInt32 := do
  if opts.sourcePaths.isEmpty then
    IO.eprintln "Error: import-ruby requires --source <file.rb> (repeat it for several classes)"; return 1
  let some rbsPath := opts.rbsPath
    | IO.eprintln "Error: import-ruby requires --rbs <file.rbs> (Ruby has no static types, so the signatures come from RBS)"; return 1
  match ← importRubyToLean { sourcePaths := opts.sourcePaths, rbsPath, rubyCommand := opts.rubyCommand, namespaceName := opts.namespaceName, methods := opts.methods } with
  | .error message =>
    IO.eprintln s!"Error: {message}"
    return 1
  | .ok leanSource =>
    writeOutput opts.outPath leanSource
    return 0

private def runImportRubyEffects (opts : CliOpts) : IO UInt32 := do
  if opts.sourcePaths.isEmpty then
    IO.eprintln "Error: import-ruby-effects requires --source <file.rb> (repeat it for several modules)"; return 1
  let some rbsPath := opts.rbsPath
    | IO.eprintln "Error: import-ruby-effects requires --rbs <file.rbs>"; return 1
  match ← importRubyEffectsToLean
      { sourcePaths := opts.sourcePaths, rbsPath, rubyCommand := opts.rubyCommand, namespaceName := opts.namespaceName } with
  | .error message =>
    IO.eprintln s!"Error: {message}"
    return 1
  | .ok leanSource =>
    writeOutput opts.outPath leanSource
    return 0

private def runImportRubyDynamic (opts : CliOpts) : IO UInt32 := do
  let [sourcePath] := opts.sourcePaths
    | IO.eprintln "Error: import-ruby-dynamic requires exactly one --source <file.rb>"; return 1
  match ← importRubyDynamicToLean {
      sourcePath
      rubyCommand := opts.rubyCommand
      rubyLeanRoot? := opts.rubyLeanRoot?
      namespaceName := opts.namespaceName
      fragment? := opts.fragment?
      fuel := opts.fuel
      runProgram := opts.runDynamic } with
  | .error (code, message) =>
    IO.eprintln s!"Error: {message}"
    return (if code == 0 then 1 else code)
  | .ok output =>
    writeOutput opts.outPath output
    return 0

private def runCompileRuby (opts : CliOpts) : IO UInt32 := do
  match ← compileRubyToLean {
      level := opts.compileLevel
      sourcePaths := opts.sourcePaths
      rbsPath? := opts.rbsPath
      methods := opts.methods
      rubyCommand := opts.rubyCommand
      rubyLeanRoot? := opts.rubyLeanRoot?
      namespaceName := opts.namespaceName
      fragment? := opts.fragment?
      fuel := opts.fuel } with
  | .error (code, message) =>
    IO.eprintln s!"Error: {message}"
    return (if code == 0 then 1 else code)
  | .ok res =>
    for warning in res.warnings do
      IO.eprintln s!"Warning: {warning}"
    writeOutput opts.outPath res.leanSource
    return 0

private def run (args : List String) : IO UInt32 := do
  let opts ←
    match parseArgs args with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln s!"Error: {msg}"
      printUsage (toStderr := true)
      return 1
  match opts.cmd with
  | "help" | "--help" | "-h" =>
    printUsage
    return 0
  | "emit-runtime" =>
    writeOutput opts.outPath leanRuntimeSource
    return 0
  | "transpile" => runTranspile opts
  | "report" => runReport opts
  | "import-ruby" => runImportRuby opts
  | "import-ruby-effects" => runImportRubyEffects opts
  | "import-ruby-dynamic" => runImportRubyDynamic opts
  | "compile-ruby" => runCompileRuby opts
  | other => throw (IO.userError s!"unknown command: {other} (parseArgs accepted it)")

def main (args : List String) : IO UInt32 := do
  try
    run args
  catch e =>
    IO.eprintln s!"Error: {e}"
    return 1
