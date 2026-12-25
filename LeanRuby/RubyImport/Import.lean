import Lean
import LeanRuby.RubyImport.LeanPrinter
import LeanRuby.RubyImport.Elaborate
import LeanRuby.RubyImport.EffectImport
import LeanRuby.RubyImport.ParsePrism
import LeanRuby.RubyImport.Rbs

/-!
# `import-ruby`: Ruby source + RBS to Lean source

The one `IO` step is running `scripts/parse_ruby.rb` (Prism and the RBS parser are Ruby libraries).
Everything after it is pure: JSON to surface syntax (`ParsePrism`), typing and lifting with
translation validation (`Lift`), printing (`LeanPrinter`).
-/

namespace LeanRuby.RubyImport

open Lean

structure ImportOptions where
  /-- The Ruby files; each defines one module or class. -/
  sourcePaths : List System.FilePath
  rbsPath : System.FilePath
  /-- The namespace of the shared enums and records; by default the first container's name. -/
  namespaceName : Option String := none
  /-- The methods of a class to import: `(some "Name", names)` for `--methods Name:a?,b`, or
  `(none, names)` for a bare `--methods a?,b` when there is a single class. A module imports all of
  its `def self.` methods. -/
  methods : List (Option String × List String) := []
  /-- Ruby executable that has the `prism` and `rbs` gems (both ship with Ruby 3.4). -/
  rubyCommand : String := "ruby"

/-- `scripts/parse_ruby.rb` of this checkout: next to the working directory when run with
`lake exe` from the project root, else relative to the `lean_ruby` binary in `.lake/build/bin`. -/
private def findParserScript : IO System.FilePath := do
  let relative : System.FilePath := "scripts" / "parse_ruby.rb"
  let appPath ← IO.appPath
  let projectRoots := [(← IO.currentDir)] ++
    (appPath.parent.bind fun bin => bin.parent.bind fun build => build.parent.bind fun lake => lake.parent).toList
  for root in projectRoots do
    if ← (root / relative).pathExists then return root / relative
  throw (IO.userError s!"cannot find {relative}; run `lake exe lean_ruby` from the project root")

private def runParser (options : ImportOptions) (sourcePath : System.FilePath) : IO Json := do
  let script ← findParserScript
  let output ← try
      IO.Process.output
        { cmd := options.rubyCommand
          args := #[script.toString, "--source", sourcePath.toString, "--rbs", options.rbsPath.toString] }
    catch error =>
      throw (IO.userError s!"cannot run `{options.rubyCommand}` ({error}); pass --ruby <path to a Ruby with the prism and rbs gems>")
  -- Lean reports a failed `exec` as the child's exit code 255 plus this text on stderr, not as an IO error.
  if output.stderr.startsWith "could not execute external process" then
    throw (IO.userError s!"cannot run `{options.rubyCommand}`; pass --ruby <path to a Ruby with the prism and rbs gems>")
  unless output.exitCode == 0 do
    -- parse_ruby.rb already formatted the message as `file:line:column: ...`.
    throw (IO.userError output.stderr.trimAscii.toString)
  match Json.parse output.stdout with
  | .ok json => pure json
  | .error message => throw (IO.userError s!"parse_ruby.rb printed invalid JSON: {message}")

/-- Words in the middle of tactic syntax (`simp at h`, `simp only [..] using ..`). Lean lexes them
as keywords inside a whole file even though parsing a lone command with `runParserCategory` accepts
them as names, so the parser probe below cannot see them. -/
private def contextualKeywords : List String :=
  ["at", "only", "using", "generalizing", "says", "with", "from", "in"]

/-- Which words cannot be plain identifiers: Lean's own parser answers for keywords (`def`, `match`,
`prefix`, ...), so that list cannot go stale; `contextualKeywords` covers what the parser probe
misses. Quoting a word that did not need it is harmless. -/
private def loadReservedWordPredicate : IO (String → Bool) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  pure fun word =>
    contextualKeywords.contains word ||
      (Lean.Parser.runParserCategory env `command s!"def {word} ({word} : Nat) : Nat := {word}").toOption.isNone

/-- The generated Lean source, or the first reason the Ruby cannot be translated exactly. -/
def importRubyToLean (options : ImportOptions) : IO (Except String String) := do
  let isReservedWord ← loadReservedWordPredicate
  let mut parsedSources : List (System.FilePath × Json) := []
  for sourcePath in options.sourcePaths do
    parsedSources := parsedSources ++ [(sourcePath, ← runParser options sourcePath)]
  let some (_, firstParsed) := parsedSources.head?
    | return .error "import-ruby needs at least one --source"
  let sourceName := ", ".intercalate (options.sourcePaths.map fun p => p.fileName.getD p.toString)
  let rbsName := options.rbsPath.fileName.getD options.rbsPath.toString
  let singleClassSelection : Option (List String) := (options.methods.find? (·.1.isNone)).map (·.2)
  -- A bare `--methods a?,b` names the methods of the single top-level class; a nested class
  -- (`Outer::Scope`) is only imported when it is named.
  let selectFor (topLevel : Bool) (container : String) : Option (List String) :=
    ((options.methods.find? (·.1 == some container)).map (·.2)) <|>
      (if options.sourcePaths.length == 1 && topLevel then singleClassSelection else none)
  let translation : Except String String := do
    let mut modules : List (String × RbModule) := []
    for (sourcePath, parsed) in parsedSources do
      let ast ← parsed.getObjVal? "ast"
      modules := modules ++ (← parseRubyModule sourcePath.toString selectFor ast).map (sourcePath.toString, ·)
    let rbsEnv ← parseRbsEnv options.rbsPath.toString (← firstParsed.getObjVal? "declarations")
    let imported ← liftProgram options.rbsPath.toString modules rbsEnv
    -- The printer works on Core, which has no source positions, so its errors name only the files.
    (printLeanModule isReservedWord (options.namespaceName.getD imported.moduleName) sourceName rbsName imported.containers imported.core).mapError fun message =>
      s!"{sourceName}: {message}"
  pure translation

/-- Translate the Level 2 effect subset (`LeanRuby::Effects`, transactions, branches, `raise`,
and pure Level 1 helper calls via `Program.coreCall`). Unsupported Ruby is rejected with
`file:line:column`; this never routes silently into Level 3. -/
def importRubyEffectsToLean (options : ImportOptions) : IO (Except String String) := do
  let isReservedWord ← loadReservedWordPredicate
  let mut parsedSources : List (System.FilePath × Json) := []
  for sourcePath in options.sourcePaths do
    parsedSources := parsedSources ++ [(sourcePath, ← runParser options sourcePath)]
  let some (_, firstParsed) := parsedSources.head?
    | return .error "import-ruby-effects needs at least one --source"
  let rbsName := options.rbsPath.fileName.getD options.rbsPath.toString
  let translation : Except String String := do
    let rbsEnv ← parseRbsEnv rbsName (← firstParsed.getObjVal? "declarations")
    let mut rbModules : List RbModule := []
    for (sourcePath, parsed) in parsedSources do
      let ast ← parsed.getObjVal? "ast"
      rbModules := rbModules ++ (← parseRubyModule sourcePath.toString (fun _ _ => none) ast)
    importRubyEffectsV2 isReservedWord options.rbsPath.toString rbModules rbsEnv options.namespaceName
  pure translation

structure DynamicImportOptions where
  sourcePath : System.FilePath
  rubyCommand : String := "ruby"
  rubyLeanRoot? : Option System.FilePath := none
  namespaceName : Option String := none
  fragment? : Option String := none
  fuel : Nat := 100000
  runProgram : Bool := false

private def findRubyLeanRoot (explicit? : Option System.FilePath) : IO System.FilePath := do
  if let some p := explicit? then
    if ← (p / "desugar" / "bin" / "export-json").pathExists then return p
    throw (IO.userError s!"ruby-lean root `{p}` is missing desugar/bin/export-json")
  if let some envRoot ← IO.getEnv "RUBY_LEAN_ROOT" then
    let p := System.FilePath.mk envRoot
    if ← (p / "desugar" / "bin" / "export-json").pathExists then return p
  let appPath ← IO.appPath
  let relative : System.FilePath := "vendor" / "ruby-lean"
  let projectRoots := [(← IO.currentDir)] ++
    (appPath.parent.bind fun bin => bin.parent.bind fun build => build.parent.bind fun lake => lake.parent).toList
  for root in projectRoots do
    if ← (root / relative / "desugar" / "bin" / "export-json").pathExists then
      return root / relative
  throw (IO.userError "cannot find vendor/ruby-lean (pass --ruby-lean <path> or set RUBY_LEAN_ROOT)")

private def isRuby4OrNewer (rubyCmd : String) : IO Bool := do
  let res ← try
      IO.Process.output { cmd := rubyCmd, args := #["-e", "exit(RUBY_VERSION.split('.').first.to_i >= 4 ? 0 : 1)"] }
    catch _ =>
      return false
  pure (res.exitCode == 0)

private def resolveDynamicRuby (explicit : String) : IO String := do
  if explicit != "ruby" then
    unless ← isRuby4OrNewer explicit do
      throw (IO.userError s!"ruby-lean's desugarer requires CRuby 4.0 or newer (got `{explicit}`)")
    return explicit
  if let some envRuby ← IO.getEnv "RUBY_BIN" then
    if ← isRuby4OrNewer envRuby then
      return envRuby
  if ← isRuby4OrNewer "ruby" then
    return "ruby"
  for spec in ["ruby@4.0.10", "ruby@4"] do
    let miseOut ← try
        IO.Process.output { cmd := "mise", args := #["where", spec] }
      catch _ =>
        continue
    if miseOut.exitCode == 0 then
      let candidate := (System.FilePath.mk miseOut.stdout.trimAscii.toString / "bin" / "ruby").toString
      if ← isRuby4OrNewer candidate then
        return candidate
  throw (IO.userError "ruby-lean's desugarer requires CRuby 4.0 or newer; pass --ruby <path to ruby 4> or set RUBY_BIN")

private def runProcessWithStdin (cmd : String) (args : Array String) (stdinText : String) :
    IO IO.Process.Output := do
  let child ← IO.Process.spawn {
    cmd
    args
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  child.stdin.putStr stdinText
  let (_, child) ← child.takeStdin
  let stdout ← child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let exitCode ← child.wait
  pure { exitCode, stdout, stderr }

private def sanitizeNamespaceStem (path : System.FilePath) : String :=
  let raw := path.fileStem.getD "RubyDynamic"
  let parts := raw.splitOn "_" |>.map String.capitalize
  let candidate := "".intercalate parts
  if candidate.isEmpty || !(candidate.front.isAlpha || candidate.front == '_') then
    "RubyDynamic"
  else candidate

/-- Translate Ruby via `vendor/ruby-lean`'s official Prism desugarer and `rubycore --lean-term`
(or execute via `rubycore` when `runProgram` is true). Preserves non-zero gate exit codes (`3`
unsupported syntax, `4` unsupported export, `2` parse error). -/
def importRubyDynamicToLean (options : DynamicImportOptions)
    (provenanceComment? : Option String := none) : IO (Except (UInt32 × String) String) := do
  unless ← options.sourcePath.pathExists do
    return .error (2, s!"Ruby source file not found: {options.sourcePath}")
  let rubyLeanRoot ← try findRubyLeanRoot options.rubyLeanRoot? catch e => return .error (2, e.toString)
  let exporter := rubyLeanRoot / "desugar" / "bin" / "export-json"
  let rubycoreBin ← match ← IO.getEnv "RUBYCORE_BIN" with
    | some p => pure (System.FilePath.mk p)
    | none => pure (rubyLeanRoot / "ruby-lean" / ".lake" / "build" / "bin" / "rubycore")
  unless ← rubycoreBin.pathExists do
    return .error (2, s!"rubycore executable not found at `{rubycoreBin}`; build vendor/ruby-lean/ruby-lean first")
  let rubyCmd ← try resolveDynamicRuby options.rubyCommand catch e => return .error (2, e.toString)
  let exported ← IO.Process.output { cmd := rubyCmd, args := #[exporter.toString, options.sourcePath.toString] }
  unless exported.exitCode == 0 do
    let msg := exported.stderr.trimAscii.toString
    return .error (exported.exitCode, if msg.isEmpty then s!"export-json failed with exit {exported.exitCode}" else msg)
  let rubycoreArgs := if options.runProgram then #["--fuel", toString options.fuel] else #["--lean-term"]
  let decoded ← runProcessWithStdin rubycoreBin.toString rubycoreArgs exported.stdout
  unless decoded.exitCode == 0 do
    let msg := decoded.stderr.trimAscii.toString
    return .error (decoded.exitCode, if msg.isEmpty then s!"rubycore failed with exit {decoded.exitCode}" else msg)
  if options.runProgram then
    return .ok decoded.stdout
  let isReservedWord ← loadReservedWordPredicate
  let rawNs := options.namespaceName.getD (sanitizeNamespaceStem options.sourcePath)
  let ns ← match leanIdent isReservedWord rawNs with
    | .ok name => pure name
    | .error err => return .error (1, s!"invalid dynamic namespace `{rawNs}`: {err}")
  let sourceName := options.sourcePath.fileName.getD options.sourcePath.toString
  let fragLine := match options.fragment? with
    | some f => s!"\nFragment: `{f}`"
    | none => ""
  let provLine := match provenanceComment? with
    | some p => s!"\n{p}"
    | none => ""
  let termText := decoded.stdout.trimAscii.toString
  return .ok s!"/-
Generated by `lean_ruby import-ruby-dynamic` (Level 3 `RubyCore` dynamic semantics).
Source: `{sourceName}`{fragLine}{provLine}
-/
import RubyCore.Syntax
import RubyCore.Booted
import RubyCore.Interp

namespace {ns}

def program : RubyCore.Expr :=
  {termText}

def bootedMachine : RubyCore.Machine :=
  RubyCore.Machine.initOn RubyCore.Booted.heap program

def runProgram (fuel : Nat := {options.fuel}) : RubyCore.Interp.RunResult :=
  RubyCore.Interp.run fuel bootedMachine

end {ns}
"

inductive CompileLevel where
  | auto
  | level1
  | level2
  | level3
  deriving Repr, BEq

structure CompileOptions where
  level : CompileLevel := .auto
  sourcePaths : List System.FilePath
  rbsPath? : Option System.FilePath := none
  methods : List (Option String × List String) := []
  rubyCommand : String := "ruby"
  rubyLeanRoot? : Option System.FilePath := none
  namespaceName : Option String := none
  fragment? : Option String := none
  fuel : Nat := 100000

structure CompileResult where
  selectedLevel : Nat
  leanSource : String
  routeReason : String
  warnings : List String := []

/-- Unified 3-level Ruby → Lean router.
Explicit `--level 1` and `--level 2` fail closed without falling back.
`--level auto` tries Level 1 (pure RBS), then Level 2 (typed effects), and falls back to Level 3
(`RubyCore`) only with explicit provenance comments and warnings naming why earlier levels did not apply. -/
def compileRubyToLean (options : CompileOptions) : IO (Except (UInt32 × String) CompileResult) := do
  if options.sourcePaths.isEmpty then
    return .error (1, "compile-ruby requires at least one --source <file.rb>")
  match options.level with
  | .level1 =>
      let some rbsPath := options.rbsPath?
        | return .error (1, "compile-ruby --level 1 requires --rbs <file.rbs>")
      match ← importRubyToLean { sourcePaths := options.sourcePaths, rbsPath, rubyCommand := options.rubyCommand, namespaceName := options.namespaceName, methods := options.methods } with
      | .error msg => return .error (1, msg)
      | .ok src =>
          let hdr := "/- Compiler route: Level 1 (pure LeanRuby.CoreToRuby subset) -/\n"
          return .ok { selectedLevel := 1, leanSource := hdr ++ src, routeReason := "explicit --level 1" }
  | .level2 =>
      let some rbsPath := options.rbsPath?
        | return .error (1, "compile-ruby --level 2 requires --rbs <file.rbs>")
      match ← importRubyEffectsToLean { sourcePaths := options.sourcePaths, rbsPath, rubyCommand := options.rubyCommand, namespaceName := options.namespaceName } with
      | .error msg => return .error (1, msg)
      | .ok src =>
          let hdr := "/- Compiler route: Level 2 (LeanRuby.Effect.Program IR) -/\n"
          return .ok { selectedLevel := 2, leanSource := hdr ++ src, routeReason := "explicit --level 2" }
  | .level3 =>
      let [singlePath] := options.sourcePaths
        | return .error (1, "compile-ruby --level 3 accepts a single --source <file.rb>")
      match ← importRubyDynamicToLean {
          sourcePath := singlePath, rubyCommand := options.rubyCommand,
          rubyLeanRoot? := options.rubyLeanRoot?, namespaceName := options.namespaceName,
          fragment? := options.fragment?, fuel := options.fuel } (some "Compiler route: Level 3 (explicit --level 3)") with
      | .error e => return .error e
      | .ok src =>
          return .ok { selectedLevel := 3, leanSource := src, routeReason := "explicit --level 3" }
  | .auto =>
      match options.rbsPath? with
      | some rbsPath =>
          match ← importRubyToLean { sourcePaths := options.sourcePaths, rbsPath, rubyCommand := options.rubyCommand, namespaceName := options.namespaceName, methods := options.methods } with
          | .ok src =>
              let hdr := "/- Compiler route: Level 1 (pure LeanRuby.CoreToRuby subset) -/\n"
              return .ok { selectedLevel := 1, leanSource := hdr ++ src, routeReason := "Level 1 pure RBS-typed subset" }
          | .error l1Msg =>
              match ← importRubyEffectsToLean { sourcePaths := options.sourcePaths, rbsPath, rubyCommand := options.rubyCommand, namespaceName := options.namespaceName } with
              | .ok src =>
                  let warn := s!"compile-ruby: routed to Level 2 (Level 1 ineligible: {l1Msg})"
                  let hdr := s!"/- Compiler route: Level 2 (LeanRuby.Effect.Program IR; Level 1 ineligible: {l1Msg}) -/\n"
                  return .ok { selectedLevel := 2, leanSource := hdr ++ src, routeReason := warn, warnings := [warn] }
              | .error l2Msg =>
                  let [singlePath] := options.sourcePaths
                    | return .error (1, s!"Level 1 failed ({l1Msg}); Level 2 failed ({l2Msg}); Level 3 fallback requires a single --source file")
                  let warn := s!"compile-ruby: fell back to Level 3 RubyCore (Level 1: {l1Msg} | Level 2: {l2Msg})"
                  let dynamicRuby ← if ← isRuby4OrNewer options.rubyCommand then pure options.rubyCommand else pure "ruby"
                  match ← importRubyDynamicToLean {
                      sourcePath := singlePath, rubyCommand := dynamicRuby,
                      rubyLeanRoot? := options.rubyLeanRoot?, namespaceName := options.namespaceName,
                      fragment? := options.fragment?, fuel := options.fuel } (some warn) with
                  | .error (code, l3Msg) =>
                      return .error (code, s!"all compiler levels rejected input:\n  Level 1: {l1Msg}\n  Level 2: {l2Msg}\n  Level 3: {l3Msg}")
                  | .ok src =>
                      return .ok { selectedLevel := 3, leanSource := src, routeReason := warn, warnings := [warn] }
      | none =>
          let [singlePath] := options.sourcePaths
            | return .error (1, "compile-ruby without --rbs requires a single --source for Level 3 RubyCore")
          let warn := "compile-ruby: no --rbs provided; Level 1 and Level 2 require RBS, falling back to Level 3 RubyCore"
          match ← importRubyDynamicToLean {
              sourcePath := singlePath, rubyCommand := options.rubyCommand,
              rubyLeanRoot? := options.rubyLeanRoot?, namespaceName := options.namespaceName,
              fragment? := options.fragment?, fuel := options.fuel } (some warn) with
          | .error e => return .error e
          | .ok src =>
              return .ok { selectedLevel := 3, leanSource := src, routeReason := warn, warnings := [warn] }

end LeanRuby.RubyImport
