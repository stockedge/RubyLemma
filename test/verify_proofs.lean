import Lean
import LeanRuby
import LeanRuby.ProofAudit
import Examples
import Rails
import ImportedExamples
import ML50

/-!
Audits every theorem written in the library and model modules this file imports (`LeanRuby.*`,
`Examples.*`, `Rails.*`, `ImportedExamples.*`; `scripts` and the executable roots such as `Main.lean` are not imported, so they are not
audited) and fails unless its axiom closure is within `{propext, Classical.choice, Quot.sound}`.
This rejects `sorryAx` (including `private theorem ... := sorry`), `Lean.ofReduceBool`
(`native_decide`), `Lean.trustCompiler`, and any user-declared `axiom` that a theorem depends on.

`Rails.PolicyExpression` is a required root import: the policy-expression semantics and its
generated-proof audit are not optional modules. A newly added project module that is not imported
by its root file is reported as a failure instead of silently escaping the audit.

## Dynamically generated proofs

`scripts/audit_proofs.sh` also drives generated Lean proofs through this file. Set
`PROOF_AUDIT_FIXTURE_MANIFEST` to a JSON document of the shape

```json
{
  "required_imports": ["Rails.PolicyExpression"],
  "sources": [{
    "path": "/tmp/PolicyEquivalence.lean",
    "theorem_name": "policy_expressions_equivalent",
    "statement": "(env : Env) ...",
    "expected_status": "proved_in_semantics",
    "expected_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "expected_binders": 3,
    "allowed_bv_decide": false
  }]
}
```

For each entry this audit re-elaborates the generated source with an appended
`#check (theorem_name : statement)`, verifies the declaration exists with the recorded number of
assumptions (binders), compares the kernel axiom closure with the recorded audit result, and rejects
`sorryAx`, unrestricted `bv_decide` native axioms, user axioms, unknown `expected_status` values,
missing imports, and unimported project sources. A missing `#print axioms` line is not used as
evidence: the closure is recomputed from the environment.

Run from the repository root: `lake env lean test/verify_proofs.lean`.
-/

open Lean

namespace ProofAudit

/-- Modules shipped with the Lean toolchain. Every other module is project code and is audited. -/
def toolchainModuleRoots : List Name := [`Init, `Std, `Lean, `Lake]

/-- Source directories whose `.lean` files must all be reachable from the imports above. -/
def defaultProjectSourceRoots : List String := ["LeanRuby", "Examples", "Rails", "ImportedExamples", "ML50"]

/-- Modules that must be imported by the audit root. A missing module would silently remove its
theorems from this audit. -/
def defaultRequiredImports : Array String := #["Rails.PolicyExpression"]

/-- Audit statuses that count as proved. `not_proved`, `unsupported`, `unknown`, and a missing
status are never accepted as evidence. -/
def provedStatuses : List String :=
  ["proved_propositionally", "proved_in_semantics", "proved_under_domain_constraints",
   "proved_by_kernel_decide", "proved_by_bv_decide"]

structure Config where
  scanRoot : System.FilePath := "."
  projectSourceRoots : List String := defaultProjectSourceRoots
  requiredImports : Array String := defaultRequiredImports
  scanProjectSources : Bool := true
deriving Inhabited

structure Stats where
  userWrittenTheoremCount : Nat := 0
  generatedLemmaCount : Nat := 0
  disallowedAxioms : Array (Name × List Name) := #[]
  userAxioms : Array Name := #[]
deriving Inhabited

structure Fixture where
  path : String
  theorem_name : String
  statement : String
  expected_status : String
  expected_axioms : Array String := #[]
  expected_binders : Nat := 0
  allowed_bv_decide : Bool := false
deriving FromJson, ToJson, Repr, Inhabited

structure FixtureManifest where
  required_imports : Array String := defaultRequiredImports
  sources : Array Fixture := #[]
deriving FromJson, ToJson, Repr, Inhabited

/-- Module of the constant; `none` for constants of the file being elaborated. -/
def moduleOf? (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!

/-- Decided by defining module, not by the constant's name: `private` names are rooted at `_private`,
and equation lemmas / matchers may live outside the namespace of the declaration they belong to. -/
def isProjectConstant (env : Environment) (name : Name) : Bool :=
  match moduleOf? env name with
  | none => true
  | some moduleName => !toolchainModuleRoots.contains moduleName.getRoot

def rootDirectory (config : Config) (rootDir : String) : System.FilePath :=
  if config.scanRoot.toString == "." then System.FilePath.mk rootDir
  else config.scanRoot / rootDir

def rootModuleFile (config : Config) (rootDir : String) : System.FilePath :=
  if config.scanRoot.toString == "." then System.FilePath.mk s!"{rootDir}.lean"
  else config.scanRoot / s!"{rootDir}.lean"

/-- Relative module name of a scanned source path. The scan root is stripped first so an absolute
fixture root such as `/tmp/proof-audit` still yields `Rails.Orphan` rather than a host path name. -/
def moduleNameOfSource (config : Config) (sourcePath : System.FilePath) : Name :=
  let components := sourcePath.withExtension "" |>.components
  let components :=
    if config.scanRoot.toString == "." then components
    else components.drop config.scanRoot.normalize.components.length
  components.foldl (fun acc part => .str acc part) Name.anonymous

/-- Every `.lean` file under the configured project source roots must be imported, otherwise a
newly added module would silently escape the audit. -/
def findUnimportedProjectModules (env : Environment) (config : Config) : IO (Array Name) := do
  let importedModules := env.header.moduleNames
  let mut unimported : Array Name := #[]
  for rootDir in config.projectSourceRoots do
    let roots := if rootDir == "ML50" then
      [config, { config with scanRoot := rootDirectory config "formal" }]
      else [config]
    for sourceConfig in roots do
      let directory := rootDirectory sourceConfig rootDir
      let sourcePaths ←
        if ← directory.pathExists then directory.walkDir else pure #[]
      let candidatePaths := sourcePaths.push (rootModuleFile sourceConfig rootDir)
      for sourcePath in candidatePaths do
        if sourcePath.extension == some "lean" then
          let moduleName := moduleNameOfSource sourceConfig sourcePath
          if moduleName.getRoot == rootDir.toName && !importedModules.contains moduleName then
            unimported := unimported.push moduleName
  return unimported

def missingRequiredImports (env : Environment) (required : Array String) : Array String :=
  required.filter fun moduleName => !env.header.moduleNames.contains moduleName.toName

def countBinders : Expr → Nat
  | .forallE _ _ body _ => 1 + countBinders body
  | _ => 0

def isBvDecideAxiom (name : Name) : Bool :=
  name.toString.contains "_native.bv_decide.ax_"

def axiomAllowed (allowedBvDecide : Bool) (name : Name) : Bool :=
  LeanRuby.standardAxioms.contains name || (allowedBvDecide && isBvDecideAxiom name)

/-- Audit the current environment. Throws when a source module is not imported, a required module
is missing, a user axiom exists, or a theorem's axiom closure is outside the allowlist. -/
def auditEnvironment (config : Config) : MetaM Stats := do
  let env ← getEnv
  if config.scanProjectSources then
    let unimported ← findUnimportedProjectModules env config
    unless unimported.isEmpty do
      throwError s!"Source modules not imported by their root module (their theorems are unchecked): {unimported}"
  let missing := missingRequiredImports env config.requiredImports
  unless missing.isEmpty do
    throwError s!"Required modules are not imported by the audit root: {missing}"
  let mut stats : Stats := {}
  for (name, constantInfo) in env.constants.toList do
    if isProjectConstant env name then
      match constantInfo with
      | .thmInfo _ =>
        -- Equation lemmas, `match_N.eq_M`, `.injEq`, `sizeOf_spec`, ... have no source position.
        if (← findDeclarationRanges? name).isSome then
          stats := { stats with userWrittenTheoremCount := stats.userWrittenTheoremCount + 1 }
        else
          stats := { stats with generatedLemmaCount := stats.generatedLemmaCount + 1 }
        let usedAxioms : List Name := (← Lean.collectAxioms name).toList
        let disallowed := usedAxioms.filter (!LeanRuby.standardAxioms.contains ·)
        unless disallowed.isEmpty do
          stats := { stats with disallowedAxioms := stats.disallowedAxioms.push (name, disallowed) }
      | .axiomInfo _ =>
        stats := { stats with userAxioms := stats.userAxioms.push name }
      | _ => pure ()
  unless stats.userAxioms.isEmpty do
    let lines := stats.userAxioms.map fun name => s!"  - {name}"
    throwError s!"User-declared axioms found (axioms are not accepted as proof evidence):\n{String.intercalate "\n" lines.toList}"
  unless stats.disallowedAxioms.isEmpty do
    let lines := stats.disallowedAxioms.map fun (name, disallowed) => s!"  - {name}: {disallowed}"
    throwError s!"Disallowed axioms found:\n{String.intercalate "\n" lines.toList}"
  return stats

def loadListEnv (name : String) (default : List String) : IO (List String) := do
  match ← IO.getEnv name with
  | none => return default
  | some value =>
    let parts := value.splitOn "," |>.map (fun part => (String.trimAscii part).copy) |>.filter (!·.isEmpty)
    return if parts.isEmpty then default else parts

def loadConfig : IO Config := do
  let scanRootOption ← IO.getEnv "PROOF_AUDIT_SCAN_ROOT"
  let scanRoot := scanRootOption.getD "."
  let projectSourceRoots ← loadListEnv "PROOF_AUDIT_PROJECT_ROOTS" defaultProjectSourceRoots
  let requiredImports ← loadListEnv "PROOF_AUDIT_REQUIRED_IMPORTS" defaultRequiredImports.toList
  return {
    scanRoot := System.FilePath.mk scanRoot
    projectSourceRoots := projectSourceRoots
    requiredImports := requiredImports.toArray
    scanProjectSources := true
  }

/-- The generated-proof frontend loads the project environment extensions. -/
unsafe def enableInitializers : IO Unit := Lean.enableInitializersExecution

def loadFixtureManifest : IO (Option FixtureManifest) := do
  match ← IO.getEnv "PROOF_AUDIT_FIXTURE_MANIFEST" with
  | none => return none
  | some path =>
    let content ← IO.FS.readFile path
    match Json.parse content with
    | .error error => throw <| IO.userError s!"cannot parse generated-proof manifest {path}: {error}"
    | .ok json =>
      match fromJson? json with
      | .error error => throw <| IO.userError s!"invalid generated-proof manifest {path}: {error}"
      | .ok manifest => return some manifest

def fixtureSourceWithCheck (fixture : Fixture) (source : String) : String :=
  s!"{source}\n\n#check ({fixture.theorem_name} : {fixture.statement})\n"

/-- Re-elaborate a generated proof file in a fresh frontend environment, then check its theorem
name, statement, assumption count, and kernel axiom closure against the recorded audit result. -/
def auditFixture (index : Nat) (requiredImports : Array String) (fixture : Fixture) : MetaM Unit := do
  unless provedStatuses.contains fixture.expected_status do
    throwError s!"Generated proof {fixture.path} is not verified: expected_status {fixture.expected_status} is not a proved status"
  let source ← IO.FS.readFile fixture.path
  let fileName := fixture.path
  let mainModule := Name.mkSimple s!"ProofAuditFixture{index}"
  let some fixtureEnv ←
      Lean.Elab.runFrontend (fixtureSourceWithCheck fixture source) {} fileName mainModule
    | throwError s!"Generated proof {fixture.path} did not elaborate: theorem name, statement, or assumptions do not match the recorded audit result"
  withEnv fixtureEnv do
    let name := fixture.theorem_name.toName
    let some info := fixtureEnv.find? name
      | throwError s!"Generated proof {fixture.path} does not declare {fixture.theorem_name}"
    match info with
    | .thmInfo info =>
      let binders := countBinders info.type
      unless binders == fixture.expected_binders do
        throwError s!"Generated proof {fixture.path} has {binders} assumptions (binders); the audit result recorded {fixture.expected_binders}"
    | _ =>
      throwError s!"Generated proof {fixture.path} declares {fixture.theorem_name}, but it is not a theorem"
    let missing := missingRequiredImports fixtureEnv requiredImports
    unless missing.isEmpty do
      throwError s!"Generated proof {fixture.path} is not tied to the audited root import: missing {missing}"
    let usedAxioms : Array Name ← collectAxioms name
    let actual := usedAxioms.toList.map (·.toString) |>.mergeSort (· < ·)
    let expected := fixture.expected_axioms.toList |>.mergeSort (· < ·)
    unless actual == expected do
      throwError s!"Generated proof {fixture.path} axiom closure {actual} does not match the recorded audit result {expected}"
    let disallowed := usedAxioms.toList.filter (!axiomAllowed fixture.allowed_bv_decide ·)
    unless disallowed.isEmpty do
      throwError s!"Generated proof {fixture.path} depends on disallowed axioms: {disallowed}"
    let stats ← auditEnvironment {
      scanProjectSources := false
      requiredImports := requiredImports
    }
    IO.println s!"Audited generated proof {fixture.path}: {fixture.theorem_name} uses {actual} across {stats.userWrittenTheoremCount} fixture theorems"

end ProofAudit

open ProofAudit in
#eval show MetaM Unit from do
  enableInitializers
  let config ← loadConfig
  unless (← IO.getEnv "PROOF_AUDIT_SKIP_STATIC").isSome do
    let stats ← auditEnvironment config
    IO.println s!"Required audit-root imports verified: {config.requiredImports.toList}"
    IO.println s!"Verified {stats.userWrittenTheoremCount} user-written theorems (+ {stats.generatedLemmaCount} compiler-generated lemmas) use only {LeanRuby.standardAxioms}."
  match ← loadFixtureManifest with
  | none => pure ()
  | some manifest =>
    for (fixture, index) in manifest.sources.zipIdx do
      -- `runFrontend` resets the initializer flag in `withImporting`'s finally block.
      enableInitializers
      auditFixture index manifest.required_imports fixture
