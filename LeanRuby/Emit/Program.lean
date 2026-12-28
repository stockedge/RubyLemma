import LeanRuby.Emit.Adt
import LeanRuby.Emit.Tail
import LeanRuby.Emit.Runtime

/-! # Program printing

Assembles a whole Ruby module from an `RProgram`: exported wrappers (guards, `StackDepthError`
conversion), private `_impl_*`/`_step_*` workers (loops and trampolines from `LeanRuby.Emit.Tail`),
ADT definitions and guards, and the header. `printProgram?` validates the program first. -/

namespace LeanRuby.Emit

open LeanRuby.CoreToRuby

structure EmitOptions where
  moduleName : Option String := none
  /-- Use `moduleName` verbatim (an explicit `--ruby-module`) instead of CamelCasing each part. -/
  preserveModuleName : Bool := false
  requireRuntime : Bool := true
  inlineRuntime : Bool := false
  enforceInputTypes : Bool := true
  erasedTheorems : List String := []
  exportedNames : List String := []
  unverifiedTheorems : List String := []
  deriving Repr

def printWorkerMethod (adts : List AdtInfo) (adtConsts : Std.HashMap String String)
    (ctorConsts : Std.HashMap String String) (adtGuards : Std.HashMap String String)
    (methodNames : Std.HashMap String String) (tailMode : TailMode) (m : RMethod) : String :=
  let initCtx : PrintCtx := { adts, adtConsts, ctorConsts, adtGuards, methodNames }
  let (rbParams, bodyCtx) := m.params.foldl (init := ([], initCtx)) fun (acc, c) param =>
    let (rb, c') := bindLocal c param.name
    (acc ++ [rb], c')
  let rbMethodName := methodNames.getD m.name (methodRubyName m.name)
  let paramList := String.intercalate ", " rbParams
  match tailMode with
  | .plain =>
    s!"def _impl_{rbMethodName}({paramList})\n{indentLines 1 (printExpr bodyCtx m.body false)}\nend"
  | .selfLoop =>
    let owned := ownedAccumulatorParams m
    let loopCtx := { bodyCtx with ownedAccs := Std.HashSet.ofList owned }
    -- The loop mutates its owned accumulators, so it must start from a private copy: the argument
    -- may be a frozen array or one the caller still uses.
    let copyLines := (m.params.zip rbParams).filterMap fun (param, rb) =>
      if owned.contains param.name then some s!"{rb} = {rb}.dup" else none
    let loop := s!"while true\n{indentLines 1 (printExprTail loopCtx (selfLoopStrategy m.name rbParams) m.body)}\nend"
    let bodyStr := String.intercalate "\n" (copyLines ++ [loop])
    s!"def _impl_{rbMethodName}({paramList})\n{indentLines 1 bodyStr}\nend"
  | .trampoline cycleMembers =>
    let stepName := s!"_step_{rbMethodName}"
    let stepBody := printExprTail bodyCtx (trampolineStrategy cycleMembers) m.body
    s!"def _impl_{rbMethodName}({paramList})\n  LeanRuntime.run_tail_calls(self, {stepName}({paramList}))\nend\n\n" ++
    s!"def {stepName}({paramList})\n{indentLines 1 stepBody}\nend"

private def printExportedWrapper (adts : List AdtInfo) (adtConsts : Std.HashMap String String)
    (ctorConsts : Std.HashMap String String) (adtGuards : Std.HashMap String String)
    (methodNames : Std.HashMap String String) (enforceGuards : Bool) (m : RMethod) : String :=
  let initCtx : PrintCtx := { adts, adtConsts, ctorConsts, adtGuards, methodNames }
  let (rbParams, _) := m.params.foldl (init := ([], initCtx)) fun (acc, c) param =>
    let (rb, c') := bindLocal c param.name
    (acc ++ [(rb, param.ty)], c')
  let guardLines :=
    if enforceGuards then
      rbParams.filterMap fun (rb, ty) =>
        (printTypeGuard adtGuards rb rb ty).map fun g => s!"{rb} = {g}"
    else []
  let rbMethodName := methodNames.getD m.name (methodRubyName m.name)
  let paramList := String.intercalate ", " (rbParams.map (fun p => p.1))
  let callLine := s!"_impl_{rbMethodName}({paramList})"
  let fullBody :=
    if guardLines.isEmpty then callLine
    else String.intercalate "\n" guardLines ++ "\n" ++ callLine
  -- Only the exported wrapper converts the error: it runs at the shallowest stack depth, so
  -- rescuing here is safe, and the guards and the worker below it are all covered.
  s!"def {rbMethodName}({paramList})\n{indentLines 1 fullBody}\n" ++
  s!"rescue ::SystemStackError\n  raise LeanRuntime::StackDepthError.new(\"{rbMethodName}\"), cause: nil\nend"

-- The Ruby name of a method depends on the methods declared before it (`foo`, then `foo_2`), so
-- the same Lean program always prints the same names, but inserting a declaration can rename
-- later ones that collide with it.
private def buildMethodNameMap (methods : List RMethod) : Std.HashMap String String :=
  let init : Prod (Std.HashMap String String) (Std.HashSet String) := ({}, {})
  let state := methods.foldl (init := init) fun (m, used) meth =>
    let final := freshName used (methodRubyName meth.name)
    (m.insert meth.name final, used.insert final)
  state.1

def primArity : RPrim -> Nat
  | .intLit _ | .boolLit _ | .strLit _ | .nilLit | .arrayEmpty | .optNone => 0
  | .neg | .intAbs | .maxZero | .boolNot | .strLen | .strByteSize | .intToStr | .boolToStr
  | .arrayReverse | .arrayLen | .optSome | .identity => 1
  | _ => 2

mutual
/-- First structural defect in a method body: something the printer would otherwise paper over
with a made-up Ruby name or a silent `nil` operand. -/
def findDefect (arities : Std.HashMap String Nat) (bound : Std.HashSet String) (e : RExpr) :
    Option String :=
  match e with
  | .litInt _ | .litBool _ | .litStr _ | .litNil | .raiseUnreach => none
  | .var x => if bound.contains x then none else some s!"unbound variable `{x}`"
  | .prim op args =>
    if args.length != primArity op then
      some s!"primitive {repr op} takes {primArity op} operands, got {args.length}"
    else findDefectList arities bound args
  | .dataNew _ _ args => findDefectList arities bound args
  | .dataField _ recv => findDefect arities bound recv
  | .localAssign x rhs body =>
    match findDefect arities bound rhs with
    | some d => some d
    | none => findDefect arities (bound.insert x) body
  | .caseIn discr arms def? =>
    match findDefect arities bound discr with
    | some d => some d
    | none =>
      match findDefectArms arities bound arms with
      | some d => some d
      | none => findDefectOpt arities bound def?
  | .send f args =>
    match arities[f]? with
    | none => some s!"call to unknown method `{f}`"
    | some arity =>
      if arity != args.length then some s!"call to `{f}` passes {args.length} arguments, expected {arity}"
      else findDefectList arities bound args
termination_by sizeOf e

def findDefectList (arities : Std.HashMap String Nat) (bound : Std.HashSet String)
    (args : List RExpr) : Option String :=
  match args with
  | [] => none
  | a :: rest =>
    match findDefect arities bound a with
    | some d => some d
    | none => findDefectList arities bound rest
termination_by sizeOf args

def findDefectArms (arities : Std.HashMap String Nat) (bound : Std.HashSet String)
    (arms : List (CaseArm RExpr)) : Option String :=
  match arms with
  | [] => none
  | { binders, body, .. } :: rest =>
    match findDefect arities (binders.foldl (fun acc b => acc.insert b) bound) body with
    | some d => some d
    | none => findDefectArms arities bound rest
termination_by sizeOf arms

def findDefectOpt (arities : Std.HashMap String Nat) (bound : Std.HashSet String)
    (def? : Option RExpr) : Option String :=
  match def? with
  | none => none
  | some d => findDefect arities bound d
termination_by sizeOf def?
end

def firstDuplicateMethodName? (methods : List RMethod) : Option String :=
  (methods.foldl (init := (({} : Std.HashSet String), (none : Option String))) fun (seen, dup) m =>
    (seen.insert m.name, dup.orElse fun _ => if seen.contains m.name then some m.name else none)).2

private def splitDoubleColonAux (cur : List Char) : List Char -> List (List Char)
  | [] => [cur.reverse]
  | ':' :: ':' :: rest => cur.reverse :: splitDoubleColonAux [] rest
  | c :: rest => splitDoubleColonAux (c :: cur) rest

/-- Matches `^[A-Z]\w*(::[A-Z]\w*)*$` (ASCII only); `A:B` is rejected rather than normalised to `AB`.
`BEGIN` and `END` are Ruby keywords, so `module BEGIN` is a syntax error. -/
def isValidRubyModulePath (path : String) : Bool :=
  (splitDoubleColonAux [] path.toList).all fun segment =>
    match segment with
    | first :: rest =>
      let segStr := String.ofList segment
      segStr != "BEGIN" && segStr != "END" &&
        first.isUpper && rest.all fun c => c.isAlphanum || c == '_'
    | [] => false

def validateProgram (prog : RProgram) : Except String Unit :=
  match firstDuplicateMethodName? prog.methods with
  | some name => .error s!"method `{name}` is defined more than once"
  | none =>
  let arities : Std.HashMap String Nat :=
    prog.methods.foldl (fun acc m => acc.insert m.name m.params.length) {}
  match prog.methods.findSome? fun m =>
      (findDefect arities (m.params.foldl (fun bound param => bound.insert param.name) {}) m.body).map
        fun defect => s!"{m.name}: {defect}" with
  | some defect => .error defect
  | none => .ok ()

private def sortedNames (names : List String) : List String :=
  (names.toArray.qsort (fun a b => decide (a < b))).toList

def printProgramUnchecked (prog : RProgram) (opts : EmitOptions) : String :=
  let methodNames := buildMethodNameMap prog.methods
  let (adtConsts, ctorConsts, adtGuards) := buildAdtTables prog.adts
  let tailModes := classifyTailModes prog.methods
  -- Theorem names come from Lean declarations and may contain any character; they are escaped
  -- so that a newline cannot end the comment and start a line of Ruby code.
  let theoremLine (label : String) (names : List String) : List String :=
    if names.isEmpty then []
    else [s!"# {label}: " ++ String.intercalate ", " ((sortedNames names).map escapeForRubyComment)]
  let headerLines : List String :=
    [ "# frozen_string_literal: true",
      "# Auto-generated by lean_ruby (Lean 4 -> Ruby transpiler).",
      "# Core\u2192Ruby AST step proved (compileProg_sound); printer and runtime are tested only, not proved" ] ++
    theoremLine "Verified & erased theorems" opts.erasedTheorems ++
    theoremLine "Unverified theorems, not certified" opts.unverifiedTheorems
  let requireLines : List String :=
    if opts.inlineRuntime then [leanRuntimeSource.trimAsciiEnd.toString]
    else if opts.requireRuntime then
      [ "require_relative \"lean_runtime\"",
        s!"unless LeanRuntime::RUNTIME_VERSION == {leanRuntimeVersion}\n" ++
        s!"  raise \"incompatible lean_runtime.rb (RUNTIME_VERSION #\{LeanRuntime::RUNTIME_VERSION}, " ++
        s!"this generated code needs {leanRuntimeVersion})\"\nend" ]
    else []
  let adtDefs := (prog.adts.map (printAdtDef adtConsts ctorConsts)).filter (fun s => !s.isEmpty)
  let exportedMethods := prog.methods.filter fun m =>
    opts.exportedNames.isEmpty || opts.exportedNames.contains m.name
  let wrapperDefs := exportedMethods.map (printExportedWrapper prog.adts adtConsts ctorConsts adtGuards methodNames opts.enforceInputTypes)
  let workerDefs := prog.methods.map fun m =>
    printWorkerMethod prog.adts adtConsts ctorConsts adtGuards methodNames (tailModes.getD m.name .plain) m
  let recursiveAdts := recursiveAdtNames adtGuards prog.adts
  let adtGuardDefs :=
    if opts.enforceInputTypes then
      prog.adts.filterMap (printAdtGuard adtConsts ctorConsts adtGuards recursiveAdts)
    else []
  let guardSchemaDef :=
    if opts.enforceInputTypes then
      printGuardSchema adtConsts ctorConsts adtGuards (guardSchemaAdtNames adtGuards prog.adts recursiveAdts) prog.adts
    else none
  let privateParts := workerDefs ++ adtGuardDefs
  let privateSection :=
    if privateParts.isEmpty then []
    else ["private\n\n" ++ String.intercalate "\n\n" privateParts]
  let innerSections :=
    (if adtDefs.isEmpty then [] else [String.intercalate "\n\n" adtDefs]) ++
    (guardSchemaDef.toList) ++
    (if wrapperDefs.isEmpty then [] else [String.intercalate "\n\n" wrapperDefs]) ++
    privateSection
  let body := String.intercalate "\n\n" innerSections
  let wrappedBody :=
    match opts.moduleName with
    | some modNm =>
      let nameParts := (modNm.splitOn "::").filter (fun s => !s.isEmpty)
      let modParts := if opts.preserveModuleName then nameParts else nameParts.map toConstPart
      match modParts with
      | [] => s!"module LeanMod\n  extend self\n\n{indentLines 1 body}\nend"
      | _ =>
        let inner := s!"module {modParts.getLast!}\n  extend self\n\n{indentLines 1 body}\nend"
        modParts.dropLast.foldr (fun outer acc => s!"module {outer}\n{indentLines 1 acc}\nend") inner
    | none => body
  let allParts :=
    [String.intercalate "\n" headerLines] ++
    requireLines ++
    [wrappedBody]
  String.intercalate "\n\n" allParts ++ "\n"

/-- Prints `prog` as a Ruby module, or reports the first defect that makes it unprintable. -/
def printProgram? (prog : RProgram) (opts : EmitOptions := {}) : Except String String := do
  if opts.preserveModuleName then
    if let some name := opts.moduleName then
      unless isValidRubyModulePath name do
        throw s!"invalid Ruby module name `{name}` (expected e.g. `Payroll` or `Outer::Inner`)"
  validateProgram prog
  return printProgramUnchecked prog opts

/-- `printProgram?` for callers that cannot handle an error. A defective program yields `""` plus a
`PANIC` message on stderr, and the process still exits 0: `panic!` does not abort in compiled Lean.
Command-line entry points must call `printProgram?` and exit non-zero on `.error` instead. -/
def printProgram (prog : RProgram) (opts : EmitOptions := {}) : String :=
  match printProgram? prog opts with
  | .ok ruby => ruby
  | .error defect => panic! s!"lean_ruby printer: refusing to print an invalid program: {defect}"

end LeanRuby.Emit
