import Lean
import Rails.QuintAst

open Lean
open Rails.QuintAst

def finiteActionRuntimeFixture (guard : GuardEnvironment) (key : String := "") :
    RuntimeEnvironment :=
  guardRuntimeEnvironment guard ++ [
    ("lastStatus", .nat 200), ("approverFirst", .nat 1), ("approverSecond", .nat 1),
    ("trace", .sequence []), ("actorTrace", .sequence []), ("dayTrace", .sequence []),
    ("statusHistory", .sequence []), ("usedHistory", .sequence []),
    ("actorHistory", .sequence []), ("requestHistory", .sequence []),
    ("requestKeyFirst", .text ""), ("requestKeySecond", .text ""), ("key", .text key),
    ("transactionDepth", .nat 0), ("effectTrace", .sequence []),
    ("operationHistory", .sequence []), ("operationRequestHistory", .sequence []),
    ("operationActorHistory", .sequence []), ("operationDayHistory", .sequence [])
  ]

def checkFiniteActionExecutionPath (expression : RawExpr)
    (environment : RuntimeEnvironment) : Except String Unit := do
  match expression with
  | .lambda _ body =>
      match hTree : rawFiniteActionTreeOfExpr body with
      | none => throw "finite action tree decoder rejected an emitted action"
      | some decoded =>
          let tree := decoded.val
          let _roundTrip : tree.toRawExpr = body := decoded.property
          have hSafe : tree.syntaxSafe = true :=
            rawFiniteActionTreeOfExpr_success_syntaxSafe body decoded hTree
          match hRun : evalRawActionCore 99 environment body with
          | none => throw "emitted action did not produce a successful core execution"
          | some updates =>
              if hFuel : tree.height + 1 ≤ 99 then
                have hTreeRun : evalRawActionCore 99 environment tree.toRawExpr =
                    some updates := by
                  rw [decoded.property]
                  exact hRun
                let _selectedPathWriteValues :=
                  rawFiniteActionTree_success_path_writes_observed tree
                    99 environment updates hFuel hSafe hTreeRun
                pure ()
              else throw "decoded action tree exceeds the path theorem fuel"
  | _ => throw "emitted action is not a lambda"

def runEmittedAction (root : Json) (actionName : String)
    (environment : RuntimeEnvironment) : Except String RuntimeEnvironment := do
  let expression ← match actionRawExpression root actionName with
    | some value => pure value
    | none => throw s!"missing parsed {actionName} action"
  checkFiniteActionExecutionPath expression environment
  match runRawAction 100 environment expression with
  | some next => pure next
  | none => throw s!"parsed {actionName} action was not executable in its finite environment"

def expectRuntimeNat (environment : RuntimeEnvironment) (field : String)
    (expected : Nat) : Except String Unit := do
  match runtimeLookup environment field with
  | some (.nat actual) =>
      unless actual == expected do
        throw s!"{field}: expected {expected}, got {actual}"
  | value => throw s!"{field}: expected Nat result, got {reprStr value}"

def expectRuntimeSetMember (environment : RuntimeEnvironment) (field : String)
    (expected : RuntimeValue) : Except String Unit := do
  match runtimeLookup environment field with
  | some (.set values) =>
      unless runtimeMember expected values do
        throw s!"{field}: expected set to contain {reprStr expected}"
  | value => throw s!"{field}: expected Set result, got {reprStr value}"

def expectRuntimeSequence (environment : RuntimeEnvironment) (field : String)
    (expected : List RuntimeValue) : Except String Unit := do
  match runtimeLookup environment field with
  | some (.sequence actual) =>
      unless actual.length == expected.length do
        throw s!"{field} length mismatch: expected {expected.length}, got {actual.length}"
      for (actualValue, expectedValue) in List.zip actual expected do
        unless runtimeValueEq actualValue expectedValue do
          throw s!"{field} mismatch: expected {reprStr expectedValue}, got {reprStr actualValue}"
  | value => throw s!"{field}: expected sequence result, got {reprStr value}"

def expectRuntimeEffectTrace (environment : RuntimeEnvironment) (expected : List String) :
    Except String Unit := do
  match runtimeLookup environment "effectTrace" with
  | some (.sequence actualEffects) =>
      unless actualEffects.length == expected.length do
        throw s!"effectTrace length mismatch: {actualEffects.length}"
      for (actual, expectedEvent) in List.zip actualEffects expected do
        match actual with
        | .text event =>
            unless event == expectedEvent do
              throw s!"effectTrace mismatch: expected {expectedEvent}, got {event}"
        | value => throw s!"effectTrace item is not text: {reprStr value}"
  | value => throw s!"effectTrace: expected sequence result, got {reprStr value}"

def checkLeafAstContracts (root : Json) : IO (PLift (LeafAstContractEvidence root)) := do
  if hExpressions : leafActionExpressionsSupported root = true then
    if hGuards : leafActionGuardsRecognized root = true then
      if hGuardPaths : leafActionGuardPathsRecognized root = true then
        if hPathWrites : leafActionPathWriteFieldsRecognized root = true then
          if hPathValues : leafActionPathValuesRecognized root = true then
            if hBusiness : leafBusinessAssignmentsRecognized root = true then
              if hHistory : leafHistoryAssignmentsRecognized root = true then
                if hModeled : leafAssignmentsUseOnlyModeledState root = true then
                  let evidence : LeafAstContractEvidence root :=
                    leafAstContractEvidence_of_recognized root hExpressions hGuards
                      hGuardPaths hPathWrites hPathValues hBusiness hHistory hModeled
                  for (actionName, _) in expectedBusinessAssignments do
                    let expression ← match actionRawExpression root actionName with
                      | some value => pure value
                      | none => throw <| IO.userError s!"missing parsed {actionName} action"
                    -- Exercise the finite-tree decoder on the actual emitted
                    -- lambda. Its result carries a Lean equality proving
                    -- that reifying the decoded tree reconstructs this AST;
                    -- this covers mixed guards, writes, and nested branches.
                    match hDecoded : rawFiniteActionLambdaTree? expression with
                    | some decoded =>
                        let _roundTrip : RawExpr.lambda decoded.1.1
                            decoded.1.2.toRawExpr = expression := decoded.2
                        let tree := decoded.1.2
                        have hSafe : tree.syntaxSafe = true := by
                          have hValue : rawFiniteActionLambdaTreeValue? expression =
                              some decoded.1 := by
                            rw [rawFiniteActionLambdaTreeValue_eq_projection]
                            simpa [rawFiniteActionLambdaTreeProjection?] using
                              congrArg (Option.map Subtype.val) hDecoded
                          exact rawFiniteActionLambdaTreeValue_success_syntaxSafe
                            expression decoded.1 hValue
                        if hFuel : tree.height + 2 < rawExprDecodeFuelBound then
                          have hTreePaths := rawFiniteActionTree_pathAssignments_exact tree
                            (rawExprDecodeFuelBound - 2) (by omega) hSafe
                          have hBodyPaths : rawActionPathAssignmentsFuel
                              (rawExprDecodeFuelBound - 1) tree.toRawExpr =
                              tree.pathAssignments := by
                            simpa [rawExprDecodeFuelBound] using hTreePaths
                          have hAstPaths : rawActionPathAssignments expression =
                              tree.pathAssignments := by
                            rw [← decoded.2]
                            simp only [rawActionPathAssignments]
                            exact hBodyPaths
                          let _pathCorrespondence := hAstPaths
                          pure ()
                        else
                          throw <| IO.userError s!"{actionName}: action tree exceeds the proven path-extraction fuel"
                    | none =>
                        throw <| IO.userError s!"{actionName}: emitted action is outside the finite action-tree grammar"
                    let pathWrites := rawActionPathAssignments expression
                    unless pathWrites.map Prod.fst == rawActionGuardPaths expression do
                      throw <| IO.userError s!"{actionName}: path-indexed write extractor changed guard paths"
                    unless (rawAssignments expression).all (fun assignment =>
                        pathWrites.any fun (_, assignments) => assignments.contains assignment) do
                      throw <| IO.userError s!"{actionName}: an extracted write is absent from all guard paths"
                  pure ⟨evidence⟩
                else throw <| IO.userError "leaf modeled-write gate failed"
              else throw <| IO.userError "leaf history-assignment gate failed"
            else throw <| IO.userError "leaf business-assignment gate failed"
          else throw <| IO.userError "leaf path-value gate failed"
        else throw <| IO.userError "leaf path-write gate failed"
      else throw <| IO.userError "leaf guard-path gate failed"
    else throw <| IO.userError "leaf guard gate failed"
  else throw <| IO.userError "leaf expression decoder/support gate failed"

def parsedActionExpression (root : Json) (actionName : String) :
    Except String { expression : RawExpr //
      actionRawExpression root actionName = some expression } :=
  match actionRawExpression root actionName with
  | some value => .ok ⟨value, rfl⟩
  | none => .error s!"missing parsed {actionName} action for AST-to-execution contract"

def checkAcceptedActionPathContract (root : Json)
    (evidence : PLift (LeafAstContractEvidence root))
    (actionName : String) (pathFields : List (List String))
    (hPathFields : (actionName, pathFields) ∈ expectedActionPathWriteFields)
    (environment : RuntimeEnvironment) : Except String Unit := do
  let result ← parsedActionExpression root actionName
  let expression := result.val
  have hExpression := result.property
  match hDecoded : rawFiniteActionLambdaTree? expression with
  | none => throw s!"{actionName} was not accepted by the finite action-tree decoder"
  | some decoded =>
      let parameters := decoded.1.1
      let tree := decoded.1.2
      have hTree : expression = RawExpr.lambda parameters tree.toRawExpr := decoded.2.symm
      have hSafe : tree.syntaxSafe = true := by
        have hValue : rawFiniteActionLambdaTreeValue? expression = some decoded.1 := by
          rw [rawFiniteActionLambdaTreeValue_eq_projection]
          simpa [rawFiniteActionLambdaTreeProjection?] using
            congrArg (Option.map Subtype.val) hDecoded
        exact rawFiniteActionLambdaTreeValue_success_syntaxSafe expression decoded.1 hValue
      if hContractHeight : tree.height + 2 < rawExprDecodeFuelBound then
        match hRun : evalRawActionCore rawExprDecodeFuelBound environment expression with
        | none => throw s!"{actionName} did not execute in the accepted-path fixture"
        | some updates =>
            let _accepted := acceptedLeafAction_finiteTree_execution_path_writes_match
              root evidence.down actionName pathFields hPathFields
              expression hExpression parameters tree hTree rawExprDecodeFuelBound
              (by omega) environment updates (by omega) hSafe hRun
            match hExpectedPathValues : expectedActionPathValues? actionName with
            | none => throw s!"{actionName} has no finite path-value contract"
            | some pathValues =>
                have hPathValues := expectedActionPathValues_present_of_source_entry
                  actionName pathFields pathValues hPathFields hExpectedPathValues
                let _selectedContractValues :=
                  acceptedLeafAction_finiteTree_execution_selects_contract_path_values
                    root evidence.down actionName pathFields hPathFields pathValues hPathValues
                    expression hExpression parameters tree hTree rawExprDecodeFuelBound
                    (by omega) environment updates (by omega) hSafe hRun
                pure ()
      else throw s!"{actionName} action tree exceeds the accepted path-contract fuel"

def checkEmittedLeafActionExecutions (root : Json)
    (evidence : PLift (LeafAstContractEvidence root)) : Except String Unit := do
  let approveGuard : GuardEnvironment := {
    actorId := 10, requestId := 1, hasRequestRow := true,
    alreadyApproved := false, used := 0, requestDays := 2, total := 4
  }
  checkAcceptedActionPathContract root evidence "approve"
    [commonActionPathWriteFields, commonActionPathWriteFields]
    (by simp [expectedActionPathWriteFields])
    (finiteActionRuntimeFixture approveGuard)
  let next ← runEmittedAction root "approve" (finiteActionRuntimeFixture approveGuard)
  expectRuntimeNat next "used" 2
  expectRuntimeNat next "lastStatus" 200
  expectRuntimeNat next "transactionDepth" 0
  expectRuntimeSetMember next "approved" (.nat 1)
  expectRuntimeSequence next "trace" [.nat 1]
  expectRuntimeSequence next "actorTrace" [.nat 10]
  expectRuntimeSequence next "dayTrace" [.nat 2]
  expectRuntimeSequence next "statusHistory" [.nat 200]
  expectRuntimeSequence next "usedHistory" [.nat 2]
  expectRuntimeSequence next "actorHistory" [.nat 10]
  expectRuntimeSequence next "requestHistory" [.nat 1]
  expectRuntimeSequence next "operationHistory" [.text "approve"]
  expectRuntimeSequence next "operationRequestHistory" [.nat 1]
  expectRuntimeSequence next "operationActorHistory" [.nat 10]
  expectRuntimeSequence next "operationDayHistory" [.nat 2]
  expectRuntimeEffectTrace next ["request_read", "employee_read", "transaction_begin",
    "employee_read", "request_read", "employee_update", "request_update", "audit_insert",
    "transaction_commit"]

  let retryGuard := { approveGuard with alreadyApproved := true, used := 2 }
  checkAcceptedActionPathContract root evidence "retryApprove"
    [commonActionPathWriteFields] (by simp [expectedActionPathWriteFields])
    (finiteActionRuntimeFixture retryGuard)
  let retry ← runEmittedAction root "retryApprove" (finiteActionRuntimeFixture retryGuard)
  expectRuntimeNat retry "used" 2
  expectRuntimeNat retry "lastStatus" 200
  expectRuntimeEffectTrace retry ["request_read", "employee_read", "transaction_begin",
    "employee_read", "request_read", "transaction_commit"]

  let rejectGuard := { approveGuard with used := 3 }
  checkAcceptedActionPathContract root evidence "reject"
    [commonActionPathWriteFields] (by simp [expectedActionPathWriteFields])
    (finiteActionRuntimeFixture rejectGuard)
  let rejected ← runEmittedAction root "reject" (finiteActionRuntimeFixture rejectGuard)
  expectRuntimeNat rejected "used" 3
  expectRuntimeNat rejected "lastStatus" 422
  expectRuntimeEffectTrace rejected ["request_read", "employee_read", "transaction_begin",
    "employee_read", "request_read", "audit_insert", "transaction_commit"]

  let denyGuard := { approveGuard with actorId := 11 }
  checkAcceptedActionPathContract root evidence "denyApproval"
    [commonActionPathWriteFields] (by simp [expectedActionPathWriteFields])
    (finiteActionRuntimeFixture denyGuard)
  let denied ← runEmittedAction root "denyApproval" (finiteActionRuntimeFixture denyGuard)
  expectRuntimeNat denied "used" 0
  expectRuntimeNat denied "lastStatus" 403
  expectRuntimeEffectTrace denied ["request_read", "employee_read"]

  let createGuard := { approveGuard with actorId := 1, hasRequestRow := false }
  checkAcceptedActionPathContract root evidence "createRequest"
    [commonActionPathWriteFields, commonActionPathWriteFields, createFreshPathWriteFields]
    (by simp [expectedActionPathWriteFields])
    (finiteActionRuntimeFixture createGuard "new-key")
  let created ← runEmittedAction root "createRequest"
    (finiteActionRuntimeFixture createGuard "new-key")
  expectRuntimeNat created "lastStatus" 201
  expectRuntimeSetMember created "requestRows" (.nat 1)
  expectRuntimeSequence created "statusHistory" [.nat 201]
  expectRuntimeSequence created "usedHistory" [.nat 0]
  expectRuntimeSequence created "operationHistory" [.text "create_request"]
  expectRuntimeSequence created "operationRequestHistory" [.nat 1]
  expectRuntimeSequence created "operationActorHistory" [.nat 1]
  expectRuntimeSequence created "operationDayHistory" [.nat 2]
  expectRuntimeEffectTrace created ["employee_read", "transaction_begin", "employee_read",
    "request_read", "request_insert", "audit_insert", "transaction_commit"]

  let createReplayGuard := { approveGuard with actorId := 1, hasRequestRow := true }
  let replayEnvironment := runtimeSet (finiteActionRuntimeFixture createReplayGuard "same-key")
    "requestKeyFirst" (.text "same-key")
  let replayed ← runEmittedAction root "createRequest" replayEnvironment
  expectRuntimeNat replayed "lastStatus" 200
  expectRuntimeSetMember replayed "requestRows" (.nat 1)
  expectRuntimeEffectTrace replayed ["employee_read", "transaction_begin", "employee_read",
    "request_read", "transaction_commit"]

  let createRejectGuard := { createGuard with used := 3 }
  checkAcceptedActionPathContract root evidence "rejectCreate"
    [commonActionPathWriteFields] (by simp [expectedActionPathWriteFields])
    (finiteActionRuntimeFixture createRejectGuard "too-many-days")
  let createRejected ← runEmittedAction root "rejectCreate"
    (finiteActionRuntimeFixture createRejectGuard "too-many-days")
  expectRuntimeNat createRejected "lastStatus" 422
  expectRuntimeNat createRejected "used" 3
  expectRuntimeEffectTrace createRejected ["employee_read", "transaction_begin", "employee_read",
    "request_read", "transaction_commit"]

  let seedGuard := { createGuard with requestDays := 2 }
  checkAcceptedActionPathContract root evidence "seedRequest"
    [commonActionPathWriteFields] (by simp [expectedActionPathWriteFields])
    (finiteActionRuntimeFixture seedGuard "fixture")
  let seeded ← runEmittedAction root "seedRequest" (finiteActionRuntimeFixture seedGuard "fixture")
  expectRuntimeNat seeded "lastStatus" 201
  expectRuntimeSetMember seeded "requestRows" (.nat 1)
  expectRuntimeEffectTrace seeded ["employee_read", "transaction_begin", "employee_read",
    "request_read", "request_insert", "audit_insert", "transaction_commit"]

def main (args : List String) : IO Unit := do
  let malformedDeclarations ← IO.ofExcept (Json.parse
    "{\"modules\":[{\"declarations\":[{\"name\":\"probe\",\"kind\":\"def\",\"qualifier\":\"action\",\"expr\":{\"kind\":\"int\",\"value\":0}},{\"name\":\"probe\",\"kind\":\"def\",\"qualifier\":\"action\",\"expr\":{\"kind\":\"int\",\"value\":1}}]}]}")
  if actionRawExpression malformedDeclarations "probe" != none then
    throw <| IO.userError "AST bridge accepted duplicate action declarations"
  let wrongQualifier ← IO.ofExcept (Json.parse
    "{\"modules\":[{\"declarations\":[{\"name\":\"probe\",\"kind\":\"def\",\"qualifier\":\"val\",\"expr\":{\"kind\":\"int\",\"value\":0}}]}]}")
  if actionRawExpression wrongQualifier "probe" != none then
    throw <| IO.userError "AST bridge accepted a non-action declaration as an action"
  let wrongKind ← IO.ofExcept (Json.parse
    "{\"modules\":[{\"declarations\":[{\"name\":\"probe\",\"kind\":\"var\",\"qualifier\":\"action\",\"expr\":{\"kind\":\"int\",\"value\":0}}]}]}")
  if actionRawExpression wrongKind "probe" != none then
    throw <| IO.userError "AST bridge accepted a non-def declaration as an action"
  let path ← match args with
    | ["--input", path] => pure path
    | _ => throw <| IO.userError "usage: quint_ast_bridge_check --input <quint-ast.json>"
  let source ← IO.FS.readFile path
  let ast ← IO.ofExcept (Json.parse source)
  if !initialStateRecognized ast then
    throw <| IO.userError "generated init action differs from the complete Lean initial-state contract"
  if !stepActionsRecognized ast then
    throw <| IO.userError "generated step action differs from the finite transition candidate set"
  if !generatedScenarioRunRecognized ast then
    throw <| IO.userError "generated run declaration is missing, duplicated, or structurally unsupported"
  if !approvalDispatcherRecognized ast then
    throw <| IO.userError "generated extractedApprove AST differs from its Lean contract"
  if !createDispatcherRecognized ast then
    throw <| IO.userError "generated extractedCreateRequest AST differs from its Lean contract"
  if !leafActionExpressionsSupported ast then
    throw <| IO.userError "generated leaf action contains malformed or unsupported Quint AST syntax"
  if !leafActionsRecognized ast then
    throw <| IO.userError "generated leaf action AST differs from its Lean state-transition contracts"
  if !leafActionGuardsRecognized ast then
    throw <| IO.userError "generated leaf action guard sequence differs from its Lean transition contract"
  if !leafActionGuardPathsRecognized ast then
    throw <| IO.userError "generated leaf action guard-to-branch paths differ from their Lean transition contract"
  if !leafBusinessAssignmentsRecognized ast then
    let mismatches := expectedBusinessAssignments.filterMap fun (actionName, expected) => do
      let expression ← actionRawExpression ast actionName
      let actual := projectBusinessAssignments expression
      if actual == expected then none else some s!"{actionName}: actual={reprStr actual}; expected={reprStr expected}"
    throw <| IO.userError s!"generated leaf action has missing, extra, or changed business-state assignments: {String.intercalate "; " mismatches}"
  if !leafHistoryAssignmentsRecognized ast then
    let mismatches := expectedHistoryAssignments.filterMap fun (actionName, expected) => do
      let expression ← actionRawExpression ast actionName
      let actual := projectHistoryAssignments expression
      if actual == expected then none else some s!"{actionName}: actual={reprStr actual}; expected={reprStr expected}"
    throw <| IO.userError s!"generated leaf action has missing, extra, or changed history assignments: {String.intercalate "; " mismatches}"
  if !leafAssignmentsUseOnlyModeledState ast then
    throw <| IO.userError "generated leaf action assigns an unknown state field"
  let evidence ← checkLeafAstContracts ast
  match checkEmittedLeafActionExecutions ast evidence with
  | .ok () => pure ()
  | .error message => throw <| IO.userError s!"parsed leaf action execution mismatch: {message}"
  IO.println "Lean Quint AST contracts passed"
