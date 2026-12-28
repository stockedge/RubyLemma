import Std

/-!
W232: RSpec Hierarchy (shared_examples / subject / before(:each) / after(:each))
and Rails Request/Controller Spec Extraction.

This module formalizes and proves core semantics for:

* Nested `describe`/`context` trees with `before(:each)` hooks (outer-to-inner),
  `after(:each)` hooks (inner-to-outer, LIFO within a scope matching RSpec 3.13),
  `let` bindings (innermost override wins), and `subject` bindings.
* Static `shared_examples` / `it_behaves_like` registry and deterministic
  expansion with argument substitution preserving exact expectations and
  strict 1-to-1 AST-to-trace bindings.
* Rails request/controller spec execution: HTTP request (method, path, role,
  params) -> controller action -> `(httpStatus, jsonPayload, dbRowCountDelta)`
  checked against `have_http_status`, JSON status payload, and
  `change(Model, :count).by(k)`.
* Concrete counterexamples:
  (a) `before(:each)` hook mutation ordering bug violating expected state;
  (b) missing authorization guard returning HTTP 200 and mutating DB count +1
      instead of returning HTTP 403 with DB count delta 0.
* Fail-closed `unknown` boundaries for dynamic `include_examples(var)`,
  runtime-generated `it` loops, and arbitrary external Rack middleware, with
  `normativeApproved = false` universally.

All syntax and proofs in this file are pure ASCII and use standard Lean 4 core
definitions only.
-/

namespace RspecHierarchyRequestExtract

/-! ## Core verdicts, values, hooks, and scope frames -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

inductive RspecVal where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | nil
  deriving Repr, BEq, DecidableEq

inductive HookOp where
  | set (v : RspecVal)
  | add (delta : Int)
  | mul (factor : Int)
  | noop
  deriving Repr, BEq, DecidableEq

structure HookStep where
  tag : String
  key : String
  op : HookOp
  deriving Repr, BEq, DecidableEq

structure HookState where
  store : List (Prod String RspecVal)
  trace : List String
  deriving Repr, BEq, DecidableEq

def emptyHookState : HookState :=
  { store := [], trace := [] }

def lookupAssoc (name : String) : List (Prod String RspecVal) -> Option RspecVal
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupAssoc name rest

def lookupIntDefault (name : String) (store : List (Prod String RspecVal)) : Int :=
  match lookupAssoc name store with
  | some (RspecVal.int n) => n
  | _ => 0

def applyHookStep (step : HookStep) (st : HookState) : HookState :=
  let nextStore :=
    match step.op with
    | HookOp.set v => (step.key, v) :: st.store
    | HookOp.add d =>
        let cur := lookupIntDefault step.key st.store
        (step.key, RspecVal.int (cur + d)) :: st.store
    | HookOp.mul k =>
        let cur := lookupIntDefault step.key st.store
        (step.key, RspecVal.int (cur * k)) :: st.store
    | HookOp.noop => st.store
  { store := nextStore, trace := st.trace ++ [step.tag] }

def runHookSteps (steps : List HookStep) (st : HookState) : HookState :=
  steps.foldl (fun acc s => applyHookStep s acc) st

structure ScopeFrame where
  label : String
  beforeHooks : List HookStep
  afterHooks : List HookStep
  lets : List (Prod String RspecVal)
  subject : Option RspecVal
  deriving Repr, BEq, DecidableEq

/-- `before(:each)` hooks execute outer-to-inner in declaration order. -/
def collectBeforeHooks (frames : List ScopeFrame) : List HookStep :=
  frames.flatMap (fun f => f.beforeHooks)

/-- `after(:each)` hooks execute inner-to-outer in LIFO declaration order,
matching RSpec 3.13 runtime semantics. -/
def collectAfterHooks (frames : List ScopeFrame) : List HookStep :=
  frames.reverse.flatMap (fun f => f.afterHooks.reverse)

/-- Execute all `before(:each)` hooks, then the example body tag, then all
`after(:each)` hooks. -/
def runExampleWithHooks (frames : List ScopeFrame) (exampleTag : String)
    (init : HookState) : HookState :=
  let afterBefore := runHookSteps (collectBeforeHooks frames) init
  let afterBody : HookState := { afterBefore with trace := afterBefore.trace ++ [exampleTag] }
  runHookSteps (collectAfterHooks frames) afterBody

private theorem runHookSteps_trace (steps : List HookStep) (st : HookState) :
    (runHookSteps steps st).trace = st.trace ++ steps.map HookStep.tag := by
  induction steps generalizing st with
  | nil =>
      simp [runHookSteps]
  | cons s rest ih =>
      simp only [runHookSteps, List.foldl_cons, List.map_cons]
      have hrec := ih (applyHookStep s st)
      simp only [runHookSteps] at hrec
      rw [hrec]
      simp [applyHookStep, List.append_assoc]

private theorem collectAfterHooks_eq_flatMap_reverse (frames : List ScopeFrame) :
    collectAfterHooks frames = (frames.flatMap (fun f => f.afterHooks)).reverse := by
  induction frames with
  | nil =>
      simp [collectAfterHooks]
  | cons f rest ih =>
      simp only [collectAfterHooks] at ih |-
      simp [List.reverse_cons, List.flatMap_append, ih]

/-- Theorem 1: `before(:each)` hooks execute strictly outer-to-inner and
`after(:each)` hooks execute strictly inner-to-outer (LIFO), sandwiching
the example execution in the exact RSpec 3.13 trace order. -/
theorem before_hooks_outer_to_inner_and_after_inner_to_outer
    (frames : List ScopeFrame) (outer inner : ScopeFrame)
    (exampleTag : String) (init : HookState) :
    (runExampleWithHooks frames exampleTag init).trace =
      init.trace ++ (collectBeforeHooks frames).map HookStep.tag ++
      [exampleTag] ++ (collectAfterHooks frames).map HookStep.tag /\
    collectBeforeHooks [outer, inner] = outer.beforeHooks ++ inner.beforeHooks /\
    collectAfterHooks [outer, inner] = inner.afterHooks.reverse ++ outer.afterHooks.reverse /\
    (runExampleWithHooks [outer, inner] exampleTag init).trace =
      init.trace ++
      outer.beforeHooks.map HookStep.tag ++
      inner.beforeHooks.map HookStep.tag ++
      [exampleTag] ++
      inner.afterHooks.reverse.map HookStep.tag ++
      outer.afterHooks.reverse.map HookStep.tag := by
  have h1 :
      (runExampleWithHooks frames exampleTag init).trace =
        init.trace ++ (collectBeforeHooks frames).map HookStep.tag ++
        [exampleTag] ++ (collectAfterHooks frames).map HookStep.tag := by
    unfold runExampleWithHooks
    rw [runHookSteps_trace]
    simp [runHookSteps_trace, List.append_assoc]
  have h2 : collectBeforeHooks [outer, inner] = outer.beforeHooks ++ inner.beforeHooks := by
    simp [collectBeforeHooks]
  have h3 : collectAfterHooks [outer, inner] =
      inner.afterHooks.reverse ++ outer.afterHooks.reverse := by
    simp [collectAfterHooks]
  have h4 :
      (runExampleWithHooks [outer, inner] exampleTag init).trace =
        init.trace ++
        outer.beforeHooks.map HookStep.tag ++
        inner.beforeHooks.map HookStep.tag ++
        [exampleTag] ++
        inner.afterHooks.reverse.map HookStep.tag ++
        outer.afterHooks.reverse.map HookStep.tag := by
    unfold runExampleWithHooks
    rw [runHookSteps_trace]
    simp [runHookSteps_trace, collectBeforeHooks, collectAfterHooks, List.map_append, List.append_assoc]
  exact And.intro h1 (And.intro h2 (And.intro h3 h4))

/-! ## Scoped `let` and `subject` bindings (innermost wins) -/

structure ScopeEnv where
  lets : List (Prod String RspecVal)
  subject : Option RspecVal
  deriving Repr, BEq, DecidableEq

def emptyEnv : ScopeEnv :=
  { lets := [], subject := none }

def bindLet (env : ScopeEnv) (name : String) (v : RspecVal) : ScopeEnv :=
  { env with lets := (name, v) :: env.lets }

def bindSubject (env : ScopeEnv) (v : RspecVal) : ScopeEnv :=
  { env with subject := some v }

def applyFrameEnv (env : ScopeEnv) (frame : ScopeFrame) : ScopeEnv :=
  let lets' := frame.lets.reverse ++ env.lets
  let subject' :=
    match frame.subject with
    | some v => some v
    | none => env.subject
  { lets := lets', subject := subject' }

def resolveEnv (frames : List ScopeFrame) : ScopeEnv :=
  frames.foldl applyFrameEnv emptyEnv

/-- Theorem 3: In nested `describe`/`context` scopes, innermost `let` and
`subject` declarations override outer bindings, while unshadowed outer `let`
and `subject` bindings are inherited intact and outer scopes are unaffected. -/
theorem subject_and_let_override_innermost_wins
    (env : ScopeEnv) (name otherName : String) (hDiff : otherName != name)
    (outerVal innerVal otherVal outerSubj innerSubj : RspecVal) :
    let outerFrame : ScopeFrame := {
      label := "outer"
      beforeHooks := []
      afterHooks := []
      lets := [(name, outerVal), (otherName, otherVal)]
      subject := some outerSubj
    }
    let innerOverride : ScopeFrame := {
      label := "inner_override"
      beforeHooks := []
      afterHooks := []
      lets := [(name, innerVal)]
      subject := some innerSubj
    }
    let innerInherit : ScopeFrame := {
      label := "inner_inherit"
      beforeHooks := []
      afterHooks := []
      lets := []
      subject := none
    }
    lookupAssoc name (bindLet (bindLet env name outerVal) name innerVal).lets = some innerVal /\
    (bindSubject (bindSubject env outerSubj) innerSubj).subject = some innerSubj /\
    lookupAssoc name (resolveEnv [outerFrame, innerOverride]).lets = some innerVal /\
    lookupAssoc otherName (resolveEnv [outerFrame, innerOverride]).lets = some otherVal /\
    (resolveEnv [outerFrame, innerOverride]).subject = some innerSubj /\
    lookupAssoc name (resolveEnv [outerFrame, innerInherit]).lets = some outerVal /\
    (resolveEnv [outerFrame, innerInherit]).subject = some outerSubj /\
    lookupAssoc name (resolveEnv [outerFrame]).lets = some outerVal /\
    (resolveEnv [outerFrame]).subject = some outerSubj := by
  have hNe : (name == otherName) = false := by
    cases h : (name == otherName) with
    | false => rfl
    | true =>
        have hEq : name = otherName := beq_iff_eq.mp h
        subst hEq
        simp at hDiff
  have hNeRev : (otherName == name) = false := by
    cases h : (otherName == name) with
    | false => rfl
    | true =>
        simp [bne, h] at hDiff
  simp [bindLet, bindSubject, resolveEnv, applyFrameEnv, emptyEnv, lookupAssoc, hNe, hNeRev]

/-! ## Static `shared_examples` / `it_behaves_like` registry and expansion -/

inductive ExpectExpr where
  | lit (v : RspecVal)
  | letRef (name : String)
  | subjectRef
  | paramRef (paramName : String)
  | stateKey (key : String)
  deriving Repr, BEq, DecidableEq

inductive ExpectMatcher where
  | eq (expected : ExpectExpr)
  | beGt (threshold : Int)
  deriving Repr, BEq, DecidableEq

structure ExampleTemplate where
  exampleName : String
  actual : ExpectExpr
  matcher : ExpectMatcher
  deriving Repr, BEq, DecidableEq

structure SharedExamplesDef where
  groupName : String
  params : List String
  examples : List ExampleTemplate
  deriving Repr, BEq, DecidableEq

def lookupSharedExamples (reg : List SharedExamplesDef) (name : String) :
    Option SharedExamplesDef :=
  match reg with
  | [] => none
  | d :: rest => if d.groupName == name then some d else lookupSharedExamples rest name

def substExpr (bindings : List (Prod String RspecVal)) : ExpectExpr -> ExpectExpr
  | ExpectExpr.lit v => ExpectExpr.lit v
  | ExpectExpr.letRef n => ExpectExpr.letRef n
  | ExpectExpr.subjectRef => ExpectExpr.subjectRef
  | ExpectExpr.paramRef p =>
      match lookupAssoc p bindings with
      | some v => ExpectExpr.lit v
      | none => ExpectExpr.paramRef p
  | ExpectExpr.stateKey k => ExpectExpr.stateKey k

def substMatcher (bindings : List (Prod String RspecVal)) : ExpectMatcher -> ExpectMatcher
  | ExpectMatcher.eq e => ExpectMatcher.eq (substExpr bindings e)
  | ExpectMatcher.beGt t => ExpectMatcher.beGt t

def substTemplate (bindings : List (Prod String RspecVal))
    (tpl : ExampleTemplate) : ExampleTemplate :=
  {
    exampleName := tpl.exampleName
    actual := substExpr bindings tpl.actual
    matcher := substMatcher bindings tpl.matcher
  }

def evalExpectExpr (env : ScopeEnv) (st : HookState)
    (paramEnv : List (Prod String RspecVal)) : ExpectExpr -> Option RspecVal
  | ExpectExpr.lit v => some v
  | ExpectExpr.letRef n => lookupAssoc n env.lets
  | ExpectExpr.subjectRef => env.subject
  | ExpectExpr.paramRef p => lookupAssoc p paramEnv
  | ExpectExpr.stateKey k => lookupAssoc k st.store

def evalExpectMatcher (env : ScopeEnv) (st : HookState)
    (paramEnv : List (Prod String RspecVal))
    (actual : RspecVal) : ExpectMatcher -> Option Bool
  | ExpectMatcher.eq expExpr =>
      match evalExpectExpr env st paramEnv expExpr with
      | some expVal => some (actual == expVal)
      | none => none
  | ExpectMatcher.beGt threshold =>
      match actual with
      | RspecVal.int n => some (decide (n > threshold))
      | _ => some false

def evalTemplate (env : ScopeEnv) (st : HookState)
    (paramEnv : List (Prod String RspecVal))
    (tpl : ExampleTemplate) : Option Bool :=
  match evalExpectExpr env st paramEnv tpl.actual with
  | none => none
  | some actualVal => evalExpectMatcher env st paramEnv actualVal tpl.matcher

/-- Deterministic static expansion of `it_behaves_like groupName, *args`. -/
def expandSharedExamples (reg : List SharedExamplesDef) (groupName : String)
    (args : List RspecVal) : Option (List ExampleTemplate) :=
  match lookupSharedExamples reg groupName with
  | none => none
  | some def_ =>
      if def_.params.length == args.length then
        let bindings := List.zip def_.params args
        some (def_.examples.map (substTemplate bindings))
      else
        none

private theorem evalExpectExpr_subst (env : ScopeEnv) (st : HookState)
    (bindings : List (Prod String RspecVal)) (e : ExpectExpr) :
    evalExpectExpr env st [] (substExpr bindings e) =
      evalExpectExpr env st bindings e := by
  cases e with
  | lit v => rfl
  | letRef n => rfl
  | subjectRef => rfl
  | stateKey k => rfl
  | paramRef p =>
      simp only [substExpr]
      cases h : lookupAssoc p bindings with
      | none =>
          simp [evalExpectExpr, lookupAssoc, h]
      | some v =>
          simp [evalExpectExpr, h]

private theorem evalExpectMatcher_subst (env : ScopeEnv) (st : HookState)
    (bindings : List (Prod String RspecVal)) (actual : RspecVal) (m : ExpectMatcher) :
    evalExpectMatcher env st [] (actual) (substMatcher bindings m) =
      evalExpectMatcher env st bindings actual m := by
  cases m with
  | eq e =>
      simp [substMatcher, evalExpectMatcher, evalExpectExpr_subst]
  | beGt t =>
      rfl

private theorem evalTemplate_subst (env : ScopeEnv) (st : HookState)
    (bindings : List (Prod String RspecVal)) (tpl : ExampleTemplate) :
    evalTemplate env st [] (substTemplate bindings tpl) =
      evalTemplate env st bindings tpl := by
  unfold evalTemplate substTemplate
  simp only [evalExpectExpr_subst]
  cases evalExpectExpr env st bindings tpl.actual with
  | none => rfl
  | some actualVal =>
      exact evalExpectMatcher_subst env st bindings actualVal tpl.matcher

structure InstantiatedExample where
  id : Nat
  scopePath : List String
  exampleName : String
  passed : Bool
  deriving Repr, BEq, DecidableEq

structure TraceRecord where
  id : Nat
  exampleName : String
  passed : Bool
  deriving Repr, BEq, DecidableEq

structure TraceBinding where
  specId : Nat
  traceId : Nat
  exampleName : String
  passed : Bool
  deriving Repr, BEq, DecidableEq

def bindExampleTracesFrom (start : Nat) :
    List InstantiatedExample -> List TraceRecord -> Option (List TraceBinding)
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | s :: ss, t :: ts =>
      if s.id == start && t.id == start &&
         s.exampleName == t.exampleName && s.passed == t.passed then
        match bindExampleTracesFrom (start + 1) ss ts with
        | some rest =>
            some ({ specId := s.id, traceId := t.id,
                    exampleName := s.exampleName, passed := s.passed } :: rest)
        | none => none
      else
        none

def bindExampleTraces (specs : List InstantiatedExample) (traces : List TraceRecord) :
    Option (List TraceBinding) :=
  bindExampleTracesFrom 0 specs traces

private theorem bindExampleTracesFrom_sound (start : Nat)
    (specs : List InstantiatedExample) (traces : List TraceRecord)
    (bindings : List TraceBinding)
    (h : bindExampleTracesFrom start specs traces = some bindings) :
    bindings.length = specs.length /\
    bindings.length = traces.length /\
    (forall b : TraceBinding, List.Mem b bindings ->
      b.specId = b.traceId /\ start <= b.specId) := by
  induction specs generalizing start traces bindings with
  | nil =>
      cases traces with
      | nil =>
          simp [bindExampleTracesFrom] at h
          cases h
          refine And.intro rfl (And.intro rfl ?_)
          intro b hb
          cases hb
      | cons t ts =>
          simp [bindExampleTracesFrom] at h
  | cons s ss ih =>
      cases traces with
      | nil =>
          simp [bindExampleTracesFrom] at h
      | cons t ts =>
          simp only [bindExampleTracesFrom] at h
          cases hcond : (s.id == start && t.id == start &&
              s.exampleName == t.exampleName && s.passed == t.passed) with
          | false =>
              simp [hcond] at h
          | true =>
              simp [hcond] at h
              cases hrec : bindExampleTracesFrom (start + 1) ss ts with
              | none =>
                  simp [hrec] at h
              | some rest =>
                  simp [hrec] at h
                  subst bindings
                  have hsub := ih (start + 1) ts rest hrec
                  have hsId : s.id = start := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    exact hcond.1.1.1
                  have htId : t.id = start := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    exact hcond.1.1.2
                  refine And.intro (by simp [hsub.1]) (And.intro (by simp [hsub.2.1]) ?_)
                  intro b hb
                  cases hb with
                  | head =>
                      refine And.intro ?_ ?_
                      . exact hsId.trans htId.symm
                      . show start <= s.id
                        omega
                  | tail _ htail =>
                      have hbRest := hsub.2.2 b htail
                      exact And.intro hbRest.1 (by omega)

/-- Theorem 2: Static `shared_examples` / `it_behaves_like` expansion preserves
the exact count and evaluated verdict of every expectation under argument
substitution, and `bindExampleTraces` establishes a strict 1-to-1 bijection
between expanded AST examples and runtime trace records. -/
theorem shared_examples_static_expansion_preserves_expectations
    (reg : List SharedExamplesDef) (def_ : SharedExamplesDef)
    (args : List RspecVal) (env : ScopeEnv) (st : HookState)
    (hLookup : lookupSharedExamples reg def_.groupName = some def_)
    (hArity : def_.params.length = args.length)
    (specs : List InstantiatedExample) (traces : List TraceRecord)
    (bindings : List TraceBinding)
    (hBind : bindExampleTraces specs traces = some bindings) :
    (exists expanded : List ExampleTemplate,
      expandSharedExamples reg def_.groupName args = some expanded /\
      expanded.length = def_.examples.length /\
      expanded.map (evalTemplate env st []) =
        def_.examples.map (evalTemplate env st (List.zip def_.params args))) /\
    bindings.length = specs.length /\
    bindings.length = traces.length /\
    (forall b : TraceBinding, List.Mem b bindings -> b.specId = b.traceId) := by
  have hArityBeq : (def_.params.length == args.length) = true := beq_iff_eq.mpr hArity
  have hexp :
      exists expanded : List ExampleTemplate,
        expandSharedExamples reg def_.groupName args = some expanded /\
        expanded.length = def_.examples.length /\
        expanded.map (evalTemplate env st []) =
          def_.examples.map (evalTemplate env st (List.zip def_.params args)) := by
    refine Exists.intro (def_.examples.map (substTemplate (List.zip def_.params args))) ?_
    refine And.intro ?_ (And.intro ?_ ?_)
    . simp [expandSharedExamples, hLookup, hArityBeq]
    . simp
    . rw [List.map_map]
      apply List.map_congr_left
      intro tpl _
      exact evalTemplate_subst env st (List.zip def_.params args) tpl
  have hbs := bindExampleTracesFrom_sound 0 specs traces bindings hBind
  exact And.intro hexp
    (And.intro hbs.1 (And.intro hbs.2.1 (fun b hb => (hbs.2.2 b hb).1)))

/-! ## Rails Request / Controller Spec Model -/

inductive HttpMethod where
  | get
  | post
  | patch
  | delete
  deriving Repr, BEq, DecidableEq

inductive UserRole where
  | admin
  | member
  | guest
  deriving Repr, BEq, DecidableEq

structure RequestSpecInput where
  method : HttpMethod
  path : String
  role : UserRole
  amountCents : Int
  itemName : String
  deriving Repr, BEq, DecidableEq

structure RequestResponse where
  httpStatus : Nat
  jsonStatus : String
  jsonAmount : Option Int
  dbRowCountDelta : Int
  deriving Repr, BEq, DecidableEq

structure RequestExpectation where
  expectedStatus : Nat
  expectedJsonStatus : String
  expectedDbDelta : Int
  deriving Repr, BEq, DecidableEq

/-- Modeled Rails `OrdersController#create` action.
When `enforceAuth = true`, guest requests fail closed with HTTP 403 and
`dbRowCountDelta = 0`, invalid amounts/items return HTTP 422 with
`dbRowCountDelta = 0`, and valid authorized requests persist 1 row and
return HTTP 201. When `enforceAuth = false`, an authorization-guard bug
allows guest requests to succeed with HTTP 200 and `dbRowCountDelta = 1`. -/
def evalOrdersCreate (enforceAuth : Bool) (req : RequestSpecInput) : RequestResponse :=
  if enforceAuth && req.role == UserRole.guest then
    { httpStatus := 403, jsonStatus := "forbidden", jsonAmount := none, dbRowCountDelta := 0 }
  else if decide (req.amountCents <= 0) || req.itemName == "" then
    { httpStatus := 422, jsonStatus := "unprocessable_entity", jsonAmount := none, dbRowCountDelta := 0 }
  else if !enforceAuth && req.role == UserRole.guest then
    { httpStatus := 200, jsonStatus := "ok", jsonAmount := some req.amountCents, dbRowCountDelta := 1 }
  else
    { httpStatus := 201, jsonStatus := "created", jsonAmount := some req.amountCents, dbRowCountDelta := 1 }

/-- Combined `have_http_status` + JSON payload status + `change(Order, :count).by(k)` check. -/
def verifyRequestSpec (resp : RequestResponse) (exp : RequestExpectation) : Bool :=
  resp.httpStatus == exp.expectedStatus &&
  resp.jsonStatus == exp.expectedJsonStatus &&
  resp.dbRowCountDelta == exp.expectedDbDelta

/-- Theorem 4: Guarded Rails `OrdersController#create` satisfies exact HTTP
status (201/403/422), JSON payload status, and `change(Order, :count).by(k)`
conservation for all request inputs. -/
theorem request_spec_status_and_db_count_change_sound (req : RequestSpecInput) :
    (req.role != UserRole.guest -> req.amountCents > 0 -> req.itemName != "" ->
      let resp := evalOrdersCreate true req
      resp.httpStatus = 201 /\
      resp.dbRowCountDelta = 1 /\
      verifyRequestSpec resp
        { expectedStatus := 201, expectedJsonStatus := "created", expectedDbDelta := 1 } = true) /\
    (req.role = UserRole.guest ->
      let resp := evalOrdersCreate true req
      resp.httpStatus = 403 /\
      resp.dbRowCountDelta = 0 /\
      verifyRequestSpec resp
        { expectedStatus := 403, expectedJsonStatus := "forbidden", expectedDbDelta := 0 } = true) /\
    (req.role != UserRole.guest -> req.amountCents <= 0 ->
      let resp := evalOrdersCreate true req
      resp.httpStatus = 422 /\
      resp.dbRowCountDelta = 0 /\
      verifyRequestSpec resp
        { expectedStatus := 422, expectedJsonStatus := "unprocessable_entity", expectedDbDelta := 0 } = true) /\
    ((evalOrdersCreate true req).dbRowCountDelta = 1 <->
      (evalOrdersCreate true req).httpStatus = 201) /\
    ((evalOrdersCreate true req).httpStatus != 201 ->
      (evalOrdersCreate true req).dbRowCountDelta = 0) := by
  have hAuthOk :
      req.role != UserRole.guest -> req.amountCents > 0 -> req.itemName != "" ->
      let resp := evalOrdersCreate true req
      resp.httpStatus = 201 /\
      resp.dbRowCountDelta = 1 /\
      verifyRequestSpec resp
        { expectedStatus := 201, expectedJsonStatus := "created", expectedDbDelta := 1 } = true := by
    intro hRole hPos hItem
    have hNotGuest : (req.role == UserRole.guest) = false := by
      cases h : (req.role == UserRole.guest) with
      | false => rfl
      | true => simp [bne, h] at hRole
    have hNotLe : decide (req.amountCents <= 0) = false := by
      simp only [decide_eq_false_iff_not]
      omega
    have hNotEmpty : (req.itemName == "") = false := by
      cases h : (req.itemName == "") with
      | false => rfl
      | true => simp [bne, h] at hItem
    simp [evalOrdersCreate, verifyRequestSpec, hNotGuest, hNotLe, hNotEmpty]
  have hGuest :
      req.role = UserRole.guest ->
      let resp := evalOrdersCreate true req
      resp.httpStatus = 403 /\
      resp.dbRowCountDelta = 0 /\
      verifyRequestSpec resp
        { expectedStatus := 403, expectedJsonStatus := "forbidden", expectedDbDelta := 0 } = true := by
    intro hRole
    have hEq : (req.role == UserRole.guest) = true := by
      rw [hRole]
      rfl
    simp [evalOrdersCreate, verifyRequestSpec, hEq]
  have hInvalid :
      req.role != UserRole.guest -> req.amountCents <= 0 ->
      let resp := evalOrdersCreate true req
      resp.httpStatus = 422 /\
      resp.dbRowCountDelta = 0 /\
      verifyRequestSpec resp
        { expectedStatus := 422, expectedJsonStatus := "unprocessable_entity", expectedDbDelta := 0 } = true := by
    intro hRole hLe
    have hNotGuest : (req.role == UserRole.guest) = false := by
      cases h : (req.role == UserRole.guest) with
      | false => rfl
      | true => simp [bne, h] at hRole
    have hLeDec : decide (req.amountCents <= 0) = true := decide_eq_true hLe
    simp [evalOrdersCreate, verifyRequestSpec, hNotGuest, hLeDec]
  have hCons :
      (evalOrdersCreate true req).dbRowCountDelta = 1 <->
        (evalOrdersCreate true req).httpStatus = 201 := by
    unfold evalOrdersCreate
    cases hGuestCase : (req.role == UserRole.guest) with
    | true =>
        simp
    | false =>
        cases hBad : (decide (req.amountCents <= 0) || req.itemName == "") with
        | true => simp
        | false => simp
  have hZero :
      (evalOrdersCreate true req).httpStatus != 201 ->
        (evalOrdersCreate true req).dbRowCountDelta = 0 := by
    unfold evalOrdersCreate
    cases hGuestCase : (req.role == UserRole.guest) with
    | true =>
        simp
    | false =>
        cases hBad : (decide (req.amountCents <= 0) || req.itemName == "") with
        | true => simp
        | false => simp
  exact And.intro hAuthOk (And.intro hGuest (And.intro hInvalid (And.intro hCons hZero)))

/-! ## Concrete Counterexamples: Hook Order Mutation & Auth Bypass -/

def hookSetBase : HookStep :=
  { tag := "set_base_100", key := "amount", op := HookOp.set (RspecVal.int 100) }

def hookAddBonus : HookStep :=
  { tag := "add_bonus_50", key := "amount", op := HookOp.add 50 }

def hookApplyDouble : HookStep :=
  { tag := "apply_double_x2", key := "amount", op := HookOp.mul 2 }

def correctHookFrames : List ScopeFrame := [
  { label := "outer_base", beforeHooks := [hookSetBase, hookAddBonus], afterHooks := [], lets := [], subject := none },
  { label := "inner_double", beforeHooks := [hookApplyDouble], afterHooks := [], lets := [], subject := none }
]

/-- Buggy nesting where `apply_double_x2` runs in the outer `before(:each)`
before `add_bonus_50` runs in the inner `before(:each)`: `(100 * 2) + 50 = 250`
instead of `(100 + 50) * 2 = 300`. -/
def buggyHookFrames : List ScopeFrame := [
  { label := "outer_buggy", beforeHooks := [hookSetBase, hookApplyDouble], afterHooks := [], lets := [], subject := none },
  { label := "inner_bonus", beforeHooks := [hookAddBonus], afterHooks := [], lets := [], subject := none }
]

def hookExpectationStatus (frames : List ScopeFrame) (expectedAmount : Int) : VerifyStatus :=
  let st := runExampleWithHooks frames "expect_amount" emptyHookState
  if lookupAssoc "amount" st.store == some (RspecVal.int expectedAmount) then
    VerifyStatus.checked
  else
    VerifyStatus.refuted

def guestBypassRequest : RequestSpecInput := {
  method := HttpMethod.post
  path := "/orders"
  role := UserRole.guest
  amountCents := 2500
  itemName := "widget"
}

def guestForbiddenExpectation : RequestExpectation := {
  expectedStatus := 403
  expectedJsonStatus := "forbidden"
  expectedDbDelta := 0
}

def authCheckVerdict (enforceAuth : Bool) (req : RequestSpecInput) : VerifyStatus :=
  if verifyRequestSpec (evalOrdersCreate enforceAuth req) guestForbiddenExpectation then
    VerifyStatus.checked
  else
    VerifyStatus.refuted

/-- Theorem 5: Both counterexamples are formally witnessed and refuted:
(a) non-commuting `before(:each)` hook mutation ordering produces 250 != 300
    (`VerifyStatus.refuted` vs `VerifyStatus.checked`);
(b) missing authorization guard lets a guest request return HTTP 200 with
    `dbRowCountDelta = 1` instead of HTTP 403 with `dbRowCountDelta = 0`
    (`VerifyStatus.refuted`). -/
theorem hook_order_mutation_and_auth_bypass_counterexample :
    lookupAssoc "amount" (runExampleWithHooks correctHookFrames "expect_amount" emptyHookState).store =
      some (RspecVal.int 300) /\
    lookupAssoc "amount" (runExampleWithHooks buggyHookFrames "expect_amount" emptyHookState).store =
      some (RspecVal.int 250) /\
    hookExpectationStatus correctHookFrames 300 = VerifyStatus.checked /\
    hookExpectationStatus buggyHookFrames 300 = VerifyStatus.refuted /\
    (evalOrdersCreate true guestBypassRequest).httpStatus = 403 /\
    (evalOrdersCreate true guestBypassRequest).dbRowCountDelta = 0 /\
    (evalOrdersCreate false guestBypassRequest).httpStatus = 200 /\
    (evalOrdersCreate false guestBypassRequest).dbRowCountDelta = 1 /\
    verifyRequestSpec (evalOrdersCreate false guestBypassRequest) guestForbiddenExpectation = false /\
    authCheckVerdict true guestBypassRequest = VerifyStatus.checked /\
    authCheckVerdict false guestBypassRequest = VerifyStatus.refuted := by
  decide

/-! ## Fail-Closed Boundaries: Dynamic `include_examples`, Runtime `it` Loops, External Rack Middleware -/

inductive DynamicSpecSite where
  | dynamicIncludeExamples (exprName : String)
  | runtimeItLoop (iterName : String)
  | externalRackMiddleware (middlewareName : String)
  | staticSupported
  deriving Repr, BEq, DecidableEq

structure BoundaryDecision where
  status : VerifyStatus
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

def classifySpecSite : DynamicSpecSite -> BoundaryDecision
  | DynamicSpecSite.dynamicIncludeExamples _ =>
      { status := VerifyStatus.unknown, normativeApproved := false }
  | DynamicSpecSite.runtimeItLoop _ =>
      { status := VerifyStatus.unknown, normativeApproved := false }
  | DynamicSpecSite.externalRackMiddleware _ =>
      { status := VerifyStatus.unknown, normativeApproved := false }
  | DynamicSpecSite.staticSupported =>
      { status := VerifyStatus.checked, normativeApproved := false }

inductive HierarchyNode where
  | staticGroup (label : String) (examples : List ExampleTemplate)
  | staticSharedCall (groupName : String) (args : List RspecVal)
  | dynamicSite (site : DynamicSpecSite)
  deriving Repr, BEq, DecidableEq

def extractHierarchyNode (reg : List SharedExamplesDef) :
    HierarchyNode -> Option (List ExampleTemplate)
  | HierarchyNode.staticGroup _ examples => some examples
  | HierarchyNode.staticSharedCall groupName args => expandSharedExamples reg groupName args
  | HierarchyNode.dynamicSite DynamicSpecSite.staticSupported => some []
  | HierarchyNode.dynamicSite _ => none

/-- Theorem 6: Dynamic `include_examples(var)`, runtime-generated `it` loops,
and arbitrary external Rack middleware all fail closed to `VerifyStatus.unknown`
and return `none` from extraction, with `normativeApproved = false` for every site. -/
theorem dynamic_shared_examples_or_runtime_loop_fails_closed
    (reg : List SharedExamplesDef) (name : String) (site : DynamicSpecSite) :
    classifySpecSite (DynamicSpecSite.dynamicIncludeExamples name) =
      { status := VerifyStatus.unknown, normativeApproved := false } /\
    classifySpecSite (DynamicSpecSite.runtimeItLoop name) =
      { status := VerifyStatus.unknown, normativeApproved := false } /\
    classifySpecSite (DynamicSpecSite.externalRackMiddleware name) =
      { status := VerifyStatus.unknown, normativeApproved := false } /\
    extractHierarchyNode reg (HierarchyNode.dynamicSite (DynamicSpecSite.dynamicIncludeExamples name)) = none /\
    extractHierarchyNode reg (HierarchyNode.dynamicSite (DynamicSpecSite.runtimeItLoop name)) = none /\
    extractHierarchyNode reg (HierarchyNode.dynamicSite (DynamicSpecSite.externalRackMiddleware name)) = none /\
    (classifySpecSite site).normativeApproved = false := by
  have hNorm : (classifySpecSite site).normativeApproved = false := by
    cases site <;> rfl
  exact And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl hNorm)))))

end RspecHierarchyRequestExtract
