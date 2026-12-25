import Rails.ScenarioIR

/-!
Phase 2: Formal semantics of basic RSpec matchers and soundness of their
compilation to Quint run conditions (`∀ t, Supported t → ⟦t⟧_RSpec ↔ ⟦compile t⟧_Quint`).

Formalization boundary:
- Proved in Lean:
  1. Denotational semantics of supported RSpec value expectations (`eq`,
     `be_truthy`, `be_falsey`, `be > / >= / < / <=`, `include`, with `.to` and
     `.not_to`) and block expectations (`change { ... }.from(a).to(b)`,
     `change { ... }.by(d)`, `change { ... }`, `not_to change { ... }`,
     `raise_error`, `not_to raise_error`).
  2. Fail-closed partial compiler `compile : RSpecAssertion → Option QuintRunSpec`
     whose domain is characterized exactly by `Supported`.
  3. Semantic preservation `compile_sound` and multi-step scenario preservation
     `compileScenario_sound`.
  4. Embedding of `Rails.ScenarioIR` `expect(status|used).to eq(n)` assertions.
- Not claimed:
  1. Full CRuby / RSpec runtime equivalence for custom matchers, mocks/spies,
     side effects inside `expect(...)` expressions, or Prism AST extraction.
-/

namespace Rails.RSpecMatcherSemantics

/-- Values observable by RSpec matchers and Quint state predicates. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | list (xs : List Int)
  | nil
  deriving Repr, BEq, DecidableEq

/-- Ruby truthiness: only `false` and `nil` are falsey; all other values are truthy. -/
def Val.isTruthy : Val → Bool
  | .bool false => false
  | .nil => false
  | _ => true

/-- Observable test/model state mapping field names to values. -/
abbrev Env := String → Val

/-- Result of executing an action block: either a post-state or a raised exception class. -/
inductive Outcome (State Err : Type) where
  | ok (after : State)
  | raised (err : Err)
  deriving Repr, BEq, DecidableEq

/-- Exception metadata captured from CRuby. `ancestors` follows Ruby's class
    hierarchy and models the `Class#===` behavior used by `raise_error`. -/
structure ExceptionInfo where
  name : String
  ancestors : List String
  deriving Repr, BEq, DecidableEq

def exceptionMatches (expected : String) (observed : ExceptionInfo) : Prop :=
  observed.name = expected ∨ expected ∈ observed.ancestors

abbrev ActionEval := String → Env → Outcome Env ExceptionInfo

/-- Observable expressions in RSpec `expect(e)` or `change { e }`. -/
inductive ObsExpr where
  | field (name : String)
  | lit (v : Val)
  | listLen (name : String)
  | unsupportedExpr (description : String)
  deriving Repr, BEq, DecidableEq

/-- Integer comparison operators for `be > n`, `be >= n`, `be < n`, `be <= n`. -/
inductive CmpOp where
  | gt
  | ge
  | lt
  | le
  deriving Repr, BEq, DecidableEq

def evalCmpOp : CmpOp → Int → Int → Bool
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

/-- RSpec value matchers (`expect(expr).to <matcher>` / `.not_to <matcher>`). -/
inductive ValueMatcher where
  | eq (expected : Val)
  | beTruthy
  | beFalsey
  | cmp (op : CmpOp) (bound : Int)
  | includeInt (elem : Int)
  | unsupportedValueMatcher (name : String)
  deriving Repr, BEq, DecidableEq

/-- RSpec block matchers (`expect { action }.to <matcher>` / `.not_to <matcher>`). -/
inductive BlockMatcher where
  | changeFromTo (obs : ObsExpr) (beforeVal afterVal : Val)
  | changeBy (obs : ObsExpr) (delta : Int)
  | changeAny (obs : ObsExpr)
  | raiseError (errorClass : Option String)
  | unsupportedBlockMatcher (name : String)
  deriving Repr, BEq, DecidableEq

/-- Single RSpec assertion statement. -/
inductive RSpecAssertion where
  | expectValue (expr : ObsExpr) (positive : Bool) (matcher : ValueMatcher)
  | expectBlock (actionName : String) (positive : Bool) (matcher : BlockMatcher)
  deriving Repr, BEq, DecidableEq

/-- Evaluate a supported observable expression against a state. -/
def evalObs (env : Env) : ObsExpr → Option Val
  | .field name => some (env name)
  | .lit v => some v
  | .listLen name =>
      match env name with
      | .list xs => some (.int xs.length)
      | _ => none
  | .unsupportedExpr _ => none

/-- Denotational semantics of an RSpec value matcher on a concrete value. -/
def evalValueMatcher (actual : Val) : ValueMatcher → Prop
  | .eq expected => actual = expected
  | .beTruthy => actual.isTruthy = true
  | .beFalsey => actual.isTruthy = false
  | .cmp op bound =>
      match actual with
      | .int n => evalCmpOp op n bound = true
      | _ => False
  | .includeInt elem =>
      match actual with
      | .list xs => elem ∈ xs
      | _ => False
  | .unsupportedValueMatcher _ => False

/-- Denotational semantics `⟦t⟧_RSpec` of an RSpec assertion in pre-state `env`
    under action semantics `evalAct`. -/
def evalRSpec (evalAct : ActionEval) (env : Env) : RSpecAssertion → Prop
  | .expectValue expr positive matcher =>
      match evalObs env expr with
      | some v =>
          if positive then evalValueMatcher v matcher else ¬ evalValueMatcher v matcher
      | none => False
  | .expectBlock actionName positive matcher =>
      match matcher with
      | .changeFromTo obs beforeVal afterVal =>
          if positive then
            beforeVal ≠ afterVal ∧ evalObs env obs = some beforeVal ∧
            match evalAct actionName env with
            | .ok afterEnv => evalObs afterEnv obs = some afterVal
            | .raised _ => False
          else
            False
      | .changeBy obs delta =>
          if positive then
            match evalObs env obs, evalAct actionName env with
            | some (.int beforeN), .ok afterEnv =>
                evalObs afterEnv obs = some (.int (beforeN + delta))
            | _, _ => False
          else
            False
      | .changeAny obs =>
          match evalObs env obs, evalAct actionName env with
          | some beforeVal, .ok afterEnv =>
              match evalObs afterEnv obs with
              | some afterVal =>
                  if positive then afterVal ≠ beforeVal else afterVal = beforeVal
              | none => False
          | _, _ => False
      | .raiseError expectedClass =>
          if positive then
            match evalAct actionName env with
            | .raised err =>
                match expectedClass with
                | some cls => exceptionMatches cls err
                | none => True
            | .ok _ => False
          else
            match expectedClass with
            | none =>
                match evalAct actionName env with
                | .ok _ => True
                | .raised _ => False
            | some _ => False
      | .unsupportedBlockMatcher _ => False

-- ---------------------------------------------------------------------------
-- Evaluation phases and observable traces
-- ---------------------------------------------------------------------------

/-- The phase in which an expectation inspects an observable value.  `eq` and
    the other value matchers inspect the post-state; `change` reads the pre-state,
    runs the action in flight, then reads the post-state; `raise_error` inspects
    the in-flight outcome. -/
inductive EvalPhase where
  | preState
  | inFlight
  | postState
  | expectation
  deriving Repr, BEq, DecidableEq

/-- Declared evaluation order of an assertion.  Unsupported matchers declare no
    order and are never compiled. -/
def assertionPhases : RSpecAssertion → List EvalPhase
  | .expectValue _ _ _ => [.postState, .expectation]
  | .expectBlock _ _ (.changeFromTo _ _ _) =>
      [.preState, .inFlight, .postState, .expectation]
  | .expectBlock _ _ (.changeBy _ _) =>
      [.preState, .inFlight, .postState, .expectation]
  | .expectBlock _ _ (.changeAny _) =>
      [.preState, .inFlight, .postState, .expectation]
  | .expectBlock _ _ (.raiseError _) => [.inFlight, .expectation]
  | .expectBlock _ _ (.unsupportedBlockMatcher _) => []

/-- A `change` observation: read the pre-state, run the action once, and record
    the post-state observation only when the action returned normally. -/
structure ChangeTrace (State Err : Type) where
  before : Option Val
  outcome : Outcome State Err
  after : Option Val
  deriving Repr, BEq, DecidableEq

def observeChange (evalAct : ActionEval) (env : Env) (obs : ObsExpr)
    (actionName : String) : ChangeTrace Env ExceptionInfo :=
  let outcome := evalAct actionName env
  { before := evalObs env obs
    outcome := outcome
    after := match outcome with
             | .ok afterEnv => evalObs afterEnv obs
             | .raised _ => none }

/-- `change { obs }.from(a).to(b)` is exactly: pre-state observation `a`, a
    normal action return, and a distinct post-state observation `b`.  The pre-state read is
    ordered before the action and the post-state read after it. -/
theorem evalRSpec_changeFromTo_iff_trace (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) (beforeVal afterVal : Val) :
    evalRSpec evalAct env (.expectBlock actionName true (.changeFromTo obs beforeVal afterVal)) ↔
      ∃ afterEnv,
        beforeVal ≠ afterVal ∧ evalObs env obs = some beforeVal ∧
        evalAct actionName env = .ok afterEnv ∧
        evalObs afterEnv obs = some afterVal := by
  simp only [evalRSpec]
  constructor
  · rintro ⟨hne, hpre, hpost⟩
    cases h : evalAct actionName env with
    | raised _ => simp [h] at hpost
    | ok afterEnv => exact ⟨afterEnv, hne, hpre, rfl, by simpa [h] using hpost⟩
  · rintro ⟨afterEnv, hne, hpre, hAction, hpost⟩
    exact ⟨hne, hpre, by simp [hAction, hpost]⟩

/-- `change { obs }.by(d)` is exactly: an integer pre-state value, a normal
    action return, and a post-state value differing by `d`. -/
theorem evalRSpec_changeBy_iff_trace (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) (delta : Int) :
    evalRSpec evalAct env (.expectBlock actionName true (.changeBy obs delta)) ↔
      ∃ beforeN afterEnv,
        evalObs env obs = some (.int beforeN) ∧
        evalAct actionName env = .ok afterEnv ∧
        evalObs afterEnv obs = some (.int (beforeN + delta)) := by
  simp only [evalRSpec]
  constructor
  · intro h
    cases hpre : evalObs env obs with
    | none => simp [hpre] at h
    | some v =>
        cases v with
        | int beforeN =>
            cases hAction : evalAct actionName env with
            | raised _ => simp [hpre, hAction] at h
            | ok afterEnv =>
                exact ⟨beforeN, afterEnv, rfl, rfl,
                  by simpa [hpre, hAction] using h⟩
        | bool _ | str _ | list _ | nil => simp [hpre] at h
  · rintro ⟨beforeN, afterEnv, hpre, hAction, hpost⟩
    simp [hpre, hAction, hpost]

/-- `change { obs }` (positive) is exactly: a pre-state observation, a normal
    action return, and a different post-state observation. -/
theorem evalRSpec_changeAny_iff_trace (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) :
    evalRSpec evalAct env (.expectBlock actionName true (.changeAny obs)) ↔
      ∃ beforeVal afterEnv afterVal,
        evalObs env obs = some beforeVal ∧
        evalAct actionName env = .ok afterEnv ∧
        evalObs afterEnv obs = some afterVal ∧
        afterVal ≠ beforeVal := by
  simp only [evalRSpec]
  constructor
  · intro h
    cases hpre : evalObs env obs with
    | none => simp [hpre] at h
    | some beforeVal =>
        cases hAction : evalAct actionName env with
        | raised _ => simp [hpre, hAction] at h
        | ok afterEnv =>
            cases hpost : evalObs afterEnv obs with
            | none => simp [hpre, hAction, hpost] at h
            | some afterVal => exact ⟨beforeVal, afterEnv, afterVal, rfl, rfl, hpost,
                by simpa [hpre, hAction, hpost] using h⟩
  · rintro ⟨beforeVal, afterEnv, afterVal, hpre, hAction, hpost, hne⟩
    simp [hpre, hAction, hpost, hne]

/-- `not_to change { obs }` is exactly: a pre-state observation, a normal action
    return, and an equal post-state observation. -/
theorem evalRSpec_not_changeAny_iff_trace (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) :
    evalRSpec evalAct env (.expectBlock actionName false (.changeAny obs)) ↔
      ∃ beforeVal afterEnv afterVal,
        evalObs env obs = some beforeVal ∧
        evalAct actionName env = .ok afterEnv ∧
        evalObs afterEnv obs = some afterVal ∧
        afterVal = beforeVal := by
  simp only [evalRSpec]
  constructor
  · intro h
    cases hpre : evalObs env obs with
    | none => simp [hpre] at h
    | some beforeVal =>
        cases hAction : evalAct actionName env with
        | raised _ => simp [hpre, hAction] at h
        | ok afterEnv =>
            cases hpost : evalObs afterEnv obs with
            | none => simp [hpre, hAction, hpost] at h
            | some afterVal => exact ⟨beforeVal, afterEnv, afterVal, rfl, rfl, hpost,
                by simpa [hpre, hAction, hpost] using h⟩
  · rintro ⟨beforeVal, afterEnv, afterVal, hpre, hAction, hpost, heq⟩
    simp [hpre, hAction, hpost, heq]

/-- An unchanged integer observation satisfies `by(0)` after normal return. -/
theorem changeBy_zero_of_unchanged (evalAct : ActionEval) (env afterEnv : Env)
    (actionName : String) (obs : ObsExpr) (n : Int)
    (hpre : evalObs env obs = some (.int n))
    (hact : evalAct actionName env = .ok afterEnv)
    (hpost : evalObs afterEnv obs = some (.int n)) :
    evalRSpec evalAct env (.expectBlock actionName true (.changeBy obs 0)) := by
  rw [evalRSpec_changeBy_iff_trace]
  exact ⟨n, afterEnv, hpre, hact, by simpa using hpost⟩

theorem changeFromTo_equal_false (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) (v : Val) :
    ¬ evalRSpec evalAct env (.expectBlock actionName true (.changeFromTo obs v v)) := by
  simp [evalRSpec]

/-- An exception prevents the post-state observation. -/
theorem changeFromTo_raises_false (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) (beforeVal afterVal : Val) (err : ExceptionInfo)
    (hRaised : evalAct actionName env = .raised err) :
    ¬ evalRSpec evalAct env
      (.expectBlock actionName true (.changeFromTo obs beforeVal afterVal)) := by
  rw [evalRSpec_changeFromTo_iff_trace]
  rintro ⟨_afterEnv, _hne, _hpre, hAction, _hpost⟩
  rw [hRaised] at hAction
  cases hAction

theorem changeBy_raises_false (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) (delta : Int) (err : ExceptionInfo)
    (hRaised : evalAct actionName env = .raised err) :
    ¬ evalRSpec evalAct env (.expectBlock actionName true (.changeBy obs delta)) := by
  rw [evalRSpec_changeBy_iff_trace]
  rintro ⟨_beforeN, _afterEnv, _hpre, hAction, _hpost⟩
  rw [hRaised] at hAction
  cases hAction

theorem changeAny_raises_false (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) (err : ExceptionInfo)
    (hRaised : evalAct actionName env = .raised err) :
    ¬ evalRSpec evalAct env (.expectBlock actionName true (.changeAny obs)) := by
  rw [evalRSpec_changeAny_iff_trace]
  rintro ⟨_beforeVal, _afterEnv, _afterVal, _hpre, hAction, _hpost, _hne⟩
  rw [hRaised] at hAction
  cases hAction

/-- A positive `raise_error(Some cls)` succeeds exactly when the action raises
    the expected class.  This models exact RSpec class matching; subclass
    matching is outside this formalization and must be rejected/normalized by
    the extractor. -/
theorem raiseError_some_iff_trace (evalAct : ActionEval) (env : Env)
    (actionName : String) (cls : String) (err : ExceptionInfo)
    (hRaised : evalAct actionName env = .raised err) :
    evalRSpec evalAct env (.expectBlock actionName true (.raiseError (some cls))) ↔
      exceptionMatches cls err := by
  simp [evalRSpec, hRaised]

/-- An observed subclass satisfies a parent-class RSpec expectation. -/
theorem raiseError_accepts_parent_class (evalAct : ActionEval) (env : Env)
    (actionName : String) (err : ExceptionInfo)
    (hRaised : evalAct actionName env = .raised err)
    (hParent : "StandardError" ∈ err.ancestors) :
    evalRSpec evalAct env
      (.expectBlock actionName true (.raiseError (some "StandardError"))) := by
  rw [raiseError_some_iff_trace evalAct env actionName "StandardError" err hRaised]
  exact Or.inr hParent

/-- Concrete Ruby hierarchy case: `RuntimeError < StandardError < Exception`. -/
theorem runtimeError_matches_standardError :
    exceptionMatches "StandardError"
      ⟨"RuntimeError", ["StandardError", "Exception"]⟩ := by
  exact Or.inr (by simp)

/-- A sibling exception class does not satisfy a `RuntimeError` expectation. -/
theorem argumentError_does_not_match_runtimeError :
    ¬ exceptionMatches "RuntimeError"
      ⟨"ArgumentError", ["StandardError", "Exception"]⟩ := by
  simp [exceptionMatches]

/-- `raise_error` with no class accepts any raised exception. -/
theorem raiseError_none_iff_trace (evalAct : ActionEval) (env : Env)
    (actionName : String) (err : ExceptionInfo)
    (hRaised : evalAct actionName env = .raised err) :
    evalRSpec evalAct env (.expectBlock actionName true (.raiseError none)) := by
  simp [evalRSpec, hRaised]

/-- `not_to raise_error` succeeds exactly when the action returns normally. -/
theorem not_raiseError_iff_ok (evalAct : ActionEval) (env : Env)
    (actionName : String) :
    evalRSpec evalAct env (.expectBlock actionName false (.raiseError none)) ↔
      ∃ afterEnv, evalAct actionName env = .ok afterEnv := by
  simp only [evalRSpec]
  constructor
  · intro h
    cases hAction : evalAct actionName env with
    | raised _ => simp [hAction] at h
    | ok afterEnv => exact ⟨afterEnv, rfl⟩
  · rintro ⟨afterEnv, hAction⟩
    simp [hAction]

/-- Positive `change` on a non-integer observation cannot satisfy `by`. -/
theorem changeBy_requires_int_prestate (evalAct : ActionEval) (env : Env)
    (actionName : String) (obs : ObsExpr) (delta : Int) (value : Val)
    (hPre : evalObs env obs = some value) (hNotInt : ∀ n, value ≠ .int n) :
    ¬ evalRSpec evalAct env (.expectBlock actionName true (.changeBy obs delta)) := by
  rw [evalRSpec_changeBy_iff_trace]
  rintro ⟨beforeN, _afterEnv, hpre, _hAction, _hpost⟩
  rw [hPre] at hpre
  exact hNotInt beforeN (by simpa using hpre)

-- ---------------------------------------------------------------------------
-- Quint target IR and denotational semantics `⟦q⟧_Quint`
-- ---------------------------------------------------------------------------

/-- Supported Quint state expression. -/
inductive QuintExpr where
  | var (name : String)
  | lit (v : Val)
  | listLen (name : String)
  deriving Repr, BEq, DecidableEq

/-- Quint state predicate used inside `.expect(...)`. -/
inductive QuintPred where
  | eq (e : QuintExpr) (expected : Val)
  | isTruthy (e : QuintExpr)
  | isFalsey (e : QuintExpr)
  | intCmp (op : CmpOp) (e : QuintExpr) (bound : Int)
  | listMem (e : QuintExpr) (elem : Int)
  | not (p : QuintPred)
  deriving Repr, BEq, DecidableEq

/-- Compiled Quint run specification corresponding to an RSpec assertion. -/
inductive QuintRunSpec where
  | checkState (pred : QuintPred)
  | checkPreThenPost (actionName : String) (prePred postPred : QuintPred)
  | checkFromTo (actionName : String) (obs : QuintExpr) (beforeVal afterVal : Val)
  | checkDelta (actionName : String) (obs : QuintExpr) (delta : Int)
  | checkChange (actionName : String) (obs : QuintExpr) (mustChange : Bool)
  | checkRaises (actionName : String) (expectedClass : Option String)
  | checkNoRaise (actionName : String)
  deriving Repr, BEq, DecidableEq

def evalQuintExpr (env : Env) : QuintExpr → Option Val
  | .var name => some (env name)
  | .lit v => some v
  | .listLen name =>
      match env name with
      | .list xs => some (.int xs.length)
      | _ => none

def evalQuintPredAtom (env : Env) : QuintPred → Option Prop
  | .eq e expected => (evalQuintExpr env e).map (fun v => v = expected)
  | .isTruthy e => (evalQuintExpr env e).map (fun v => v.isTruthy = true)
  | .isFalsey e => (evalQuintExpr env e).map (fun v => v.isTruthy = false)
  | .intCmp op e bound =>
      (evalQuintExpr env e).map fun v =>
        match v with
        | .int n => evalCmpOp op n bound = true
        | _ => False
  | .listMem e elem =>
      (evalQuintExpr env e).map fun v =>
        match v with
        | .list xs => elem ∈ xs
        | _ => False
  | .not p => (evalQuintPredAtom env p).map (fun prop => ¬ prop)

def evalQuintPred (env : Env) (p : QuintPred) : Prop :=
  match evalQuintPredAtom env p with
  | some prop => prop
  | none => False

/-- Denotational semantics `⟦q⟧_Quint` of a Quint run specification. -/
def evalQuintRun (evalAct : ActionEval) (env : Env) : QuintRunSpec → Prop
  | .checkState pred => evalQuintPred env pred
  | .checkPreThenPost actionName prePred postPred =>
      evalQuintPred env prePred ∧
      match evalAct actionName env with
      | .ok afterEnv => evalQuintPred afterEnv postPred
      | .raised _ => False
  | .checkFromTo actionName obs beforeVal afterVal =>
      beforeVal ≠ afterVal ∧ evalQuintExpr env obs = some beforeVal ∧
      match evalAct actionName env with
      | .ok afterEnv => evalQuintExpr afterEnv obs = some afterVal
      | .raised _ => False
  | .checkDelta actionName obs delta =>
      match evalQuintExpr env obs, evalAct actionName env with
      | some (.int beforeN), .ok afterEnv =>
          evalQuintExpr afterEnv obs = some (.int (beforeN + delta))
      | _, _ => False
  | .checkChange actionName obs mustChange =>
      match evalQuintExpr env obs, evalAct actionName env with
      | some beforeVal, .ok afterEnv =>
          match evalQuintExpr afterEnv obs with
          | some afterVal =>
              if mustChange then afterVal ≠ beforeVal else afterVal = beforeVal
          | none => False
      | _, _ => False
  | .checkRaises actionName expectedClass =>
      match evalAct actionName env with
      | .raised err =>
          match expectedClass with
          | some cls => exceptionMatches cls err
          | none => True
      | .ok _ => False
  | .checkNoRaise actionName =>
      match evalAct actionName env with
      | .ok _ => True
      | .raised _ => False

-- ---------------------------------------------------------------------------
-- Fail-closed compiler `compile` and `Supported` predicate
-- ---------------------------------------------------------------------------

def compileExpr : ObsExpr → Option QuintExpr
  | .field name => some (.var name)
  | .lit v => some (.lit v)
  | .listLen name => some (.listLen name)
  | .unsupportedExpr _ => none

def compileValueMatcher (e : QuintExpr) : ValueMatcher → Option QuintPred
  | .eq expected => some (.eq e expected)
  | .beTruthy => some (.isTruthy e)
  | .beFalsey => some (.isFalsey e)
  | .cmp op bound => some (.intCmp op e bound)
  | .includeInt elem => some (.listMem e elem)
  | .unsupportedValueMatcher _ => none

/-- Fail-closed compiler from RSpec assertions to Quint run specifications.
    Returns `none` for any unsupported expression, unsupported matcher, or
    invalid negated block matcher (such as `not_to change.from.to` or
    `not_to raise_error(SpecificClass)`). -/
def compile : RSpecAssertion → Option QuintRunSpec
  | .expectValue expr positive matcher => do
      let qe ← compileExpr expr
      let qp ← compileValueMatcher qe matcher
      pure (.checkState (if positive then qp else .not qp))
  | .expectBlock actionName positive matcher =>
      match matcher with
      | .changeFromTo obs beforeVal afterVal =>
          if positive then do
            let qe ← compileExpr obs
            pure (.checkFromTo actionName qe beforeVal afterVal)
          else
            none
      | .changeBy obs delta =>
          if positive then do
            let qe ← compileExpr obs
            pure (.checkDelta actionName qe delta)
          else
            none
      | .changeAny obs => do
          let qe ← compileExpr obs
          pure (.checkChange actionName qe positive)
      | .raiseError expectedClass =>
          if positive then
            some (.checkRaises actionName expectedClass)
          else
            match expectedClass with
            | none => some (.checkNoRaise actionName)
            | some _ => none
      | .unsupportedBlockMatcher _ => none

/-- Syntactic characterization of supported observable expressions. -/
def SupportedExpr : ObsExpr → Prop
  | .unsupportedExpr _ => False
  | _ => True

/-- Syntactic characterization of supported value matchers. -/
def SupportedValueMatcher : ValueMatcher → Prop
  | .unsupportedValueMatcher _ => False
  | _ => True

/-- Exact characterization `Supported(t)` of the RSpec assertions accepted by `compile`. -/
def Supported : RSpecAssertion → Prop
  | .expectValue expr _ matcher => SupportedExpr expr ∧ SupportedValueMatcher matcher
  | .expectBlock _ positive matcher =>
      match matcher with
      | .changeFromTo obs _ _ => positive = true ∧ SupportedExpr obs
      | .changeBy obs _ => positive = true ∧ SupportedExpr obs
      | .changeAny obs => SupportedExpr obs
      | .raiseError expectedClass => positive = true ∨ expectedClass = none
      | .unsupportedBlockMatcher _ => False

-- ---------------------------------------------------------------------------
-- Core soundness and completeness-of-domain theorems
-- ---------------------------------------------------------------------------

theorem compileExpr_isSome_iff (e : ObsExpr) :
    (compileExpr e).isSome ↔ SupportedExpr e := by
  cases e <;> simp [compileExpr, SupportedExpr]

theorem compileExpr_preserves_eval (env : Env) {e : ObsExpr} {qe : QuintExpr}
    (h : compileExpr e = some qe) :
    evalQuintExpr env qe = evalObs env e := by
  cases e <;> simp [compileExpr] at h
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl

theorem compileValueMatcher_isSome_iff (qe : QuintExpr) (m : ValueMatcher) :
    (compileValueMatcher qe m).isSome ↔ SupportedValueMatcher m := by
  cases m <;> simp [compileValueMatcher, SupportedValueMatcher]

theorem compileValueMatcher_preserves_eval (env : Env)
    {e : ObsExpr} {qe : QuintExpr} {m : ValueMatcher} {qp : QuintPred}
    (hExpr : compileExpr e = some qe)
    (hMatcher : compileValueMatcher qe m = some qp) :
    evalQuintPredAtom env qp = (evalObs env e).map (fun v => evalValueMatcher v m) := by
  have hEval := compileExpr_preserves_eval env hExpr
  cases m <;> simp [compileValueMatcher] at hMatcher <;> subst hMatcher <;>
    simp [evalQuintPredAtom, hEval, evalValueMatcher]

/-- Domain completeness: `compile t` succeeds if and only if `Supported t` holds. -/
theorem compile_isSome_iff_supported (t : RSpecAssertion) :
    (compile t).isSome ↔ Supported t := by
  cases t with
  | expectValue expr positive matcher =>
      cases expr <;> cases matcher <;>
        simp [compile, compileExpr, compileValueMatcher, Supported, SupportedExpr,
          SupportedValueMatcher]
  | expectBlock actionName positive matcher =>
      cases matcher with
      | changeFromTo obs beforeVal afterVal =>
          cases positive <;> cases obs <;>
            simp [compile, compileExpr, Supported, SupportedExpr]
      | changeBy obs delta =>
          cases positive <;> cases obs <;>
            simp [compile, compileExpr, Supported, SupportedExpr]
      | changeAny obs =>
          cases obs <;> simp [compile, compileExpr, Supported, SupportedExpr]
      | raiseError expectedClass =>
          cases positive <;> cases expectedClass <;> simp [compile, Supported]
      | unsupportedBlockMatcher name =>
          simp [compile, Supported]

/-- Main semantic preservation theorem: whenever `compile t = some q`, the
    RSpec semantics `⟦t⟧_RSpec` and Quint semantics `⟦q⟧_Quint` are logically
    equivalent for every pre-state `env` and every action semantics `evalAct`. -/
theorem compile_sound (t : RSpecAssertion) (q : QuintRunSpec)
    (hCompile : compile t = some q) (evalAct : ActionEval) (env : Env) :
    evalRSpec evalAct env t ↔ evalQuintRun evalAct env q := by
  cases t with
  | expectValue expr positive matcher =>
      simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hCompile
      rcases hCompile with ⟨qe, hExpr, qp, hMatcher, rfl⟩
      have hAtom := compileValueMatcher_preserves_eval env hExpr hMatcher
      cases positive with
      | true =>
          simp only [evalRSpec, evalQuintRun, evalQuintPred, ite_true, hAtom]
          cases evalObs env expr <;> simp
      | false =>
          simp only [evalRSpec, evalQuintRun, evalQuintPred, evalQuintPredAtom,
            Bool.false_eq_true, ite_false, hAtom]
          cases evalObs env expr <;> simp
  | expectBlock actionName positive matcher =>
      cases matcher with
      | changeFromTo obs beforeVal afterVal =>
          cases positive with
          | false => simp [compile] at hCompile
          | true =>
              simp only [compile, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at hCompile
              rcases hCompile with ⟨qe, hExpr, rfl⟩
              have hPre := compileExpr_preserves_eval env hExpr
              simp only [evalRSpec, evalQuintRun, ite_true, hPre]
              cases hObsPre : evalObs env obs with
              | none => simp
              | some vPre =>
                  cases hAct : evalAct actionName env with
                  | raised _ => simp
                  | ok afterEnv =>
                      have hPost := compileExpr_preserves_eval afterEnv hExpr
                      simp only [hPost]
      | changeBy obs delta =>
          cases positive with
          | false => simp [compile] at hCompile
          | true =>
              simp only [compile, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at hCompile
              rcases hCompile with ⟨qe, hExpr, rfl⟩
              have hPre := compileExpr_preserves_eval env hExpr
              simp only [evalRSpec, evalQuintRun, ite_true, hPre]
              cases evalObs env obs with
              | none => simp
              | some v =>
                  cases v with
                  | int beforeN =>
                      cases evalAct actionName env with
                      | raised _ => simp
                      | ok afterEnv =>
                          have hPost := compileExpr_preserves_eval afterEnv hExpr
                          simp [hPost]
                  | bool _ | str _ | list _ | nil => simp
      | changeAny obs =>
          simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hCompile
          rcases hCompile with ⟨qe, hExpr, rfl⟩
          have hPre := compileExpr_preserves_eval env hExpr
          simp only [evalRSpec, evalQuintRun, hPre]
          cases evalObs env obs with
          | none => simp
          | some _ =>
              cases evalAct actionName env with
              | raised _ => simp
              | ok afterEnv =>
                  have hPost := compileExpr_preserves_eval afterEnv hExpr
                  simp [hPost]
      | raiseError expectedClass =>
          cases positive with
          | true =>
              simp only [compile, ite_true, Option.some.injEq] at hCompile
              subst hCompile
              simp [evalRSpec, evalQuintRun]
          | false =>
              cases expectedClass with
              | some _ => simp [compile] at hCompile
              | none =>
                  simp only [compile, Bool.false_eq_true, ite_false, Option.some.injEq] at hCompile
                  subst hCompile
                  simp [evalRSpec, evalQuintRun]
      | unsupportedBlockMatcher name =>
          simp [compile] at hCompile

/-- Direct formulation of `∀ t, Supported(t) → ∃ q, compile t = some q ∧ ⟦t⟧_RSpec ↔ ⟦q⟧_Quint`. -/
theorem supported_compile_preserves_semantics (t : RSpecAssertion) (hSup : Supported t) :
    ∃ q, compile t = some q ∧
      ∀ evalAct env, evalRSpec evalAct env t ↔ evalQuintRun evalAct env q := by
  have hSome : (compile t).isSome := (compile_isSome_iff_supported t).mpr hSup
  cases h : compile t with
  | none => simp [h] at hSome
  | some q => exact ⟨q, rfl, compile_sound t q h⟩

-- ---------------------------------------------------------------------------
-- Multi-step RSpec scenario compilation (`init.then(...).expect(...)`)
-- ---------------------------------------------------------------------------

/-- A step in a linear RSpec test scenario: either execute a named operation
    or evaluate an RSpec assertion in the current state. -/
inductive RSpecStep where
  | perform (actionName : String)
  | assert (assertion : RSpecAssertion)
  deriving Repr, BEq, DecidableEq

/-- Corresponding step in a Quint `run` script. -/
inductive QuintStep where
  | thenAction (actionName : String)
  | check (spec : QuintRunSpec)
  deriving Repr, BEq, DecidableEq

/-- Execute a multi-step RSpec scenario from `env`. Block assertions check their
    effect against `env` without double-applying the action to subsequent steps,
    while `perform` advances the scenario state (failing if an unhandled error
    is raised). -/
def evalRSpecScenario (evalAct : ActionEval) (env : Env) : List RSpecStep → Prop
  | [] => True
  | .perform actionName :: rest =>
      match evalAct actionName env with
      | .ok nextEnv => evalRSpecScenario evalAct nextEnv rest
      | .raised _ => False
  | .assert assertion :: rest =>
      evalRSpec evalAct env assertion ∧ evalRSpecScenario evalAct env rest

def evalQuintScenario (evalAct : ActionEval) (env : Env) : List QuintStep → Prop
  | [] => True
  | .thenAction actionName :: rest =>
      match evalAct actionName env with
      | .ok nextEnv => evalQuintScenario evalAct nextEnv rest
      | .raised _ => False
  | .check spec :: rest =>
      evalQuintRun evalAct env spec ∧ evalQuintScenario evalAct env rest

def compileStep : RSpecStep → Option QuintStep
  | .perform actionName => some (.thenAction actionName)
  | .assert assertion => (compile assertion).map QuintStep.check

def compileScenario : List RSpecStep → Option (List QuintStep)
  | [] => some []
  | step :: rest => do
      let qStep ← compileStep step
      let qRest ← compileScenario rest
      pure (qStep :: qRest)

/-- Multi-step scenario compilation preserves semantics across arbitrary finite
    sequences of operations and assertions. -/
theorem compileScenario_sound (steps : List RSpecStep) (qSteps : List QuintStep)
    (hCompile : compileScenario steps = some qSteps)
    (evalAct : ActionEval) (env : Env) :
    evalRSpecScenario evalAct env steps ↔ evalQuintScenario evalAct env qSteps := by
  induction steps generalizing qSteps env with
  | nil =>
      simp only [compileScenario, Option.some.injEq] at hCompile
      subst hCompile
      simp [evalRSpecScenario, evalQuintScenario]
  | cons step rest ih =>
      simp only [compileScenario, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hCompile
      rcases hCompile with ⟨qStep, hStep, qRest, hRest, rfl⟩
      cases step with
      | perform actionName =>
          simp only [compileStep, Option.some.injEq] at hStep
          subst hStep
          simp only [evalRSpecScenario, evalQuintScenario]
          cases evalAct actionName env with
          | raised _ => simp
          | ok nextEnv => exact ih qRest hRest nextEnv
      | assert assertion =>
          simp only [compileStep, Option.map_eq_some_iff] at hStep
          rcases hStep with ⟨qSpec, hAssert, rfl⟩
          simp only [evalRSpecScenario, evalQuintScenario]
          exact and_congr (compile_sound assertion qSpec hAssert evalAct env) (ih qRest hRest env)

-- ---------------------------------------------------------------------------
-- Bridge to existing `Rails.ScenarioIR` expectations
-- ---------------------------------------------------------------------------

/-- Embed `Rails.ScenarioIR`'s `expect(status|used).to eq(n)` actions into
    `RSpecAssertion`. -/
def scenarioExpectationToRSpec : Rails.ScenarioIR.Action → Option RSpecAssertion
  | .expectStatus n => some (.expectValue (.field "status") true (.eq (.int n)))
  | .expectUsed n => some (.expectValue (.field "used") true (.eq (.int n)))
  | _ => none

/-- State projection from a `Rails.ScenarioIR.Observation` to `Env`. -/
def observationEnv (obs : Rails.ScenarioIR.Observation) : Env
  | "status" => .int obs.status
  | "used" => .int obs.used
  | _ => .nil

theorem scenarioExpectation_compile_preserves_semantics
    (act : Rails.ScenarioIR.Action) (a : RSpecAssertion)
    (hEmbed : scenarioExpectationToRSpec act = some a)
    (evalAct : ActionEval) (obs : Rails.ScenarioIR.Observation) :
    ∃ q, compile a = some q ∧
      (evalQuintRun evalAct (observationEnv obs) q ↔
        match act with
        | .expectStatus n => obs.status = n
        | .expectUsed n => obs.used = n
        | _ => False) := by
  cases act with
  | createRequest _ _ _ _ => simp [scenarioExpectationToRSpec] at hEmbed
  | approve _ _ => simp [scenarioExpectationToRSpec] at hEmbed
  | expectStatus n =>
      simp only [scenarioExpectationToRSpec, Option.some.injEq] at hEmbed
      subst hEmbed
      refine ⟨.checkState (.eq (.var "status") (.int n)), rfl, ?_⟩
      simp only [evalQuintRun, evalQuintPred, evalQuintPredAtom, evalQuintExpr, observationEnv,
        Option.map_some, Val.int.injEq]
      omega
  | expectUsed n =>
      simp only [scenarioExpectationToRSpec, Option.some.injEq] at hEmbed
      subst hEmbed
      refine ⟨.checkState (.eq (.var "used") (.int n)), rfl, ?_⟩
      simp only [evalQuintRun, evalQuintPred, evalQuintPredAtom, evalQuintExpr, observationEnv,
        Option.map_some, Val.int.injEq]
      omega

-- ---------------------------------------------------------------------------
-- Concrete worked example & negative fail-closed checks
-- ---------------------------------------------------------------------------

/-- Worked example: `expect { account.withdraw(300) }.to change { account.balance }.from(1000).to(700)`. -/
def withdrawChangeAssertion : RSpecAssertion :=
  .expectBlock "withdraw_300" true (.changeFromTo (.field "balance") (.int 1000) (.int 700))

def withdrawActionEval : ActionEval
  | "withdraw_300", env =>
      match env "balance" with
      | .int b =>
          if 300 ≤ b then
            .ok (fun k => if k == "balance" then .int (b - 300) else env k)
          else
            .raised ⟨"InsufficientFunds", ["StandardError", "Exception"]⟩
      | _ => .raised ⟨"TypeError", ["StandardError", "Exception"]⟩
  | _, _ => .raised ⟨"NoMethodError", ["NameError", "StandardError", "Exception"]⟩

def initialAccountEnv (balance : Int) : Env
  | "balance" => .int balance
  | _ => .nil

theorem withdraw_change_example_compiles :
    compile withdrawChangeAssertion =
      some (.checkFromTo "withdraw_300" (.var "balance") (.int 1000) (.int 700)) := rfl

theorem withdraw_change_example_both_hold :
    evalRSpec withdrawActionEval (initialAccountEnv 1000) withdrawChangeAssertion ∧
    evalQuintRun withdrawActionEval (initialAccountEnv 1000)
      (.checkFromTo "withdraw_300" (.var "balance") (.int 1000) (.int 700)) := by
  have hEquiv := compile_sound withdrawChangeAssertion _ withdraw_change_example_compiles
    withdrawActionEval (initialAccountEnv 1000)
  have hQuint :
      evalQuintRun withdrawActionEval (initialAccountEnv 1000)
        (.checkFromTo "withdraw_300" (.var "balance") (.int 1000) (.int 700)) := by
    simp [evalQuintRun, evalQuintExpr,
      withdrawActionEval, initialAccountEnv]
  exact ⟨hEquiv.mpr hQuint, hQuint⟩

theorem withdraw_insufficient_raises_compiles_and_holds :
    let t := RSpecAssertion.expectBlock "withdraw_300" true (.raiseError (some "InsufficientFunds"))
    ∃ q, compile t = some q ∧
      evalRSpec withdrawActionEval (initialAccountEnv 200) t ∧
      evalQuintRun withdrawActionEval (initialAccountEnv 200) q := by
  refine ⟨.checkRaises "withdraw_300" (some "InsufficientFunds"), rfl, ?_, ?_⟩
  · simp [evalRSpec, exceptionMatches, withdrawActionEval, initialAccountEnv]
  · simp [evalQuintRun, exceptionMatches, withdrawActionEval, initialAccountEnv]

/-- Fail-closed negative checks: invalid negated `change.from.to` and unsupported
    matchers are rejected (`none`). -/
theorem not_to_change_from_to_rejected :
    compile (.expectBlock "withdraw_300" false
      (.changeFromTo (.field "balance") (.int 1000) (.int 700))) = none := rfl

theorem not_to_raise_specific_error_rejected :
    compile (.expectBlock "withdraw_300" false
      (.raiseError (some "InsufficientFunds"))) = none := rfl

theorem unsupported_matcher_rejected :
    compile (.expectValue (.field "balance") true
      (.unsupportedValueMatcher "have_received")) = none := rfl

theorem not_to_change_by_rejected :
    compile (.expectBlock "withdraw_300" false
      (.changeBy (.field "balance") 300)) = none := rfl

theorem not_to_change_any_compiles :
    compile (.expectBlock "withdraw_300" false
      (.changeAny (.field "balance"))) =
      some (.checkChange "withdraw_300" (.var "balance") false) := rfl

-- ---------------------------------------------------------------------------
-- Evaluation-order certification
-- ---------------------------------------------------------------------------

/-- `eq` inspects only the post-state, then evaluates the expectation. -/
theorem eq_assertion_phase_order :
    assertionPhases (.expectValue (.field "balance") true (.eq (.int 700))) =
      [.postState, .expectation] := rfl

/-- `change.from.to` and `change.by` read the pre-state, run the action in
    flight, read the post-state, then evaluate the expectation. -/
theorem change_assertion_phase_order :
    assertionPhases withdrawChangeAssertion =
      [.preState, .inFlight, .postState, .expectation] := rfl

/-- `raise_error` inspects the in-flight outcome, then evaluates the expectation. -/
theorem raise_error_assertion_phase_order :
    assertionPhases (.expectBlock "withdraw_300" true
      (.raiseError (some "InsufficientFunds"))) = [.inFlight, .expectation] := rfl

/-- Unsupported block matchers declare no evaluation phase and cannot compile. -/
theorem unsupported_block_matcher_has_no_phase :
    assertionPhases (.expectBlock "withdraw_300" true
      (.unsupportedBlockMatcher "output")) = [] := rfl

/-- A sequential `perform` followed by `assert` evaluates the operation first
    and checks the assertion in the resulting state.  This is the evaluation
    order used by every extracted scenario: expectations never observe a state
    before the preceding operation completed. -/
theorem evalRSpecScenario_perform_then_assert (evalAct : ActionEval) (env : Env)
    (actionName : String) (assertion : RSpecAssertion) :
    evalRSpecScenario evalAct env [.perform actionName, .assert assertion] ↔
      ∃ afterEnv, evalAct actionName env = .ok afterEnv ∧
        evalRSpec evalAct afterEnv assertion := by
  simp only [evalRSpecScenario]
  constructor
  · intro h
    cases hAction : evalAct actionName env with
    | raised _ => simp [hAction] at h
    | ok afterEnv => exact ⟨afterEnv, rfl, by simpa [hAction] using h⟩
  · rintro ⟨afterEnv, hAction, hAssertion⟩
    simp [hAction, hAssertion]

/-- Assertions do not advance the scenario state. -/
theorem assertion_preserves_state (evalAct : ActionEval) (env : Env)
    (assertion : RSpecAssertion) (rest : List RSpecStep) :
    evalRSpecScenario evalAct env (.assert assertion :: rest) ↔
      evalRSpec evalAct env assertion ∧ evalRSpecScenario evalAct env rest :=
  Iff.rfl

/-- Raised operations cannot be followed by an assertion in the same scenario. -/
theorem raised_perform_stops_scenario (evalAct : ActionEval) (env : Env)
    (actionName : String) (rest : List RSpecStep) (err : ExceptionInfo)
    (hRaised : evalAct actionName env = .raised err) :
    ¬ evalRSpecScenario evalAct env (.perform actionName :: rest) := by
  simp [evalRSpecScenario, hRaised]

theorem truthiness_as_equality_iff_boolean (actual : Val) :
    (∀ expected : Bool, actual.isTruthy = expected ↔ evalValueMatcher actual (.eq (.bool expected))) ↔
      ∃ b, actual = .bool b := by
  constructor
  · intro h
    exact ⟨actual.isTruthy, (h actual.isTruthy).mp rfl⟩
  · rintro ⟨b, rfl⟩ expected
    cases b <;> simp [Val.isTruthy, evalValueMatcher]

end Rails.RSpecMatcherSemantics
