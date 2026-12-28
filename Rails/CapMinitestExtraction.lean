import Std

namespace CapMinitestExtraction

/-!
W174: formal Minitest extraction model.

This module formalizes:
- setup/teardown instance-variable initialization and cleanup,
- single-inheritance setup chaining via `super`,
- supported Minitest assertion predicates and assert/refute duality,
- strict 1-to-1 binding of extracted assertions to executed trace events,
- fail-closed extraction of dynamic/metaprogrammed assertions.
-/

abbrev IvarStore := String -> Option Int

abbrev IvarOp := Prod String Int

def emptyIvarStore : IvarStore := fun _ => none

def setIvar (env : IvarStore) (key : String) (value : Int) : IvarStore :=
  fun name => if name = key then some value else env name

def clearIvar (env : IvarStore) (key : String) : IvarStore :=
  fun name => if name = key then none else env name

def applySetup (env : IvarStore) : List IvarOp -> IvarStore
  | [] => env
  | (key, value) :: rest => applySetup (setIvar env key value) rest

def applyTeardown (env : IvarStore) : List String -> IvarStore
  | [] => env
  | key :: rest => applyTeardown (clearIvar env key) rest

def keysContains : List String -> String -> Bool
  | [], _ => false
  | key :: rest, name => if name = key then true else keysContains rest name

def setupWrites : List IvarOp -> String -> Bool
  | [], _ => false
  | (key, _) :: rest, name => decide (name = key) || setupWrites rest name

def lastWrite : List IvarOp -> String -> Option Int
  | [], _ => none
  | (key, value) :: rest, name =>
      match lastWrite rest name with
      | some v => some v
      | none => if name = key then some value else none

def testInitialState (base : IvarStore)
    (setupOps : List IvarOp) : IvarStore :=
  applySetup base setupOps

def executeTestWithTeardown (base : IvarStore)
    (setupOps testOps : List IvarOp)
    (teardownKeys : List String) : IvarStore :=
  applyTeardown (applySetup (testInitialState base setupOps) testOps)
    teardownKeys

theorem applySetup_append (base : IvarStore)
    (xs ys : List IvarOp) :
    applySetup base (xs ++ ys) = applySetup (applySetup base xs) ys := by
  induction xs generalizing base with
  | nil => simp [applySetup]
  | cons pair rest ih =>
      cases pair with
      | mk key value =>
          simp [applySetup, ih]

theorem applySetup_congr (base1 base2 : IvarStore)
    (hbase : forall name, base1 name = base2 name)
    (ops : List IvarOp) :
    forall name, applySetup base1 ops name = applySetup base2 ops name := by
  induction ops generalizing base1 base2 with
  | nil => exact hbase
  | cons pair rest ih =>
      cases pair with
      | mk key value =>
          apply ih
          intro name
          simp [setIvar]
          by_cases hkey : name = key
          case pos => simp [hkey]
          case neg => simp [hkey, hbase name]

theorem applyTeardown_lookup (env : IvarStore)
    (keys : List String) (name : String) :
    applyTeardown env keys name =
      if keysContains keys name then none else env name := by
  induction keys generalizing env with
  | nil => simp [applyTeardown, keysContains]
  | cons key rest ih =>
      rw [applyTeardown]
      rw [ih (clearIvar env key)]
      by_cases hkey : name = key
      case pos =>
          simp [keysContains, hkey, clearIvar]
      case neg =>
          simp [keysContains, hkey, clearIvar]

theorem applySetup_lookup (base : IvarStore)
    (ops : List IvarOp) (name : String) :
    applySetup base ops name =
      match lastWrite ops name with
      | some value => some value
      | none => base name := by
  induction ops generalizing base with
  | nil => simp [applySetup, lastWrite]
  | cons pair rest ih =>
      cases pair with
      | mk key value =>
          rw [applySetup]
          rw [ih (setIvar base key value)]
          cases hw : lastWrite rest name with
          | some v =>
              simp [lastWrite, hw]
          | none =>
              simp [lastWrite, hw, setIvar]
              by_cases hkey : name = key
              case pos => simp [hkey]
              case neg => simp [hkey]

theorem lastWrite_none_of_not_writes
    (ops : List IvarOp) (name : String)
    (h : setupWrites ops name = false) :
    lastWrite ops name = none := by
  induction ops with
  | nil => simp [lastWrite]
  | cons pair rest ih =>
      cases pair with
      | mk key value =>
          simp [setupWrites] at h
          have hneq : Not (name = key) := h.1
          have hrest : setupWrites rest name = false := h.2
          rw [lastWrite, ih hrest]
          simp [hneq]

theorem setup_teardown_isolation_sound
    (setupOps testOps : List IvarOp)
    (teardownKeys : List String)
    (hcover : forall name,
      setupWrites (setupOps ++ testOps) name = true ->
      keysContains teardownKeys name = true) :
    (forall name,
      executeTestWithTeardown emptyIvarStore setupOps testOps teardownKeys
        name = none) /\
    (forall name,
      testInitialState
        (executeTestWithTeardown emptyIvarStore setupOps testOps teardownKeys)
        setupOps name =
      testInitialState emptyIvarStore setupOps name) := by
  have hclear : forall name,
      applyTeardown
        (applySetup emptyIvarStore (setupOps ++ testOps))
        teardownKeys name = none := by
    intro name
    rw [applyTeardown_lookup]
    by_cases hmem : keysContains teardownKeys name = true
    case pos =>
        simp [hmem]
    case neg =>
        have hfalse : keysContains teardownKeys name = false := by
          cases hb : keysContains teardownKeys name
          case false => rfl
          case true => exact absurd hb hmem
        have hwrites : setupWrites (setupOps ++ testOps) name = false := by
          cases hw : setupWrites (setupOps ++ testOps) name
          case false => rfl
          case true => exact absurd (hcover name hw) hmem
        have hlast : lastWrite (setupOps ++ testOps) name = none :=
          lastWrite_none_of_not_writes (setupOps ++ testOps) name hwrites
        rw [applySetup_lookup, hlast]
        simp [hfalse, emptyIvarStore]
  have hexec : forall name,
      executeTestWithTeardown emptyIvarStore setupOps testOps teardownKeys
        name = none := by
    intro name
    unfold executeTestWithTeardown testInitialState
    rw [<- applySetup_append]
    exact hclear name
  constructor
  case left => exact hexec
  case right =>
      have hbase : forall name,
          executeTestWithTeardown emptyIvarStore setupOps testOps teardownKeys
            name = emptyIvarStore name := by
        intro name
        exact hexec name
      exact applySetup_congr
        (executeTestWithTeardown emptyIvarStore setupOps testOps teardownKeys)
        emptyIvarStore hbase setupOps

theorem minitest_subclass_inherits_setup
    (base : IvarStore) (parentOps childOps : List IvarOp)
    (keepKey overrideKey : String) (overrideValue : Int)
    (hkeep : setupWrites childOps keepKey = false)
    (hover : lastWrite childOps overrideKey = some overrideValue) :
    let parentEnv := applySetup base parentOps
    let childEnv := applySetup parentEnv childOps
    childEnv keepKey = parentEnv keepKey /\
    childEnv overrideKey = some overrideValue /\
    (forall name,
      applySetup base (parentOps ++ childOps) name = childEnv name) := by
  intro parentEnv childEnv
  have hkeepLast : lastWrite childOps keepKey = none :=
    lastWrite_none_of_not_writes childOps keepKey hkeep
  constructor
  case left =>
      unfold childEnv parentEnv
      rw [applySetup_lookup, applySetup_lookup, hkeepLast]
  case right =>
      constructor
      case left =>
          unfold childEnv
          rw [applySetup_lookup, hover]
      case right =>
          intro name
          rw [applySetup_append]

inductive AssertionKind where
  | assertEqual
  | refuteEqual
  | assertNil
  | refuteNil
  | assertIncludes
  | refuteIncludes
  | assertInDelta
  | assertRaises
  | assertMatch
  deriving DecidableEq, BEq, Repr

inductive Polarity where
  | assert
  | refute
  deriving DecidableEq, BEq, Repr

inductive Predicate where
  | equal (actual expected : Int)
  | isNil (actual : Option Int)
  | includes (haystack : List Int) (needle : Int)
  | inDelta (expected actual delta : Int)
  | raises (thrown : Option String) (expectedClass : String)
  | matchText (text pattern : String)
  deriving DecidableEq, BEq, Repr

inductive ExtractedAssertion where
  | assertEqual (actual expected : Int)
  | refuteEqual (actual expected : Int)
  | assertNil (actual : Option Int)
  | refuteNil (actual : Option Int)
  | assertIncludes (haystack : List Int) (needle : Int)
  | refuteIncludes (haystack : List Int) (needle : Int)
  | assertInDelta (expected actual delta : Int)
  | assertRaises (thrown : Option String) (expectedClass : String)
  | assertMatch (text pattern : String)
  deriving DecidableEq, BEq, Repr

inductive RawAssertion where
  | static (assertion : ExtractedAssertion)
  | dynamicSend (name : String)
  | dynamicDefineMethod (name : String)
  | customMacro (name : String)
  | unknown (name : String)
  deriving DecidableEq, BEq, Repr

abbrev Matcher := String -> String -> Bool

def extractAssertion (assertion : ExtractedAssertion) :
    Prod Polarity Predicate :=
  match assertion with
  | .assertEqual actual expected => (.assert, .equal actual expected)
  | .refuteEqual actual expected => (.refute, .equal actual expected)
  | .assertNil actual => (.assert, .isNil actual)
  | .refuteNil actual => (.refute, .isNil actual)
  | .assertIncludes haystack needle => (.assert, .includes haystack needle)
  | .refuteIncludes haystack needle => (.refute, .includes haystack needle)
  | .assertInDelta expected actual delta =>
      (.assert, .inDelta expected actual delta)
  | .assertRaises thrown expectedClass =>
      (.assert, .raises thrown expectedClass)
  | .assertMatch text pattern => (.assert, .matchText text pattern)

def extractRaw : RawAssertion -> Option (Prod Polarity Predicate)
  | .static assertion => some (extractAssertion assertion)
  | .dynamicSend _ => none
  | .dynamicDefineMethod _ => none
  | .customMacro _ => none
  | .unknown _ => none

def extractRawList : List RawAssertion -> Option (List (Prod Polarity Predicate))
  | [] => some []
  | raw :: rest =>
      match extractRaw raw, extractRawList rest with
      | some head, some tail => some (head :: tail)
      | _, _ => none

def absDiff (a b : Int) : Int :=
  if a <= b then b - a else a - b

def raisesHolds (thrown : Option String) (expectedClass : String) : Bool :=
  match thrown with
  | none => false
  | some cls => cls == expectedClass

def inDeltaHolds (expected actual delta : Int) : Bool :=
  absDiff expected actual <= delta

def includesHolds (haystack : List Int) (needle : Int) : Bool :=
  haystack.contains needle

def matchesHolds (matcher : Matcher) (text pattern : String) : Bool :=
  matcher text pattern

def evalPositive (matcher : Matcher) : Predicate -> Bool
  | .equal actual expected => actual == expected
  | .isNil actual =>
      match actual with
      | none => true
      | some _ => false
  | .includes haystack needle => includesHolds haystack needle
  | .inDelta expected actual delta => inDeltaHolds expected actual delta
  | .raises thrown expectedClass => raisesHolds thrown expectedClass
  | .matchText text pattern => matchesHolds matcher text pattern

def evalRefutePositive (matcher : Matcher) : Predicate -> Bool
  | .equal actual expected => !(actual == expected)
  | .isNil actual =>
      match actual with
      | none => false
      | some _ => true
  | .includes haystack needle => !(includesHolds haystack needle)
  | .inDelta expected actual delta => !(inDeltaHolds expected actual delta)
  | .raises thrown expectedClass => !(raisesHolds thrown expectedClass)
  | .matchText text pattern => !(matchesHolds matcher text pattern)

def evalAssert (matcher : Matcher) (polarity : Polarity)
    (predicate : Predicate) : Bool :=
  match polarity with
  | .assert => evalPositive matcher predicate
  | .refute => evalRefutePositive matcher predicate

theorem assert_refute_duality_sound
    (matcher : Matcher) (predicate : Predicate) :
    evalAssert matcher .refute predicate =
      !(evalAssert matcher .assert predicate) := by
  cases predicate with
  | equal actual expected =>
      simp [evalAssert, evalPositive, evalRefutePositive]
  | isNil actual =>
      cases actual with
      | none => simp [evalAssert, evalPositive, evalRefutePositive]
      | some value => simp [evalAssert, evalPositive, evalRefutePositive]
  | includes haystack needle =>
      simp [evalAssert, evalPositive, evalRefutePositive, includesHolds]
  | inDelta expected actual delta =>
      simp [evalAssert, evalPositive, evalRefutePositive, inDeltaHolds]
  | raises thrown expectedClass =>
      simp [evalAssert, evalPositive, evalRefutePositive, raisesHolds]
  | matchText text pattern =>
      simp [evalAssert, evalPositive, evalRefutePositive, matchesHolds]

theorem assert_raises_in_delta_includes_sound
    (matcher : Matcher) (thrown : Option String) (expectedClass : String)
    (expected actual delta : Int) (haystack : List Int) (needle : Int) :
    extractAssertion (.assertRaises thrown expectedClass) =
      (.assert, .raises thrown expectedClass) /\
    extractRaw (.static (.assertRaises thrown expectedClass)) =
      some (.assert, .raises thrown expectedClass) /\
    evalAssert matcher .assert (.raises thrown expectedClass) =
      raisesHolds thrown expectedClass /\
    extractAssertion (.assertInDelta expected actual delta) =
      (.assert, .inDelta expected actual delta) /\
    evalAssert matcher .assert (.inDelta expected actual delta) =
      inDeltaHolds expected actual delta /\
    extractAssertion (.assertIncludes haystack needle) =
      (.assert, .includes haystack needle) /\
    evalAssert matcher .assert (.includes haystack needle) =
      includesHolds haystack needle := by
  simp [extractAssertion, extractRaw, evalAssert, evalPositive,
    raisesHolds, inDeltaHolds, includesHolds]

theorem extractRawList_none_append
    (pre : List RawAssertion) (raw : RawAssertion)
    (post : List RawAssertion) (h : extractRaw raw = none) :
    extractRawList (pre ++ raw :: post) = none := by
  induction pre with
  | nil => simp [extractRawList, h]
  | cons head rest ih =>
      simp [extractRawList]
      cases hhead : extractRaw head with
      | none => simp
      | some value => simp [ih]

theorem dynamic_minitest_assertion_fails_closed
    (sendName defineName macroName : String) :
    extractRaw (.dynamicSend sendName) = none /\
    extractRaw (.dynamicDefineMethod defineName) = none /\
    extractRaw (.customMacro macroName) = none /\
    (forall pre post : List RawAssertion,
      extractRawList (pre ++ .dynamicSend sendName :: post) = none /\
      extractRawList (pre ++ .dynamicDefineMethod defineName :: post) = none /\
      extractRawList (pre ++ .customMacro macroName :: post) = none) := by
  exact And.intro (by simp [extractRaw])
    (And.intro (by simp [extractRaw])
      (And.intro (by simp [extractRaw])
        (by
          intro pre post
          exact And.intro
            (extractRawList_none_append pre (.dynamicSend sendName) post
              (by simp [extractRaw]))
            (And.intro
              (extractRawList_none_append pre
                (.dynamicDefineMethod defineName) post (by simp [extractRaw]))
              (extractRawList_none_append pre (.customMacro macroName) post
                (by simp [extractRaw]))))))

structure ExtractedSpec where
  id : Nat
  className : String
  testName : String
  kind : AssertionKind
  line : Nat
  deriving DecidableEq, BEq, Repr

structure TraceEvent where
  id : Nat
  className : String
  testName : String
  kind : AssertionKind
  passed : Bool
  deriving DecidableEq, BEq, Repr

structure TraceBinding where
  specId : Nat
  eventId : Nat
  className : String
  testName : String
  kind : AssertionKind
  deriving DecidableEq, BEq, Repr

def specMatchesEvent (spec : ExtractedSpec) (event : TraceEvent) : Bool :=
  spec.className == event.className &&
  spec.testName == event.testName &&
  spec.kind == event.kind

def strictBind : List ExtractedSpec -> List TraceEvent ->
    Option (List TraceBinding)
  | [], [] => some []
  | spec :: specs, event :: events =>
      if specMatchesEvent spec event then
        match strictBind specs events with
        | none => none
        | some bindings =>
            some ({ specId := spec.id, eventId := event.id,
                    className := spec.className, testName := spec.testName,
                    kind := spec.kind } :: bindings)
      else
        none
  | _, _ => none

def nodupNat : List Nat -> Bool
  | [] => true
  | x :: xs => (!(xs.contains x)) && nodupNat xs

theorem minitest_trace_1to1_rebind_sound
    (specs : List ExtractedSpec) (events : List TraceEvent)
    (bindings : List TraceBinding)
    (hSpecIds : nodupNat (List.map ExtractedSpec.id specs) = true)
    (hEventIds : nodupNat (List.map TraceEvent.id events) = true)
    (hBind : strictBind specs events = some bindings) :
    bindings.length = specs.length /\
    bindings.length = events.length /\
    List.map TraceBinding.specId bindings = List.map ExtractedSpec.id specs /\
    List.map TraceBinding.eventId bindings = List.map TraceEvent.id events /\
    nodupNat (List.map TraceBinding.specId bindings) = true /\
    nodupNat (List.map TraceBinding.eventId bindings) = true := by
  induction specs generalizing events bindings with
  | nil =>
      cases events with
      | nil =>
          simp [strictBind] at hBind
          subst bindings
          simp [nodupNat]
      | cons event restEvents =>
          simp [strictBind] at hBind
  | cons spec rest ih =>
      cases events with
      | nil => simp [strictBind] at hBind
      | cons event restEvents =>
          by_cases hmatch : specMatchesEvent spec event = true
          case pos =>
              simp [strictBind, hmatch] at hBind
              cases hrec : strictBind rest restEvents with
              | none => simp [hrec] at hBind
              | some tailBindings =>
                  simp [hrec] at hBind
                  subst bindings
                  have hSpecRest :
                      nodupNat (List.map ExtractedSpec.id rest) = true := by
                    simp [nodupNat] at hSpecIds
                    exact hSpecIds.2
                  have hEventRest :
                      nodupNat (List.map TraceEvent.id restEvents) = true := by
                    simp [nodupNat] at hEventIds
                    exact hEventIds.2
                  have htail := ih restEvents tailBindings hSpecRest hEventRest hrec
                  constructor
                  case left => simp [htail.1]
                  case right =>
                      constructor
                      case left => simp [htail.2.1]
                      case right =>
                          constructor
                          case left => simp [htail.2.2.1]
                          case right =>
                              constructor
                              case left => simp [htail.2.2.2.1]
                              case right =>
                                  constructor
                                  case left =>
                                      simpa [htail.2.2.1] using hSpecIds
                                  case right =>
                                      simpa [htail.2.2.2.1] using hEventIds
          case neg =>
              simp [strictBind, hmatch] at hBind

end CapMinitestExtraction
