import Std

/-!
W173: Capability 2 - scoped RSpec expectation extraction.

This module formalizes a closed subset of the RSpec DSL:
- nested describe/context scopes with let bindings and overrides,
- subject bindings,
- it examples and expect(actual).to / expect(actual).not_to,
- eq, beBetween, includeElem, raiseErr, changeBy, and compound and/or matchers,
- fail-closed extraction for dynamic constructs and unsupported matchers,
- a strict one-to-one AST expectation to runtime trace binder.

All syntax and proofs in this file are pure ASCII.
-/

namespace CapRspecExtraction

inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | listInt (xs : List Int)
  | raised (name : String)
  | nil
  deriving Repr, BEq, DecidableEq

inductive Polarity where
  | to
  | notTo
  deriving Repr, BEq, DecidableEq

inductive GroupKind where
  | describe
  | context
  deriving Repr, BEq, DecidableEq

inductive DynamicConstruct where
  | sendCall
  | evalCall
  | monkeypatch
  | sharedExamples
  | dynamicSubject
  | customMatcher
  deriving Repr, BEq, DecidableEq

inductive Expr where
  | lit (v : Value)
  | var (name : String)
  | subjectRef
  deriving Repr, BEq, DecidableEq

inductive Matcher where
  | eq (expected : Value)
  | beBetween (lo hi : Int) (inclusive : Bool)
  | includeElem (elem : Int)
  | raiseErr (errName : String)
  | changeBy (delta : Int)
  | and (left right : Matcher)
  | or (left right : Matcher)
  | unsupported (name : String)
  deriving Repr, BEq, DecidableEq

structure ScopeEnv where
  lets : List (Prod String Value)
  subject : Option Value
  deriving Repr, BEq, DecidableEq

def emptyEnv : ScopeEnv :=
  { lets := [], subject := none }

def lookupBinding (name : String) : List (Prod String Value) -> Option Value
  | [] => none
  | (k, v) :: rest => if k = name then some v else lookupBinding name rest

def bindLet (env : ScopeEnv) (name : String) (value : Value) : ScopeEnv :=
  { env with lets := (name, value) :: env.lets }

def bindSubject (env : ScopeEnv) (value : Value) : ScopeEnv :=
  { env with subject := some value }

def evalExpr (env : ScopeEnv) : Expr -> Option Value
  | .lit v => some v
  | .var name => lookupBinding name env.lets
  | .subjectRef => env.subject

def matcherHolds : Matcher -> Value -> Bool
  | .eq expected, actual => actual == expected
  | .beBetween lo hi inclusive, actual =>
      match actual with
      | .int n =>
          if inclusive then
            decide (lo <= n /\ n <= hi)
          else
            decide (lo < n /\ n < hi)
      | _ => false
  | .includeElem elem, actual =>
      match actual with
      | .listInt xs => xs.contains elem
      | _ => false
  | .raiseErr name, actual =>
      match actual with
      | .raised observed => name = "" || name = observed
      | _ => false
  | .changeBy delta, actual =>
      match actual with
      | .int observed => observed = delta
      | _ => false
  | .and left right, actual =>
      matcherHolds left actual && matcherHolds right actual
  | .or left right, actual =>
      matcherHolds left actual || matcherHolds right actual
  | .unsupported _, _ => false

def applyPolarity : Polarity -> Bool -> Bool
  | .to, b => b
  | .notTo, b => !b

def rspecEval (actual : Value) (polarity : Polarity) (matcher : Matcher) : Bool :=
  applyPolarity polarity (matcherHolds matcher actual)

def Supported : Matcher -> Prop
  | .unsupported _ => False
  | .and left right => Supported left /\ Supported right
  | .or left right => Supported left /\ Supported right
  | _ => True

def extractMatcher : Matcher -> Option Matcher
  | .and left right =>
      match extractMatcher left, extractMatcher right with
      | some left', some right' => some (.and left' right')
      | _, _ => none
  | .or left right =>
      match extractMatcher left, extractMatcher right with
      | some left', some right' => some (.or left' right')
      | _, _ => none
  | .unsupported _ => none
  | m => some m

theorem extractMatcher_of_supported (m : Matcher) (h : Supported m) :
    extractMatcher m = some m := by
  induction m with
  | eq v => rfl
  | beBetween lo hi inclusive => rfl
  | includeElem elem => rfl
  | raiseErr name => rfl
  | changeBy delta => rfl
  | unsupported name => cases h
  | and left right ihLeft ihRight =>
      have hLeft : Supported left := h.1
      have hRight : Supported right := h.2
      simp [extractMatcher, ihLeft hLeft, ihRight hRight]
  | or left right ihLeft ihRight =>
      have hLeft : Supported left := h.1
      have hRight : Supported right := h.2
      simp [extractMatcher, ihLeft hLeft, ihRight hRight]

inductive SpecNode where
  | group (kind : GroupKind) (name : String) (children : List SpecNode)
  | letDecl (name : String) (value : Value)
  | subjectDecl (value : Value)
  | itExample (name : String) (actual : Expr) (polarity : Polarity) (matcher : Matcher)
  | dynamic (construct : DynamicConstruct)
  deriving Repr

def applyDecls (env : ScopeEnv) : List SpecNode -> ScopeEnv
  | [] => env
  | .letDecl name value :: rest => applyDecls (bindLet env name value) rest
  | .subjectDecl value :: rest => applyDecls (bindSubject env value) rest
  | _ :: rest => applyDecls env rest

structure RawSpec where
  scope : List String
  exampleName : String
  actual : Value
  polarity : Polarity
  matcher : Matcher
  deriving Repr, BEq, DecidableEq

structure ExtractedSpec where
  id : Nat
  scope : List String
  exampleName : String
  actual : Value
  polarity : Polarity
  matcher : Matcher
  deriving Repr, BEq, DecidableEq

def rawVerdict (r : RawSpec) : Bool :=
  rspecEval r.actual r.polarity r.matcher

def specVerdict (s : ExtractedSpec) : Bool :=
  rspecEval s.actual s.polarity s.matcher

def extractExample (env : ScopeEnv) (scope : List String) (name : String)
    (expr : Expr) (polarity : Polarity) (matcher : Matcher) : Option (List RawSpec) :=
  match extractMatcher matcher with
  | none => none
  | some matcher' =>
      match evalExpr env expr with
      | none => none
      | some actual =>
          some [{ scope := scope, exampleName := name, actual := actual,
                  polarity := polarity, matcher := matcher' }]

mutual
def extractNodes (env : ScopeEnv) (scope : List String) :
    List SpecNode -> Option (List RawSpec)
  | [] => some []
  | node :: rest =>
      match extractNode env scope node with
      | none => none
      | some head =>
          match extractNodes env scope rest with
          | none => none
          | some tail => some (head ++ tail)

def extractNode (env : ScopeEnv) (scope : List String) :
    SpecNode -> Option (List RawSpec)
  | .group _ name children =>
      let env' := applyDecls env children
      extractNodes env' (scope ++ [name]) children
  | .letDecl _ _ => some []
  | .subjectDecl _ => some []
  | .itExample name expr polarity matcher =>
      extractExample env scope name expr polarity matcher
  | .dynamic _ => none
end

def numberSpecs : Nat -> List RawSpec -> List ExtractedSpec
  | _, [] => []
  | i, r :: rest =>
      { id := i, scope := r.scope, exampleName := r.exampleName, actual := r.actual,
        polarity := r.polarity, matcher := r.matcher } :: numberSpecs (i + 1) rest

structure SpecProgram where
  root : List SpecNode
  monkeypatch : Bool
  openWorld : Bool
  deriving Repr

def extractSpecsFrom (env : ScopeEnv) (prog : SpecProgram) :
    Option (List ExtractedSpec) :=
  if prog.monkeypatch || prog.openWorld then
    none
  else
    match extractNodes env [] prog.root with
    | none => none
    | some raws => some (numberSpecs 0 raws)

def extractSpecs (prog : SpecProgram) : Option (List ExtractedSpec) :=
  extractSpecsFrom emptyEnv prog

structure TraceEvent where
  id : Nat
  specId : Nat
  verdict : Bool
  deriving Repr, BEq, DecidableEq

structure Claim where
  specId : Nat
  traceId : Nat
  deriving Repr, BEq, DecidableEq

def ClaimsUnique : List Claim -> Prop
  | [] => True
  | current :: rest =>
      (forall x : Claim, List.Mem x rest ->
        Not (x.specId = current.specId) /\ Not (x.traceId = current.traceId)) /\
      ClaimsUnique rest

def bindTracesFrom (start : Nat) :
    List ExtractedSpec -> List TraceEvent -> Option (List Claim)
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | s :: ss, t :: ts =>
      if s.id = start /\ t.id = start /\ t.specId = start /\
          t.specId = s.id /\ t.id = s.id /\ specVerdict s = t.verdict then
        match bindTracesFrom (start + 1) ss ts with
        | some rest => some ({ specId := s.id, traceId := t.id } :: rest)
        | none => none
      else none

def bindTraces (specs : List ExtractedSpec) (traces : List TraceEvent) :
    Option (List Claim) :=
  bindTracesFrom 0 specs traces

theorem bindTracesFrom_sound (start : Nat) (specs : List ExtractedSpec)
    (traces : List TraceEvent) (claims : List Claim)
    (h : bindTracesFrom start specs traces = some claims) :
    claims.length = specs.length /\
    claims.length = traces.length /\
    ClaimsUnique claims /\
    (forall s : ExtractedSpec, List.Mem s specs ->
      Exists (fun t : TraceEvent => List.Mem t traces /\
        Exists (fun c : Claim => List.Mem c claims /\
          c.specId = s.id /\ c.traceId = t.id /\
          s.id = t.specId /\ t.id = s.id /\ specVerdict s = t.verdict))) /\
    (forall t : TraceEvent, List.Mem t traces ->
      Exists (fun s : ExtractedSpec => List.Mem s specs /\
        Exists (fun c : Claim => List.Mem c claims /\
          c.specId = s.id /\ c.traceId = t.id /\
          s.id = t.specId /\ t.id = s.id /\ specVerdict s = t.verdict))) /\
    (forall c : Claim, List.Mem c claims ->
      start <= c.specId /\ start <= c.traceId) := by
  induction specs generalizing start traces claims with
  | nil =>
      cases traces with
      | nil =>
          simp only [bindTracesFrom] at h
          cases h
          exact And.intro rfl (And.intro rfl (And.intro trivial (And.intro (by intro sx hsx; cases hsx) (And.intro (by intro tx htx; cases htx) (by intro cx hcx; cases hcx)))))
      | cons t ts =>
          simp only [bindTracesFrom] at h
          cases h
  | cons s ss ih =>
      cases traces with
      | nil =>
          simp only [bindTracesFrom] at h
          cases h
      | cons t ts =>
          by_cases hcond : (s.id = start /\ t.id = start /\
              t.specId = start /\ t.specId = s.id /\
              t.id = s.id /\ specVerdict s = t.verdict)
          case pos =>
            simp only [bindTracesFrom, ite_eq_left hcond] at h
            cases hrec : bindTracesFrom (start + 1) ss ts with
            | none =>
                rw [hrec] at h
                cases h
            | some rest =>
                rw [hrec] at h
                simp only [Option.some.injEq] at h
                subst claims
                have ihRec := ih (start + 1) ts rest hrec
                have hLen1 := ihRec.1
                have hLen2 := ihRec.2.1
                have hUniqRest := ihRec.2.2.1
                have hSpecRest := ihRec.2.2.2.1
                have hTraceRest := ihRec.2.2.2.2.1
                have hGeRest := ihRec.2.2.2.2.2
                have hs : s.id = start := hcond.1
                have ht : t.id = start := hcond.2.1
                have hsp : t.specId = start := hcond.2.2.1
                have hvs : specVerdict s = t.verdict := hcond.2.2.2.2.2
                have hHeadProps :
                    ({ specId := s.id, traceId := t.id } : Claim).specId = s.id /\
                    ({ specId := s.id, traceId := t.id } : Claim).traceId = t.id /\
                    s.id = t.specId /\ t.id = s.id /\
                    specVerdict s = t.verdict := by
                  apply And.intro
                  case left => rfl
                  case right =>
                    apply And.intro
                    case left => rfl
                    case right =>
                      apply And.intro
                      case left => exact hs.trans hsp.symm
                      case right =>
                        apply And.intro
                        case left => exact ht.trans hs.symm
                        case right => exact hvs
                apply And.intro
                case left =>
                  simp [hLen1]
                case right =>
                  apply And.intro
                  case left =>
                    simp [hLen2]
                  case right =>
                    apply And.intro
                    case left =>
                      apply And.intro
                      case left =>
                        intro x hx
                        have hxge := hGeRest x hx
                        have hxSpec : start + 1 <= x.specId := hxge.1
                        have hxTrace : start + 1 <= x.traceId := hxge.2
                        apply And.intro
                        case left =>
                          intro hEq
                          have h2 : x.specId = s.id := by simpa using hEq
                          have h1 : x.specId = start := h2.trans hs
                          omega
                        case right =>
                          intro hEq
                          have h2 : x.traceId = t.id := by simpa using hEq
                          have h1 : x.traceId = start := h2.trans ht
                          omega
                      case right =>
                        exact hUniqRest
                    case right =>
                      apply And.intro
                      case left =>
                        intro sx hx
                        cases hx with
                        | head =>
                            refine Exists.intro t ?_
                            apply And.intro
                            case left => exact List.Mem.head ts
                            case right =>
                              refine Exists.intro ({ specId := s.id, traceId := t.id } : Claim) ?_
                              apply And.intro
                              case left => exact List.Mem.head rest
                              case right => exact hHeadProps
                        | tail _ htail =>
                            cases hSpecRest sx htail with
                            | intro tx htx =>
                              cases htx with
                              | intro htxMem htxRest =>
                                cases htxRest with
                                | intro cx hcx =>
                                  cases hcx with
                                  | intro hcxMem hcxProps =>
                                    refine Exists.intro tx ?_
                                    apply And.intro
                                    case left => exact List.Mem.tail t htxMem
                                    case right =>
                                      refine Exists.intro cx ?_
                                      apply And.intro
                                      case left =>
                                        exact List.Mem.tail ({ specId := s.id, traceId := t.id } : Claim) hcxMem
                                      case right => exact hcxProps
                      case right =>
                        apply And.intro
                        case left =>
                          intro tx htx
                          cases htx with
                          | head =>
                              refine Exists.intro s ?_
                              apply And.intro
                              case left => exact List.Mem.head ss
                              case right =>
                                refine Exists.intro ({ specId := s.id, traceId := t.id } : Claim) ?_
                                apply And.intro
                                case left => exact List.Mem.head rest
                                case right => exact hHeadProps
                          | tail _ htail =>
                              cases hTraceRest tx htail with
                              | intro sx hsx =>
                                cases hsx with
                                | intro hsxMem hsxRest =>
                                  cases hsxRest with
                                  | intro cx hcx =>
                                    cases hcx with
                                    | intro hcxMem hcxProps =>
                                      refine Exists.intro sx ?_
                                      apply And.intro
                                      case left => exact List.Mem.tail s hsxMem
                                      case right =>
                                        refine Exists.intro cx ?_
                                        apply And.intro
                                        case left =>
                                          exact List.Mem.tail ({ specId := s.id, traceId := t.id } : Claim) hcxMem
                                        case right => exact hcxProps
                        case right =>
                          intro c hc
                          cases hc with
                          | head =>
                              apply And.intro
                              case left =>
                                show start <= s.id
                                omega
                              case right =>
                                show start <= t.id
                                omega
                          | tail _ htail =>
                              have hcge := hGeRest c htail
                              apply And.intro
                              case left => omega
                              case right => omega
          case neg =>
            simp only [bindTracesFrom, ite_eq_right hcond] at h
            cases h

theorem trace_1to1_bijection_unique_claim
    (specs : List ExtractedSpec) (traces : List TraceEvent)
    (claims : List Claim)
    (h : bindTraces specs traces = some claims) :
    claims.length = specs.length /\
    claims.length = traces.length /\
    ClaimsUnique claims /\
    (forall s : ExtractedSpec, List.Mem s specs ->
      Exists (fun t : TraceEvent => List.Mem t traces /\
        Exists (fun c : Claim => List.Mem c claims /\
          c.specId = s.id /\ c.traceId = t.id /\
          s.id = t.specId /\ t.id = s.id /\ specVerdict s = t.verdict))) /\
    (forall t : TraceEvent, List.Mem t traces ->
      Exists (fun s : ExtractedSpec => List.Mem s specs /\
        Exists (fun c : Claim => List.Mem c claims /\
          c.specId = s.id /\ c.traceId = t.id /\
          s.id = t.specId /\ t.id = s.id /\ specVerdict s = t.verdict))) := by
  have hs := bindTracesFrom_sound 0 specs traces claims h
  apply And.intro
  case left => exact hs.1
  case right =>
    apply And.intro
    case left => exact hs.2.1
    case right =>
      apply And.intro
      case left => exact hs.2.2.1
      case right =>
        apply And.intro
        case left => exact hs.2.2.2.1
        case right => exact hs.2.2.2.2.1
theorem scoped_let_override_sound
    (env : ScopeEnv) (name : String) (outer inner : Value) :
    lookupBinding name (bindLet (bindLet env name outer) name inner).lets = some inner /\
    lookupBinding name (bindLet env name outer).lets = some outer /\
    (bindLet (bindLet env name outer) name inner).lets.tail =
      (bindLet env name outer).lets := by
  simp [bindLet, lookupBinding]

theorem rspec_ast_to_spec_preserves_polarity
    (env : ScopeEnv) (name : String) (expr : Expr)
    (polarity : Polarity) (matcher : Matcher) (actual : Value)
    (hEval : evalExpr env expr = some actual)
    (hSupp : Supported matcher) :
    extractSpecsFrom env
      { root := [SpecNode.itExample name expr polarity matcher],
        monkeypatch := false, openWorld := false }
      = some [{ id := 0, scope := [], exampleName := name, actual := actual,
                polarity := polarity, matcher := matcher }] /\
    rspecEval actual .to matcher = matcherHolds matcher actual /\
    rspecEval actual .notTo matcher = !(matcherHolds matcher actual) := by
  have hm : extractMatcher matcher = some matcher :=
    extractMatcher_of_supported matcher hSupp
  simp [extractSpecsFrom, extractNodes, extractNode, extractExample,
    numberSpecs, hm, hEval, rspecEval, applyPolarity]

theorem compound_rspec_expectation_sound
    (actual : Value) (polarity : Polarity)
    (left right : Matcher) (hLeft : Supported left) (hRight : Supported right) :
    matcherHolds (.and left right) actual =
        (matcherHolds left actual && matcherHolds right actual) /\
    matcherHolds (.or left right) actual =
        (matcherHolds left actual || matcherHolds right actual) /\
    rspecEval actual polarity (.and left right) =
        applyPolarity polarity (matcherHolds left actual && matcherHolds right actual) /\
    rspecEval actual polarity (.or left right) =
        applyPolarity polarity (matcherHolds left actual || matcherHolds right actual) /\
    extractMatcher (.and left right) = some (.and left right) /\
    extractMatcher (.or left right) = some (.or left right) := by
  have hl : extractMatcher left = some left := extractMatcher_of_supported left hLeft
  have hr : extractMatcher right = some right := extractMatcher_of_supported right hRight
  simp [matcherHolds, rspecEval, extractMatcher, hl, hr]

theorem dynamic_subject_or_monkeypatch_fails_closed
    (env : ScopeEnv) (scope : List String) (construct : DynamicConstruct)
    (nodes : List SpecNode) :
    extractNode env scope (.dynamic construct) = none /\
    extractSpecsFrom env
      { root := [SpecNode.dynamic construct],
        monkeypatch := false, openWorld := false } = none /\
    extractSpecsFrom env
      { root := nodes, monkeypatch := true, openWorld := false } = none /\
    extractSpecsFrom env
      { root := nodes, monkeypatch := false, openWorld := true } = none /\
    extractSpecsFrom env
      { root := nodes, monkeypatch := true, openWorld := true } = none := by
  simp [extractSpecsFrom, extractNodes, extractNode]

def divergenceOuterEnv : ScopeEnv :=
  bindLet emptyEnv "x" (.int 10)

def divergenceInnerEnv : ScopeEnv :=
  bindLet divergenceOuterEnv "x" (.int 20)

def divergenceProgram : SpecProgram :=
  { root := [
      SpecNode.group .describe "outer" [
        SpecNode.letDecl "x" (.int 10),
        SpecNode.group .context "inner" [
          SpecNode.letDecl "x" (.int 20),
          SpecNode.itExample "uses inner x" (.var "x") .to (.eq (.int 20))
        ]
      ]
    ],
    monkeypatch := false,
    openWorld := false }

def divergenceIgnoredSpec : ExtractedSpec :=
  { id := 0, scope := ["outer", "inner"], exampleName := "uses inner x",
    actual := .int 10, polarity := .to, matcher := .eq (.int 20) }

theorem extraction_divergence_counterexample_witness :
    evalExpr divergenceInnerEnv (.var "x") = some (.int 20) /\
    evalExpr divergenceOuterEnv (.var "x") = some (.int 10) /\
    Not (evalExpr divergenceInnerEnv (.var "x") =
      evalExpr divergenceOuterEnv (.var "x")) /\
    rspecEval (.int 20) .to (.eq (.int 20)) = true /\
    rspecEval (.int 10) .to (.eq (.int 20)) = false /\
    specVerdict divergenceIgnoredSpec = false /\
    extractSpecs divergenceProgram =
      some [{ id := 0, scope := ["outer", "inner"], exampleName := "uses inner x",
              actual := .int 20, polarity := .to, matcher := .eq (.int 20) }] := by
  simp [divergenceProgram, extractSpecs, extractSpecsFrom, extractNodes,
    extractNode, extractExample, extractMatcher, numberSpecs, applyDecls,
    bindLet, lookupBinding, evalExpr, rspecEval, applyPolarity, matcherHolds,
    specVerdict, divergenceIgnoredSpec, divergenceInnerEnv,
    divergenceOuterEnv, emptyEnv]
  decide

end CapRspecExtraction



