import Std

/-!
W237: FactoryBot / Fixtures / `let!` / Bounded Stub Assumptions Extraction.

This module formalizes and proves core semantics for:

* Factory definitions (`FactoryDef`) with base attributes, named traits
  (`vip`, `suspended`, `high_limit`, and arbitrary traits), and explicit
  call-site attribute overrides with deterministic merge precedence:
  explicit override > trait > base default.
* `let!` eager DB setup declarations persisted into the database prior to
  example body execution (in contrast to lazy `let` declarations).
* Bounded stub assumptions (`StubAssumption`: target collaborator, method,
  argument predicate, return value) represented strictly as explicit formal
  hypotheses (`AssumedContract -> Property`), never silently promoted to
  unconditional proofs.
* Formal proof that a bounded stub assumption does not imply unconditional
  truth across arbitrary real collaborators.
* Concrete and parametric counterexamples where a stubbed collaborator
  diverges from a real collaborator (e.g., stub returns `rate = 10` while
  real service returns `rate = 25`, or FX stub returns `150` while real FX
  returns `160`), causing the spec to pass under the stub yet fail against
  the real collaborator (`VerifyStatus.refuted`).
* Fail-closed `VerifyStatus.unknown` boundaries for `allow_any_instance_of`,
  `receive_message_chain`, and dynamic runtime stubbing, with
  `unconditionalProved = false` and `normativeApproved = false` universally.

All syntax and proofs in this file are pure ASCII and use standard Lean 4 core
definitions only.
-/

namespace RspecFactoryStubAssumptions

/-! ## Core verdicts and attribute values -/

inductive VerifyStatus where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

inductive AttrVal where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | sym (s : String)
  | nil
  deriving Repr, BEq, DecidableEq

private theorem attrVal_beq_self (a : AttrVal) : (a == a) = true := by
  cases a <;> simp [BEq.beq, instBEqAttrVal.beq]

abbrev AttrMap := List (Prod String AttrVal)

def lookupAttr (key : String) : AttrMap -> Option AttrVal
  | [] => none
  | (k, v) :: rest => if k == key then some v else lookupAttr key rest

/-- Overlay `upper` attributes on top of `lower` attributes so `upper` takes
precedence on key collisions while unshadowed keys in `lower` remain visible. -/
def overlayAttrs (lower upper : AttrMap) : AttrMap :=
  upper ++ lower

theorem lookupAttr_append (key : String) (xs ys : AttrMap) :
    lookupAttr key (xs ++ ys) =
      match lookupAttr key xs with
      | some v => some v
      | none => lookupAttr key ys := by
  induction xs with
  | nil =>
      rfl
  | cons kv rest ih =>
      cases kv with
      | mk k v =>
          simp only [List.cons_append, lookupAttr]
          cases hEq : (k == key) with
          | true => rfl
          | false => exact ih

/-! ## Factory definitions, named traits, and call-site override precedence -/

structure TraitDef where
  name : String
  attrs : AttrMap
  deriving Repr, BEq, DecidableEq

structure FactoryDef where
  factoryName : String
  baseAttrs : AttrMap
  traits : List TraitDef
  deriving Repr, BEq, DecidableEq

def lookupTrait (traits : List TraitDef) (name : String) : Option AttrMap :=
  match traits with
  | [] => none
  | t :: rest => if t.name == name then some t.attrs else lookupTrait rest name

def applyTraits (traits : List TraitDef) : List String -> AttrMap -> Option AttrMap
  | [], acc => some acc
  | name :: rest, acc =>
      match lookupTrait traits name with
      | none => none
      | some tAttrs => applyTraits traits rest (overlayAttrs acc tAttrs)

def instantiateFactory (f : FactoryDef) (traitNames : List String)
    (overrides : AttrMap) : Option AttrMap :=
  match applyTraits f.traits traitNames f.baseAttrs with
  | none => none
  | some mergedWithTraits => some (overlayAttrs mergedWithTraits overrides)

/-- Canonical `account` factory with `:vip`, `:suspended`, and `:high_limit` traits. -/
def accountFactory : FactoryDef := {
  factoryName := "account"
  baseAttrs := [
    ("tier", AttrVal.str "standard"),
    ("status", AttrVal.str "active"),
    ("balance", AttrVal.int 100),
    ("credit_limit", AttrVal.int 1000)
  ]
  traits := [
    {
      name := "vip"
      attrs := [
        ("tier", AttrVal.str "vip"),
        ("balance", AttrVal.int 1000),
        ("credit_limit", AttrVal.int 5000)
      ]
    },
    {
      name := "suspended"
      attrs := [
        ("status", AttrVal.str "suspended")
      ]
    },
    {
      name := "high_limit"
      attrs := [
        ("credit_limit", AttrVal.int 20000)
      ]
    }
  ]
}

/-- Theorem 1: Factory instantiation resolves attributes with exact precedence:
explicit call-site override > named trait > factory base default. -/
theorem factory_trait_and_override_precedence_exact
    (f : FactoryDef) (traitName : String) (tAttrs overrides : AttrMap)
    (hTrait : lookupTrait f.traits traitName = some tAttrs) (key : String) :
    Exists (fun merged =>
      instantiateFactory f [traitName] overrides = some merged /\
      lookupAttr key merged =
        (match lookupAttr key overrides with
         | some v => some v
         | none =>
             match lookupAttr key tAttrs with
             | some v => some v
             | none => lookupAttr key f.baseAttrs) /\
      (forall v, lookupAttr key overrides = some v -> lookupAttr key merged = some v) /\
      (forall v, lookupAttr key overrides = none ->
        lookupAttr key tAttrs = some v -> lookupAttr key merged = some v) /\
      (lookupAttr key overrides = none ->
        lookupAttr key tAttrs = none ->
        lookupAttr key merged = lookupAttr key f.baseAttrs)) := by
  refine Exists.intro (overlayAttrs (overlayAttrs f.baseAttrs tAttrs) overrides) ?_
  have hInst : instantiateFactory f [traitName] overrides =
      some (overlayAttrs (overlayAttrs f.baseAttrs tAttrs) overrides) := by
    simp [instantiateFactory, applyTraits, hTrait]
  have hLookup :
      lookupAttr key (overlayAttrs (overlayAttrs f.baseAttrs tAttrs) overrides) =
        match lookupAttr key overrides with
        | some v => some v
        | none =>
            match lookupAttr key tAttrs with
            | some v => some v
            | none => lookupAttr key f.baseAttrs := by
    unfold overlayAttrs
    rw [lookupAttr_append]
    cases lookupAttr key overrides with
    | some v => rfl
    | none => rw [lookupAttr_append]
  have hOverride : forall v, lookupAttr key overrides = some v ->
      lookupAttr key (overlayAttrs (overlayAttrs f.baseAttrs tAttrs) overrides) = some v := by
    intro v hOv
    rw [hLookup, hOv]
  have hTraitWins : forall v, lookupAttr key overrides = none ->
      lookupAttr key tAttrs = some v ->
      lookupAttr key (overlayAttrs (overlayAttrs f.baseAttrs tAttrs) overrides) = some v := by
    intro v hNoOv hT
    rw [hLookup, hNoOv, hT]
  have hBaseFallback : lookupAttr key overrides = none ->
      lookupAttr key tAttrs = none ->
      lookupAttr key (overlayAttrs (overlayAttrs f.baseAttrs tAttrs) overrides) =
        lookupAttr key f.baseAttrs := by
    intro hNoOv hNoT
    rw [hLookup, hNoOv, hNoT]
  exact And.intro hInst (And.intro hLookup (And.intro hOverride (And.intro hTraitWins hBaseFallback)))

/-- Trait-override collision verdict: checks whether an expectation about an
attribute key matches the resolved factory value. -/
def factoryExpectationStatus (f : FactoryDef) (traitNames : List String)
    (overrides : AttrMap) (key : String) (expected : AttrVal) : VerifyStatus :=
  match instantiateFactory f traitNames overrides with
  | none => VerifyStatus.unknown
  | some merged =>
      if lookupAttr key merged == some expected then
        VerifyStatus.checked
      else
        VerifyStatus.refuted

/-! ## Eager `let!` DB persistence prior to example execution -/

inductive LetKind where
  | lazy
  | eagerBang
  deriving Repr, BEq, DecidableEq

structure LetDecl where
  kind : LetKind
  bindingName : String
  factoryName : String
  traits : List String
  overrides : AttrMap
  deriving Repr, BEq, DecidableEq

structure DbRecord where
  recordId : Nat
  tableName : String
  bindingName : String
  attrs : AttrMap
  deriving Repr, BEq, DecidableEq

structure SetupState where
  nextId : Nat
  records : List DbRecord
  trace : List String
  deriving Repr, BEq, DecidableEq

def emptySetupState : SetupState :=
  { nextId := 1, records := [], trace := [] }

def lookupFactory (reg : List FactoryDef) (name : String) : Option FactoryDef :=
  match reg with
  | [] => none
  | f :: rest => if f.factoryName == name then some f else lookupFactory rest name

def lookupDbRecord (bindingName : String) : List DbRecord -> Option DbRecord
  | [] => none
  | r :: rest => if r.bindingName == bindingName then some r else lookupDbRecord bindingName rest

def applyLetDecl (reg : List FactoryDef) (decl : LetDecl) (st : SetupState) :
    Option SetupState :=
  match decl.kind with
  | LetKind.lazy =>
      some st
  | LetKind.eagerBang =>
      match lookupFactory reg decl.factoryName with
      | none => none
      | some f =>
          match instantiateFactory f decl.traits decl.overrides with
          | none => none
          | some attrs =>
              let rec_ : DbRecord := {
                recordId := st.nextId
                tableName := f.factoryName
                bindingName := decl.bindingName
                attrs := attrs
              }
              some {
                nextId := st.nextId + 1
                records := rec_ :: st.records
                trace := st.trace ++ ["let!:" ++ decl.bindingName]
              }

def runSetupPhase (reg : List FactoryDef) : List LetDecl -> SetupState -> Option SetupState
  | [], st => some st
  | d :: rest, st =>
      match applyLetDecl reg d st with
      | none => none
      | some st' => runSetupPhase reg rest st'

def runExampleLifecycle (reg : List FactoryDef) (decls : List LetDecl)
    (exampleTag : String) (init : SetupState) : Option SetupState :=
  match runSetupPhase reg decls init with
  | none => none
  | some preExample =>
      some { preExample with trace := preExample.trace ++ [exampleTag] }

/-- Theorem 2: Every `let!` declaration persists its resolved factory record
into the DB state before the example body executes (and records its `let!`
event before the example tag), whereas a lazy `let` declaration does not insert
any DB record during the pre-example setup phase. -/
theorem let_bang_persists_record_before_example
    (reg : List FactoryDef) (f : FactoryDef) (decl lazyDecl : LetDecl)
    (attrs : AttrMap) (exampleTag : String) (init : SetupState)
    (hEager : decl.kind = LetKind.eagerBang)
    (hLazy : lazyDecl.kind = LetKind.lazy)
    (hFac : lookupFactory reg decl.factoryName = some f)
    (hInst : instantiateFactory f decl.traits decl.overrides = some attrs) :
    Exists (fun preState =>
      runSetupPhase reg [decl] init = some preState /\
      preState.records.length = init.records.length + 1 /\
      lookupDbRecord decl.bindingName preState.records =
        some {
          recordId := init.nextId
          tableName := f.factoryName
          bindingName := decl.bindingName
          attrs := attrs
        } /\
      runExampleLifecycle reg [decl] exampleTag init =
        some { preState with trace := init.trace ++ ["let!:" ++ decl.bindingName, exampleTag] } /\
      runSetupPhase reg [lazyDecl] init = some init) := by
  let rec_ : DbRecord := {
    recordId := init.nextId
    tableName := f.factoryName
    bindingName := decl.bindingName
    attrs := attrs
  }
  let preState : SetupState := {
    nextId := init.nextId + 1
    records := rec_ :: init.records
    trace := init.trace ++ ["let!:" ++ decl.bindingName]
  }
  refine Exists.intro preState ?_
  have hSetup : runSetupPhase reg [decl] init = some preState := by
    simp [runSetupPhase, applyLetDecl, hEager, hFac, hInst, preState, rec_]
  have hLen : preState.records.length = init.records.length + 1 := by
    simp [preState]
  have hLookup : lookupDbRecord decl.bindingName preState.records = some rec_ := by
    simp [preState, rec_, lookupDbRecord]
  have hLife : runExampleLifecycle reg [decl] exampleTag init =
      some { preState with trace := init.trace ++ ["let!:" ++ decl.bindingName, exampleTag] } := by
    simp [runExampleLifecycle, hSetup, preState, List.append_assoc]
  have hLazySetup : runSetupPhase reg [lazyDecl] init = some init := by
    simp [runSetupPhase, applyLetDecl, hLazy]
  exact And.intro hSetup (And.intro hLen (And.intro hLookup (And.intro hLife hLazySetup)))

/-! ## Bounded stub assumptions as explicit formal hypotheses -/

inductive ArgPred where
  | eqVal (expected : AttrVal)
  | intGt (threshold : Int)
  | anyArg
  deriving Repr, BEq, DecidableEq

def evalArgPred : ArgPred -> AttrVal -> Bool
  | ArgPred.eqVal expected, arg => arg == expected
  | ArgPred.intGt threshold, AttrVal.int n => decide (n > threshold)
  | ArgPred.intGt _, _ => false
  | ArgPred.anyArg, _ => true

structure StubAssumption where
  collaborator : String
  methodName : String
  argPred : ArgPred
  returnVal : AttrVal
  deriving Repr, BEq, DecidableEq

/-- A collaborator environment maps `(collaborator, methodName, arg)` to an
optional return value. -/
abbrev CollaboratorEnv := String -> String -> AttrVal -> Option AttrVal

def satisfiesStub (env : CollaboratorEnv) (a : StubAssumption) : Prop :=
  forall arg : AttrVal,
    evalArgPred a.argPred arg = true ->
    env a.collaborator a.methodName arg = some a.returnVal

def inList {alpha : Type} (x : alpha) : List alpha -> Prop
  | [] => False
  | y :: ys => x = y \/ inList x ys

/-- Explicit formal hypothesis stating that collaborator environment `env`
honors every extracted bounded stub assumption in `assumptions`. -/
def AssumedContract (assumptions : List StubAssumption) (env : CollaboratorEnv) : Prop :=
  forall a : StubAssumption, inList a assumptions -> satisfiesStub env a

def convertAmountWithCollaborator (env : CollaboratorEnv)
    (collaborator methodName : String) (currency : AttrVal) (units : Int) : Option Int :=
  match env collaborator methodName currency with
  | some (AttrVal.int rate) => some (units * rate)
  | _ => none

def singleCallEnv (collaborator methodName : String) (arg : AttrVal)
    (ret : AttrVal) : CollaboratorEnv :=
  fun c m a =>
    if c == collaborator && m == methodName && a == arg then
      some ret
    else
      none

def predCallEnv (stub : StubAssumption) : CollaboratorEnv :=
  fun c m a =>
    if c == stub.collaborator && m == stub.methodName && evalArgPred stub.argPred a then
      some stub.returnVal
    else
      none

/-- Theorem 3: A bounded stub yields a conditional property guarded explicitly
by `AssumedContract assumptions env -> Property env`. -/
theorem bounded_stub_yields_conditional_assumed_property
    (assumptions : List StubAssumption) (stub : StubAssumption)
    (arg : AttrVal) (rate units : Int)
    (hMem : inList stub assumptions)
    (hPred : evalArgPred stub.argPred arg = true)
    (hRet : stub.returnVal = AttrVal.int rate) :
    forall env : CollaboratorEnv,
      AssumedContract assumptions env ->
      env stub.collaborator stub.methodName arg = some (AttrVal.int rate) /\
      convertAmountWithCollaborator env stub.collaborator stub.methodName arg units =
        some (units * rate) := by
  intro env hContract
  have hSat : satisfiesStub env stub := hContract stub hMem
  have hCall : env stub.collaborator stub.methodName arg = some (AttrVal.int rate) := by
    have hRaw := hSat arg hPred
    rw [hRet] at hRaw
    exact hRaw
  have hConv :
      convertAmountWithCollaborator env stub.collaborator stub.methodName arg units =
        some (units * rate) := by
    unfold convertAmountWithCollaborator
    rw [hCall]
  exact And.intro hCall hConv

/-- Theorem 4: Satisfying a bounded stub assumption on a stub environment does
NOT imply unconditional truth across arbitrary collaborator environments; a
diverging real collaborator invalidates the property. -/
theorem stub_assumption_does_not_imply_unconditional_truth
    (stub : StubAssumption) (arg : AttrVal) (stubRate realRate units : Int)
    (hPred : evalArgPred stub.argPred arg = true)
    (hRet : stub.returnVal = AttrVal.int stubRate)
    (hDiff : Not (stubRate = realRate))
    (hNonZero : Not (units = 0)) :
    Exists (fun stubEnv : CollaboratorEnv =>
      AssumedContract [stub] stubEnv /\
      convertAmountWithCollaborator stubEnv stub.collaborator stub.methodName arg units =
        some (units * stubRate)) /\
    Exists (fun realEnv : CollaboratorEnv =>
      Not (AssumedContract [stub] realEnv) /\
      convertAmountWithCollaborator realEnv stub.collaborator stub.methodName arg units =
        some (units * realRate) /\
      Not (convertAmountWithCollaborator realEnv stub.collaborator stub.methodName arg units =
        some (units * stubRate))) /\
    Not (forall env : CollaboratorEnv,
      convertAmountWithCollaborator env stub.collaborator stub.methodName arg units =
        some (units * stubRate)) := by
  let stubEnv : CollaboratorEnv := predCallEnv stub
  let realEnv : CollaboratorEnv :=
    singleCallEnv stub.collaborator stub.methodName arg (AttrVal.int realRate)
  have hStubContract : AssumedContract [stub] stubEnv := by
    intro a hIn
    cases hIn with
    | inl hEq =>
        subst hEq
        intro x hx
        simp [stubEnv, predCallEnv, hx]
    | inr hFalse =>
        exact False.elim hFalse
  have hStubConv :
      convertAmountWithCollaborator stubEnv stub.collaborator stub.methodName arg units =
        some (units * stubRate) := by
    have hCond := bounded_stub_yields_conditional_assumed_property
      [stub] stub arg stubRate units (Or.inl rfl) hPred hRet stubEnv hStubContract
    exact hCond.2
  have hRealCall :
      realEnv stub.collaborator stub.methodName arg = some (AttrVal.int realRate) := by
    simp [realEnv, singleCallEnv, attrVal_beq_self]
  have hRealNotContract : Not (AssumedContract [stub] realEnv) := by
    intro hC
    have hSat := hC stub (Or.inl rfl) arg hPred
    rw [hRealCall, hRet] at hSat
    have hEqRate : realRate = stubRate := by
      injection hSat with hVal
      injection hVal
    exact hDiff hEqRate.symm
  have hRealConv :
      convertAmountWithCollaborator realEnv stub.collaborator stub.methodName arg units =
        some (units * realRate) := by
    unfold convertAmountWithCollaborator
    rw [hRealCall]
  have hMulNe : Not (units * realRate = units * stubRate) := by
    intro hEqMul
    have hCancel : realRate = stubRate := Int.eq_of_mul_eq_mul_left hNonZero hEqMul
    exact hDiff hCancel.symm
  have hRealNeStub :
      Not (convertAmountWithCollaborator realEnv stub.collaborator stub.methodName arg units =
        some (units * stubRate)) := by
    rw [hRealConv]
    intro hSome
    injection hSome with hEqMul
    exact hMulNe hEqMul
  have hNotUncond :
      Not (forall env : CollaboratorEnv,
        convertAmountWithCollaborator env stub.collaborator stub.methodName arg units =
          some (units * stubRate)) := by
    intro hAll
    exact hRealNeStub (hAll realEnv)
  exact And.intro
    (Exists.intro stubEnv (And.intro hStubContract hStubConv))
    (And.intro
      (Exists.intro realEnv (And.intro hRealNotContract (And.intro hRealConv hRealNeStub)))
      hNotUncond)

/-! ## Counterexample: Stubbed vs Real Collaborator Contract Divergence -/

def stubDriftVerdict (stubEnv realEnv : CollaboratorEnv)
    (collaborator methodName : String) (arg : AttrVal)
    (units expectedTotal : Int) : VerifyStatus :=
  let stubOk :=
    convertAmountWithCollaborator stubEnv collaborator methodName arg units == some expectedTotal
  let realOk :=
    convertAmountWithCollaborator realEnv collaborator methodName arg units == some expectedTotal
  if stubOk && !realOk then
    VerifyStatus.refuted
  else if stubOk && realOk then
    VerifyStatus.checked
  else
    VerifyStatus.refuted

def pricingStubAssumption : StubAssumption := {
  collaborator := "pricing_service"
  methodName := "rate_for"
  argPred := ArgPred.eqVal (AttrVal.sym "usd")
  returnVal := AttrVal.int 10
}

def pricingStubEnv : CollaboratorEnv :=
  singleCallEnv "pricing_service" "rate_for" (AttrVal.sym "usd") (AttrVal.int 10)

def pricingRealEnv : CollaboratorEnv :=
  singleCallEnv "pricing_service" "rate_for" (AttrVal.sym "usd") (AttrVal.int 25)

/-- Theorem 5: Stubbed collaborator divergence counterexample.
(a) Concrete witness: stub returns `rate = 10` while real collaborator returns
    `rate = 25`, so the spec passes under the stub (`100 = 100`) but fails
    against the real collaborator (`250 != 100`), producing `VerifyStatus.refuted`.
(b) Parametric law: for any collaborator, method, argument, non-zero units, and
    diverging `stubRate != realRate`, the stub-vs-real verdict is `VerifyStatus.refuted`. -/
theorem stub_vs_real_collaborator_divergence_counterexample
    (collaborator methodName : String) (arg : AttrVal)
    (stubRate realRate units : Int)
    (hDiff : Not (stubRate = realRate))
    (hNonZero : Not (units = 0)) :
    convertAmountWithCollaborator pricingStubEnv "pricing_service" "rate_for"
      (AttrVal.sym "usd") 10 = some 100 /\
    convertAmountWithCollaborator pricingRealEnv "pricing_service" "rate_for"
      (AttrVal.sym "usd") 10 = some 250 /\
    stubDriftVerdict pricingStubEnv pricingRealEnv "pricing_service" "rate_for"
      (AttrVal.sym "usd") 10 100 = VerifyStatus.refuted /\
    stubDriftVerdict
      (singleCallEnv collaborator methodName arg (AttrVal.int stubRate))
      (singleCallEnv collaborator methodName arg (AttrVal.int realRate))
      collaborator methodName arg units (units * stubRate) = VerifyStatus.refuted := by
  have hConcrete1 :
      convertAmountWithCollaborator pricingStubEnv "pricing_service" "rate_for"
        (AttrVal.sym "usd") 10 = some 100 := by
    rfl
  have hConcrete2 :
      convertAmountWithCollaborator pricingRealEnv "pricing_service" "rate_for"
        (AttrVal.sym "usd") 10 = some 250 := by
    rfl
  have hConcrete3 :
      stubDriftVerdict pricingStubEnv pricingRealEnv "pricing_service" "rate_for"
        (AttrVal.sym "usd") 10 100 = VerifyStatus.refuted := by
    rfl
  have hStubEval :
      convertAmountWithCollaborator
        (singleCallEnv collaborator methodName arg (AttrVal.int stubRate))
        collaborator methodName arg units = some (units * stubRate) := by
    simp [convertAmountWithCollaborator, singleCallEnv, attrVal_beq_self]
  have hRealEval :
      convertAmountWithCollaborator
        (singleCallEnv collaborator methodName arg (AttrVal.int realRate))
        collaborator methodName arg units = some (units * realRate) := by
    simp [convertAmountWithCollaborator, singleCallEnv, attrVal_beq_self]
  have hMulNe : Not (units * realRate = units * stubRate) := by
    intro hEqMul
    have hCancel : realRate = stubRate := Int.eq_of_mul_eq_mul_left hNonZero hEqMul
    exact hDiff hCancel.symm
  have hBeqFalse :
      (some (units * realRate) == some (units * stubRate)) = false := by
    cases h : (some (units * realRate) == some (units * stubRate)) with
    | false => rfl
    | true =>
        have hEq : some (units * realRate) = some (units * stubRate) := beq_iff_eq.mp h
        injection hEq with hEqMul
        exact False.elim (hMulNe hEqMul)
  have hParam :
      stubDriftVerdict
        (singleCallEnv collaborator methodName arg (AttrVal.int stubRate))
        (singleCallEnv collaborator methodName arg (AttrVal.int realRate))
        collaborator methodName arg units (units * stubRate) = VerifyStatus.refuted := by
    unfold stubDriftVerdict
    rw [hStubEval, hRealEval, hBeqFalse]
    simp
  exact And.intro hConcrete1 (And.intro hConcrete2 (And.intro hConcrete3 hParam))

/-! ## Fail-Closed Boundaries: `allow_any_instance_of`, `receive_message_chain`, Dynamic Stubs -/

inductive StubSiteKind where
  | boundedStub (assumption : StubAssumption)
  | allowAnyInstanceOf (className : String) (methodName : String)
  | receiveMessageChain (chain : List String)
  | dynamicRuntimeStub (exprTag : String)
  deriving Repr, BEq, DecidableEq

structure StubExtractionDecision where
  status : VerifyStatus
  assumptions : Option (List StubAssumption)
  unconditionalProved : Bool
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

def classifyStubSite : StubSiteKind -> StubExtractionDecision
  | StubSiteKind.boundedStub a => {
      status := VerifyStatus.checked
      assumptions := some [a]
      unconditionalProved := false
      normativeApproved := false
    }
  | StubSiteKind.allowAnyInstanceOf _ _ => {
      status := VerifyStatus.unknown
      assumptions := none
      unconditionalProved := false
      normativeApproved := false
    }
  | StubSiteKind.receiveMessageChain _ => {
      status := VerifyStatus.unknown
      assumptions := none
      unconditionalProved := false
      normativeApproved := false
    }
  | StubSiteKind.dynamicRuntimeStub _ => {
      status := VerifyStatus.unknown
      assumptions := none
      unconditionalProved := false
      normativeApproved := false
    }

/-- Theorem 6: `allow_any_instance_of`, `receive_message_chain`, and dynamic
runtime stubbing all fail closed to `VerifyStatus.unknown` with `assumptions = none`,
and no stub site ever yields `unconditionalProved = true` or `normativeApproved = true`. -/
theorem any_instance_or_message_chain_mock_fails_closed
    (className methodName exprTag : String)
    (chain : List String) (site : StubSiteKind) :
    classifyStubSite (StubSiteKind.allowAnyInstanceOf className methodName) = {
      status := VerifyStatus.unknown
      assumptions := none
      unconditionalProved := false
      normativeApproved := false
    } /\
    classifyStubSite (StubSiteKind.receiveMessageChain chain) = {
      status := VerifyStatus.unknown
      assumptions := none
      unconditionalProved := false
      normativeApproved := false
    } /\
    classifyStubSite (StubSiteKind.dynamicRuntimeStub exprTag) = {
      status := VerifyStatus.unknown
      assumptions := none
      unconditionalProved := false
      normativeApproved := false
    } /\
    (classifyStubSite site).unconditionalProved = false /\
    (classifyStubSite site).normativeApproved = false := by
  have hUncond : (classifyStubSite site).unconditionalProved = false := by
    cases site <;> rfl
  have hNorm : (classifyStubSite site).normativeApproved = false := by
    cases site <;> rfl
  exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro hUncond hNorm)))

end RspecFactoryStubAssumptions
