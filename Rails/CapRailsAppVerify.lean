import Std

/-!
W179: Capability 8 - arbitrary Rails application verification boundary.

This file formalizes a four-layer Rails request pipeline:

  Router -> Controller (AuthFilter + StrongParams)
         -> Model (Validations + Business Policy)
         -> Database (Constraints)

The central positive result is an assume-guarantee composition theorem:
when each layer enforces its declared contract, every request accepted by
the pipeline satisfies the end-to-end security and domain invariant.

The file also proves concrete counterexamples for omitted authentication
filtering and omitted strong-parameters filtering, a cross-layer drift
counterexample when the model threshold changes without updating the
contract, a diagonalization theorem showing that no total decider can
soundly and completely decide semantic safety for arbitrary indexed Rails
applications, and a fail-closed partial-coverage theorem for manifests
containing unmodeled layers or actions.

All syntax in this file is pure ASCII. The development is constructive and
uses no nonstandard primitives.
-/

namespace CapRailsAppVerify

/-- Actions routed by the modeled Rails application. -/
inductive Action where
  | createOrder
  | grantAdmin
  | unknown
  deriving Repr, BEq, DecidableEq

/-- Attributes of an incoming or sanitized request. -/
structure Request where
  action : Action
  authenticated : Bool
  authorized : Bool
  admin : Bool
  role : Bool
  amount : Int
  key : Nat
  deriving Repr, BEq, DecidableEq

/-- Controller/spec contract that states the declared application scope. -/
structure Contract where
  maxAmount : Int
  permittedParams : List String
  deriving Repr, BEq, DecidableEq

/-- Per-layer configuration of the four-layer pipeline. -/
structure PipelineConfig where
  routerEnabled : Bool
  authFilterEnabled : Bool
  strongParamsEnabled : Bool
  modelEnabled : Bool
  dbConstraintEnabled : Bool
  permitList : List String
  modelMaxAmount : Int
  deriving Repr, BEq, DecidableEq

/-- Database state: primary/unique keys already present. -/
structure DbState where
  usedKeys : List Nat
  deriving Repr, BEq, DecidableEq

/-- Layer 1 (Router): route only `orders#create`. -/
def routerPass (enabled : Bool) (r : Request) : Bool :=
  enabled && (r.action == Action.createOrder)

theorem routerPass_true_action (r : Request)
    (h : routerPass true r = true) : r.action = Action.createOrder := by
  cases hAction : r.action with
  | createOrder => rfl
  | grantAdmin =>
      unfold routerPass at h
      rw [hAction] at h
      exact absurd h (by decide)
  | unknown =>
      unfold routerPass at h
      rw [hAction] at h
      exact absurd h (by decide)

/-- Layer 2a (AuthFilter): require authenticated and authorized. -/
def isAuthenticated (r : Request) : Bool := r.authenticated

def isAuthorized (r : Request) : Bool := r.authorized

def authFilterPass (enabled : Bool) (r : Request) : Bool :=
  (!enabled) || (isAuthenticated r && isAuthorized r)

theorem authFilterPass_true_inv (r : Request)
    (h : authFilterPass true r = true) :
    isAuthenticated r = true /\ isAuthorized r = true := by
  unfold authFilterPass at h
  simp [isAuthenticated, isAuthorized] at h
  exact h

/-- Layer 2b (StrongParams): only permitted keys survive. -/
def hasPermit (permitList : List String) (paramName : String) : Bool :=
  permitList.contains paramName

def strongParams (enabled : Bool) (permitList : List String) (r : Request) : Request :=
  if enabled then
    { r with admin := r.admin && hasPermit permitList "admin",
             role := r.role && hasPermit permitList "role" }
  else
    r

theorem strongParams_action (enabled : Bool) (permitList : List String) (r : Request) :
    (strongParams enabled permitList r).action = r.action := by
  unfold strongParams
  cases enabled <;> simp

theorem strongParams_authenticated (enabled : Bool) (permitList : List String) (r : Request) :
    (strongParams enabled permitList r).authenticated = r.authenticated := by
  unfold strongParams
  cases enabled <;> simp

theorem strongParams_authorized (enabled : Bool) (permitList : List String) (r : Request) :
    (strongParams enabled permitList r).authorized = r.authorized := by
  unfold strongParams
  cases enabled <;> simp

theorem strongParams_amount (enabled : Bool) (permitList : List String) (r : Request) :
    (strongParams enabled permitList r).amount = r.amount := by
  unfold strongParams
  cases enabled <;> simp

theorem strongParams_key (enabled : Bool) (permitList : List String) (r : Request) :
    (strongParams enabled permitList r).key = r.key := by
  unfold strongParams
  cases enabled <;> simp

theorem strongParams_admin_false (permitList : List String) (r : Request)
    (h : permitList.contains "admin" = false) :
    (strongParams true permitList r).admin = false := by
  unfold strongParams hasPermit
  rw [h]
  simp

theorem strongParams_role_false (permitList : List String) (r : Request)
    (h : permitList.contains "role" = false) :
    (strongParams true permitList r).role = false := by
  unfold strongParams hasPermit
  rw [h]
  simp

/-- Layer 3 (Model): amount validation and business policy range. -/
def amountInRange (limit : Int) (amount : Int) : Bool :=
  decide (0 <= amount /\ amount <= limit)

def modelPass (enabled : Bool) (limit : Int) (r : Request) : Bool :=
  (!enabled) || amountInRange limit r.amount

theorem modelPass_true_inv (limit : Int) (r : Request)
    (h : modelPass true limit r = true) :
    0 <= r.amount /\ r.amount <= limit := by
  unfold modelPass at h
  simp [amountInRange] at h
  exact h

/-- Layer 4 (Database): unique key constraint. -/
def uniqueKey (db : DbState) (key : Nat) : Bool :=
  !(db.usedKeys.contains key)

def dbPass (enabled : Bool) (db : DbState) (r : Request) : Bool :=
  (!enabled) || uniqueKey db r.key

theorem dbPass_true_inv (db : DbState) (r : Request)
    (h : dbPass true db r = true) :
    uniqueKey db r.key = true := by
  unfold dbPass at h
  simp at h
  exact h

/-- The four-layer pipeline: Router -> AuthFilter -> StrongParams -> Model -> DB. -/
def runPipeline (cfg : PipelineConfig) (db : DbState) (r : Request) : Option Request :=
  if routerPass cfg.routerEnabled r then
    if authFilterPass cfg.authFilterEnabled r then
      if modelPass cfg.modelEnabled cfg.modelMaxAmount
          (strongParams cfg.strongParamsEnabled cfg.permitList r) then
        if dbPass cfg.dbConstraintEnabled db
            (strongParams cfg.strongParamsEnabled cfg.permitList r) then
          some (strongParams cfg.strongParamsEnabled cfg.permitList r)
        else
          none
      else
        none
    else
      none
  else
    none

theorem runPipeline_some_inv (cfg : PipelineConfig) (db : DbState) (r acc : Request)
    (h : runPipeline cfg db r = some acc) :
    routerPass cfg.routerEnabled r = true /\
    authFilterPass cfg.authFilterEnabled r = true /\
    acc = strongParams cfg.strongParamsEnabled cfg.permitList r /\
    modelPass cfg.modelEnabled cfg.modelMaxAmount
      (strongParams cfg.strongParamsEnabled cfg.permitList r) = true /\
    dbPass cfg.dbConstraintEnabled db
      (strongParams cfg.strongParamsEnabled cfg.permitList r) = true := by
  unfold runPipeline at h
  by_cases hRouter : routerPass cfg.routerEnabled r = true
  case pos =>
    rw [ite_eq_left hRouter] at h
    by_cases hAuth : authFilterPass cfg.authFilterEnabled r = true
    case pos =>
      rw [ite_eq_left hAuth] at h
      by_cases hModel : modelPass cfg.modelEnabled cfg.modelMaxAmount
          (strongParams cfg.strongParamsEnabled cfg.permitList r) = true
      case pos =>
        rw [ite_eq_left hModel] at h
        by_cases hDb : dbPass cfg.dbConstraintEnabled db
            (strongParams cfg.strongParamsEnabled cfg.permitList r) = true
        case pos =>
          rw [ite_eq_left hDb] at h
          cases h
          exact And.intro hRouter
            (And.intro hAuth (And.intro rfl (And.intro hModel hDb)))
        case neg =>
          rw [ite_eq_right hDb] at h
          cases h
      case neg =>
        rw [ite_eq_right hModel] at h
        cases h
    case neg =>
      rw [ite_eq_right hAuth] at h
      cases h
  case neg =>
    rw [ite_eq_right hRouter] at h
    cases h

/-- Assume-guarantee contract of the four-layer composition. -/
def assumeGuaranteeContract (cfg : PipelineConfig) (contract : Contract) : Prop :=
  cfg.routerEnabled = true /\
  cfg.authFilterEnabled = true /\
  cfg.strongParamsEnabled = true /\
  cfg.modelEnabled = true /\
  cfg.dbConstraintEnabled = true /\
  cfg.permitList.contains "admin" = false /\
  cfg.permitList.contains "role" = false /\
  cfg.modelMaxAmount <= contract.maxAmount

/-- Theorem 1 (Assume-Guarantee composition soundness):
when Router, AuthFilter, StrongParams, Model validation/policy, and the DB
constraint each enforce their declared guarantee, every request accepted by
the pipeline satisfies the end-to-end security and domain invariant. -/
theorem assume_guarantee_layer_composition_sound
    (cfg : PipelineConfig) (contract : Contract) (db : DbState)
    (r accepted : Request)
    (hContract : assumeGuaranteeContract cfg contract)
    (hAccepted : runPipeline cfg db r = some accepted) :
    accepted.action = Action.createOrder /\
    accepted.authenticated = true /\
    accepted.authorized = true /\
    accepted.admin = false /\
    accepted.role = false /\
    0 <= accepted.amount /\
    accepted.amount <= contract.maxAmount /\
    uniqueKey db accepted.key = true := by
  have hRouterCfg : cfg.routerEnabled = true := hContract.1
  have hAuthCfg : cfg.authFilterEnabled = true := hContract.2.1
  have hStrongCfg : cfg.strongParamsEnabled = true := hContract.2.2.1
  have hModelCfg : cfg.modelEnabled = true := hContract.2.2.2.1
  have hDbCfg : cfg.dbConstraintEnabled = true := hContract.2.2.2.2.1
  have hPermitAdmin : cfg.permitList.contains "admin" = false :=
    hContract.2.2.2.2.2.1
  have hPermitRole : cfg.permitList.contains "role" = false :=
    hContract.2.2.2.2.2.2.1
  have hModelLe : cfg.modelMaxAmount <= contract.maxAmount :=
    hContract.2.2.2.2.2.2.2
  have hInv := runPipeline_some_inv cfg db r accepted hAccepted
  have hRouterPass : routerPass cfg.routerEnabled r = true := hInv.1
  have hAuthPass : authFilterPass cfg.authFilterEnabled r = true := hInv.2.1
  have hAccEq : accepted =
      strongParams cfg.strongParamsEnabled cfg.permitList r := hInv.2.2.1
  have hModelPass : modelPass cfg.modelEnabled cfg.modelMaxAmount
      (strongParams cfg.strongParamsEnabled cfg.permitList r) = true :=
    hInv.2.2.2.1
  have hDbPass : dbPass cfg.dbConstraintEnabled db
      (strongParams cfg.strongParamsEnabled cfg.permitList r) = true :=
    hInv.2.2.2.2
  have hRouterAction : r.action = Action.createOrder := by
    rw [hRouterCfg] at hRouterPass
    exact routerPass_true_action r hRouterPass
  have hAuthFields : r.authenticated = true /\ r.authorized = true := by
    rw [hAuthCfg] at hAuthPass
    exact authFilterPass_true_inv r hAuthPass
  have hModelFields : 0 <=
        (strongParams cfg.strongParamsEnabled cfg.permitList r).amount /\
      (strongParams cfg.strongParamsEnabled cfg.permitList r).amount <=
        cfg.modelMaxAmount := by
    rw [hModelCfg] at hModelPass
    exact modelPass_true_inv cfg.modelMaxAmount
      (strongParams cfg.strongParamsEnabled cfg.permitList r) hModelPass
  have hDbField : uniqueKey db
      (strongParams cfg.strongParamsEnabled cfg.permitList r).key = true := by
    rw [hDbCfg] at hDbPass
    exact dbPass_true_inv db
      (strongParams cfg.strongParamsEnabled cfg.permitList r) hDbPass
  rw [hStrongCfg] at hModelFields hDbField
  rw [strongParams_amount] at hModelFields
  rw [strongParams_key] at hDbField
  cases hAccEq
  rw [hStrongCfg]
  constructor
  case left =>
    rw [strongParams_action]
    exact hRouterAction
  constructor
  case left =>
    rw [strongParams_authenticated]
    exact hAuthFields.1
  constructor
  case left =>
    rw [strongParams_authorized]
    exact hAuthFields.2
  constructor
  case left =>
    exact strongParams_admin_false cfg.permitList r hPermitAdmin
  constructor
  case left =>
    exact strongParams_role_false cfg.permitList r hPermitRole
  constructor
  case left =>
    rw [strongParams_amount]
    exact hModelFields.1
  constructor
  case left =>
    rw [strongParams_amount]
    exact Int.le_trans hModelFields.2 hModelLe
  case right =>
    rw [strongParams_key]
    exact hDbField

/-- Empty database used by the concrete counterexamples. -/
def emptyDb : DbState := { usedKeys := [] }

/-- Baseline safe configuration used to derive concrete counterexamples. -/
def safeContract : Contract :=
  { maxAmount := 1000, permittedParams := ["amount", "key"] }

def safeConfig : PipelineConfig :=
  { routerEnabled := true,
    authFilterEnabled := true,
    strongParamsEnabled := true,
    modelEnabled := true,
    dbConstraintEnabled := true,
    permitList := ["amount", "key"],
    modelMaxAmount := 1000 }

/-- Theorem 2 (Missing AuthFilter counterexample):
omitting the AuthFilter accepts a concrete unauthenticated and unauthorized
request, violating the end-to-end security invariant. -/
def bypassConfig : PipelineConfig :=
  { safeConfig with authFilterEnabled := false }

def unauthenticatedRequest : Request :=
  { action := Action.createOrder,
    authenticated := false,
    authorized := false,
    admin := false,
    role := false,
    amount := 100,
    key := 2 }

def unauthenticatedAccepted : Request := unauthenticatedRequest

theorem missing_auth_filter_bypass_counterexample :
    bypassConfig.authFilterEnabled = false /\
    unauthenticatedRequest.authenticated = false /\
    unauthenticatedRequest.authorized = false /\
    runPipeline bypassConfig emptyDb unauthenticatedRequest =
      some unauthenticatedAccepted /\
    unauthenticatedAccepted.authenticated = false /\
    Not (unauthenticatedAccepted.authenticated = true) := by
  decide

/-- Theorem 3 (Mass-assignment counterexample):
omitting StrongParams filtering lets an attacker pass `admin=true` and the
pipeline accepts a request with escalated privilege. -/
def massAssignmentConfig : PipelineConfig :=
  { safeConfig with strongParamsEnabled := false }

def massAssignmentRequest : Request :=
  { action := Action.createOrder,
    authenticated := true,
    authorized := true,
    admin := true,
    role := true,
    amount := 100,
    key := 3 }

def massAssignmentAccepted : Request := massAssignmentRequest

theorem mass_assignment_unpermitted_param_counterexample :
    massAssignmentConfig.strongParamsEnabled = false /\
    massAssignmentRequest.admin = true /\
    runPipeline massAssignmentConfig emptyDb massAssignmentRequest =
      some massAssignmentAccepted /\
    massAssignmentAccepted.admin = true /\
    massAssignmentAccepted.role = true := by
  decide

/-- Contract-satisfaction predicate used for cross-layer drift detection. -/
def contractAmountSatisfied (contract : Contract) (r : Request) : Bool :=
  decide (0 <= r.amount /\ r.amount <= contract.maxAmount)

def layerDriftDetected (cfg : PipelineConfig) (contract : Contract) : Bool :=
  cfg.modelMaxAmount != contract.maxAmount

/-- Theorem 4 (Cross-layer drift):
changing the Model threshold from 100 to 1000 without updating the
Controller/Spec contract (declared max 100) accepts an amount 500 request
that violates the declared contract. -/
def baselineContract : Contract :=
  { maxAmount := 100, permittedParams := ["amount", "key"] }

def baselineConfig : PipelineConfig :=
  { routerEnabled := true,
    authFilterEnabled := true,
    strongParamsEnabled := true,
    modelEnabled := true,
    dbConstraintEnabled := true,
    permitList := baselineContract.permittedParams,
    modelMaxAmount := baselineContract.maxAmount }

def driftConfig : PipelineConfig :=
  { baselineConfig with modelMaxAmount := 1000 }

def driftRequest : Request :=
  { action := Action.createOrder,
    authenticated := true,
    authorized := true,
    admin := false,
    role := false,
    amount := 500,
    key := 4 }

def driftAccepted : Request := driftRequest

theorem cross_layer_drift_detected_when_model_changes :
    baselineConfig.modelMaxAmount = baselineContract.maxAmount /\
    layerDriftDetected driftConfig baselineContract = true /\
    contractAmountSatisfied baselineContract driftRequest = false /\
    runPipeline driftConfig emptyDb driftRequest = some driftAccepted /\
    runPipeline baselineConfig emptyDb driftRequest = none := by
  decide

/-- Semantic safety of indexed Rails applications is an arbitrary predicate
on application indices. A total verifier decides it soundly and completely
when it accepts exactly the safe indices and rejects exactly the unsafe ones. -/
def VerifierSound (V : Nat -> Nat -> Bool) (safe : Nat -> Prop) : Prop :=
  forall i : Nat, V i i = true -> safe i

def VerifierComplete (V : Nat -> Nat -> Bool) (safe : Nat -> Prop) : Prop :=
  forall i : Nat, V i i = false -> Not (safe i)

/-- Theorem 5 (Whole-app unconditional verifier impossibility):
for every total decider `V : Nat -> Nat -> Bool`, diagonalization constructs
a semantic safety family `safe` that `V` cannot decide both soundly and
completely. This is the formal boundary explaining why arbitrary Rails
application verification remains `unknown` / research. -/
theorem whole_app_unconditional_verifier_impossible
    (V : Nat -> Nat -> Bool) :
    exists safe : Nat -> Prop,
      Not (VerifierSound V safe /\ VerifierComplete V safe) := by
  refine Exists.intro (fun i : Nat => V i i = false) ?_
  intro h
  have hSound : VerifierSound V (fun i : Nat => V i i = false) := h.1
  have hComplete : VerifierComplete V (fun i : Nat => V i i = false) := h.2
  cases hval : V 0 0 with
  | true =>
      have hs : V 0 0 = false := hSound 0 hval
      rw [hval] at hs
      cases hs
  | false =>
      have hc : Not (V 0 0 = false) := hComplete 0 hval
      exact hc hval

/-- Verdict for a whole-app manifest. `fullyProved` is available only when
every declared layer, action, and middleware entry is modeled. -/
inductive Verdict where
  | fullyProved
  | partialOrUnknown
  deriving Repr, BEq, DecidableEq

structure AppManifest where
  layers : List String
  modeledLayers : List String
  actions : List String
  modeledActions : List String
  middleware : List String
  modeledMiddleware : List String
  deriving Repr, BEq, DecidableEq

def listIncluded (required modeled : List String) : Bool :=
  required.all (fun item => modeled.contains item)

def hasUnmodeledLayer (m : AppManifest) : Bool :=
  !(listIncluded m.layers m.modeledLayers) ||
  !(listIncluded m.actions m.modeledActions) ||
  !(listIncluded m.middleware m.modeledMiddleware)

def appVerdict (m : AppManifest) : Verdict :=
  if hasUnmodeledLayer m then Verdict.partialOrUnknown else Verdict.fullyProved

/-- Theorem 6 (Partial coverage never claims full-app proved):
whenever a manifest has any unmodeled layer, action, or middleware entry,
`appVerdict` returns `.partialOrUnknown` and never `.fullyProved`. -/
theorem partial_coverage_never_claims_full_app_proved
    (m : AppManifest) (h : hasUnmodeledLayer m = true) :
    appVerdict m = Verdict.partialOrUnknown /\
    Not (appVerdict m = Verdict.fullyProved) := by
  unfold appVerdict
  rw [ite_eq_left h]
  constructor
  case left =>
    rfl
  case right =>
    intro hEq
    cases hEq

end CapRailsAppVerify
