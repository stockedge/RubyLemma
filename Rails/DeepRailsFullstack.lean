import Std

/-!
W191: Fixed Rails 8 application 7-layer Assume-Guarantee full-stack verification.

The modeled fixed application is an order-creation endpoint composed of seven
explicit layers:

  Layer 1: Routing (allowed HTTP method + path maps to an action)
  Layer 2: Auth and CSRF middleware (authenticated principal + valid CSRF token)
  Layer 3: StrongParameters (privileged fields stripped unless permitted)
  Layer 4: Controller authorization policy (tenant isolation + amount bounds)
  Layer 5: ActiveRecord validations and callbacks (non-negative amount +
           valid state transition)
  Layer 6: SQLite WAL database constraints and BEFORE INSERT trigger
           (defense-in-depth non-negative balance even on raw SQL bypass)
  Layer 7: Transactional outbox + idempotent async job consumer
           (at-most-once side effect per persisted order ID)

All syntax in this file is pure ASCII. The development is constructive and
uses only standard kernel primitives.
-/

namespace DeepRailsFullstack

/-- HTTP methods recognized by the fixed router. -/
inductive HttpMethod where
  | post
  | get
  | other
  deriving Repr, BEq, DecidableEq

/-- Paths recognized by the fixed router. -/
inductive RoutePath where
  | orders
  | other
  deriving Repr, BEq, DecidableEq

/-- Actions routed by the fixed Rails application. -/
inductive Action where
  | createOrder
  | grantAdmin
  | unknown
  deriving Repr, BEq, DecidableEq

/-- Order state used for the ActiveRecord state-transition validation. -/
inductive OrderState where
  | draft
  | confirmed
  | cancelled
  | other
  deriving Repr, BEq, DecidableEq

/-- Attributes of an incoming or sanitized request. -/
structure Request where
  httpMethod : HttpMethod
  path : RoutePath
  action : Action
  authenticated : Bool
  authorized : Bool
  csrfValid : Bool
  admin : Bool
  role : Bool
  approvedBy : Bool
  amount : Int
  key : Nat
  actorTenant : Nat
  recordTenant : Nat
  currentState : OrderState
  nextState : OrderState
  deriving Repr, BEq, DecidableEq

/-- Per-layer configuration of the fixed seven-layer pipeline. -/
structure AppConfig where
  layer1RoutingEnabled : Bool
  layer2AuthCsrfEnabled : Bool
  layer3StrongParamsEnabled : Bool
  layer4PolicyEnabled : Bool
  layer5ModelEnabled : Bool
  layer6DbEnabled : Bool
  layer7OutboxEnabled : Bool
  permitList : List String
  maxAmount : Int
  deriving Repr, BEq, DecidableEq

/-- Declared application contract (explicit spec invariants). -/
structure Contract where
  maxAmount : Int
  permittedParams : List String
  allowedFromState : OrderState
  allowedToState : OrderState
  deriving Repr, BEq, DecidableEq

/-- Database state: primary/unique order keys already present. -/
structure DbState where
  usedKeys : List Nat
  deriving Repr, BEq, DecidableEq

/-- Transactional outbox event persisted with the order. -/
structure OutboxEvent where
  orderKey : Nat
  deriving Repr, BEq, DecidableEq

/-- Async job consumer state: processed order keys and applied effect count. -/
structure ConsumerState where
  processedKeys : List Nat
  effects : Nat
  deriving Repr, BEq, DecidableEq

/-- Verdict of the fixed-app verification gate. -/
inductive FullstackVerdict where
  | verified
  | unknown
  deriving Repr, BEq, DecidableEq

/-- Explicit gate: an arbitrary unseen app without explicit spec or closed
    codebase fails closed as `unknown`. -/
def gateVerdict (hasExplicitSpec : Bool) (closedCodebase : Bool) :
    FullstackVerdict :=
  if hasExplicitSpec && closedCodebase then
    FullstackVerdict.verified
  else
    FullstackVerdict.unknown

/-! ### Layer 1: Routing -/

/-- Layer 1: allowed HTTP method + path routes to `createOrder`. -/
def routerPass (enabled : Bool) (r : Request) : Bool :=
  (!enabled) ||
    (decide (r.httpMethod = HttpMethod.post) &&
      decide (r.path = RoutePath.orders) &&
      decide (r.action = Action.createOrder))

theorem routerPass_true_spec (r : Request)
    (h : routerPass true r = true) :
    r.httpMethod = HttpMethod.post /\
    r.path = RoutePath.orders /\
    r.action = Action.createOrder := by
  unfold routerPass at h
  simp at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

/-! ### Layer 2: Auth and CSRF middleware -/

/-- Layer 2: authenticated principal and valid CSRF token for writes. -/
def authCsrfPass (enabled : Bool) (r : Request) : Bool :=
  (!enabled) || (r.authenticated && r.authorized && r.csrfValid)

theorem authCsrfPass_true_spec (r : Request)
    (h : authCsrfPass true r = true) :
    r.authenticated = true /\
    r.authorized = true /\
    r.csrfValid = true := by
  unfold authCsrfPass at h
  simp at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

/-! ### Layer 3: StrongParameters -/

def hasPermit (permitList : List String) (paramName : String) : Bool :=
  permitList.contains paramName

/-- Layer 3: whitelist permitted attributes and strip privileged fields. -/
def strongParams (enabled : Bool) (permitList : List String)
    (r : Request) : Request :=
  if enabled then
    { r with admin := r.admin && hasPermit permitList "admin",
             role := r.role && hasPermit permitList "role",
             approvedBy := r.approvedBy && hasPermit permitList "approved_by" }
  else
    r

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

theorem strongParams_approvedBy_false (permitList : List String) (r : Request)
    (h : permitList.contains "approved_by" = false) :
    (strongParams true permitList r).approvedBy = false := by
  unfold strongParams hasPermit
  rw [h]
  simp

/-! ### Layer 4: Controller authorization policy -/

/-- Layer 4: tenant isolation and amount bounds. -/
def controllerPolicyPass (enabled : Bool) (limit : Int)
    (r : Request) : Bool :=
  (!enabled) ||
    (decide (r.actorTenant = r.recordTenant) &&
      decide (0 <= r.amount /\ r.amount <= limit))

theorem controllerPolicyPass_true_spec (limit : Int) (r : Request)
    (h : controllerPolicyPass true limit r = true) :
    r.actorTenant = r.recordTenant /\
    0 <= r.amount /\ r.amount <= limit := by
  unfold controllerPolicyPass at h
  simp at h
  exact And.intro h.1 h.2

/-! ### Layer 5: ActiveRecord model validations and callbacks -/

/-- Valid order state transition declared by the model callback. -/
def validTransition (fromState toState : OrderState) : Bool :=
  decide (fromState = OrderState.draft) &&
    decide (toState = OrderState.confirmed)

/-- Layer 5: non-negative amount and valid state transition. -/
def modelValidPass (enabled : Bool) (r : Request) : Bool :=
  (!enabled) ||
    (decide (0 <= r.amount) && validTransition r.currentState r.nextState)

theorem modelValidPass_true_spec (r : Request)
    (h : modelValidPass true r = true) :
    0 <= r.amount /\
    r.currentState = OrderState.draft /\
    r.nextState = OrderState.confirmed := by
  unfold modelValidPass validTransition at h
  simp at h
  exact And.intro h.1 (And.intro h.2.1 h.2.2)

/-! ### Layer 6: SQLite WAL constraints and BEFORE INSERT trigger -/

/-- SQLite BEFORE INSERT trigger guard: rejects negative balance/amount. -/
def triggerAllows (amount : Int) : Bool :=
  decide (0 <= amount)

/-- SQLite unique constraint guard on the order request key. -/
def uniqueKey (db : DbState) (key : Nat) : Bool :=
  !(db.usedKeys.contains key)

/-- Layer 6: database constraints and trigger defense-in-depth. -/
def dbLayerPass (enabled : Bool) (db : DbState) (r : Request) : Bool :=
  (!enabled) || (triggerAllows r.amount && uniqueKey db r.key)

theorem dbLayerPass_true_spec (db : DbState) (r : Request)
    (h : dbLayerPass true db r = true) :
    0 <= r.amount /\ uniqueKey db r.key = true := by
  unfold dbLayerPass triggerAllows at h
  simp at h
  exact h

/-- Raw SQL path: bypasses ActiveRecord layers and only reaches Layer 6. -/
def rawSqlInsert (cfg : AppConfig) (db : DbState) (r : Request) :
    Option Request :=
  if dbLayerPass cfg.layer6DbEnabled db r then
    some r
  else
    none

theorem raw_sql_insert_preserves_nonnegative
    (cfg : AppConfig) (db : DbState) (r acc : Request)
    (hDbEnabled : cfg.layer6DbEnabled = true)
    (hRun : rawSqlInsert cfg db r = some acc) :
    0 <= acc.amount := by
  unfold rawSqlInsert at hRun
  rw [hDbEnabled] at hRun
  by_cases hPass : dbLayerPass true db r = true
  case pos =>
    rw [ite_eq_left hPass] at hRun
    cases hRun
    exact (dbLayerPass_true_spec db r hPass).1
  case neg =>
    rw [ite_eq_right hPass] at hRun
    cases hRun

/-! ### Layer 7: Transactional outbox and idempotent async consumer -/

/-- Build the persisted outbox event for an order key. -/
def outboxEventFor (r : Request) : OutboxEvent :=
  { orderKey := r.key }

/-- Bool membership on persisted order keys (pure ASCII). -/
def containsNat : List Nat -> Nat -> Bool
  | [], _ => false
  | key :: rest, wanted => (key == wanted) || containsNat rest wanted

/-- Idempotent consumer: deduplicates on the persisted order key so the side
    effect is applied at most once. -/
def consume (s : ConsumerState) (ev : OutboxEvent) : ConsumerState :=
  if containsNat s.processedKeys ev.orderKey then
    s
  else
    { processedKeys := ev.orderKey :: s.processedKeys,
      effects := s.effects + 1 }

/-- Layer 7 dispatch: transactional outbox delivery to the async consumer. -/
def dispatchOutbox (enabled : Bool) (s : ConsumerState)
    (r : Request) : ConsumerState :=
  if enabled then
    consume s (outboxEventFor r)
  else
    s

theorem consume_idempotent (s : ConsumerState) (ev : OutboxEvent) :
    consume (consume s ev) ev = consume s ev := by
  unfold consume
  by_cases h : containsNat s.processedKeys ev.orderKey = true
  case pos =>
    rw [ite_eq_left h]
    rw [ite_eq_left h]
  case neg =>
    rw [ite_eq_right h]
    have hCons : containsNat (ev.orderKey :: s.processedKeys)
        ev.orderKey = true := by
      unfold containsNat
      simp
    rw [ite_eq_left hCons]

theorem consume_effects_at_most_once (s : ConsumerState) (ev : OutboxEvent)
    (hEmpty : s.effects = 0) :
    (consume s ev).effects <= 1 := by
  unfold consume
  by_cases h : containsNat s.processedKeys ev.orderKey = true
  case pos =>
    rw [ite_eq_left h]
    rw [hEmpty]
    decide
  case neg =>
    rw [ite_eq_right h]
    simp [hEmpty]

/-! ### Pipeline composition -/

/-- The full seven-layer pipeline:
    Routing -> Auth/CSRF -> StrongParams -> Controller Policy ->
    ActiveRecord Validations -> SQLite WAL Constraints/Trigger -> Outbox. -/
def runPipeline (cfg : AppConfig) (_contract : Contract) (db : DbState)
    (consumer0 : ConsumerState) (r : Request) :
    Option (Prod Request ConsumerState) :=
  if routerPass cfg.layer1RoutingEnabled r then
    if authCsrfPass cfg.layer2AuthCsrfEnabled r then
      if controllerPolicyPass cfg.layer4PolicyEnabled cfg.maxAmount
          (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) then
        if modelValidPass cfg.layer5ModelEnabled
            (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) then
          if dbLayerPass cfg.layer6DbEnabled db
              (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) then
            some (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r,
              dispatchOutbox cfg.layer7OutboxEnabled consumer0
                (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r))
          else
            none
        else
          none
      else
        none
    else
      none
  else
    none

theorem runPipeline_some_spec (cfg : AppConfig) (contract : Contract)
    (db : DbState) (consumer0 : ConsumerState) (r : Request)
    (accepted : Request) (consumerAfter : ConsumerState)
    (h : runPipeline cfg contract db consumer0 r =
      some (accepted, consumerAfter)) :
    routerPass cfg.layer1RoutingEnabled r = true /\
    authCsrfPass cfg.layer2AuthCsrfEnabled r = true /\
    accepted = strongParams cfg.layer3StrongParamsEnabled cfg.permitList r /\
    controllerPolicyPass cfg.layer4PolicyEnabled cfg.maxAmount
      (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true /\
    modelValidPass cfg.layer5ModelEnabled
      (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true /\
    dbLayerPass cfg.layer6DbEnabled db
      (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true /\
    consumerAfter = dispatchOutbox cfg.layer7OutboxEnabled consumer0
      (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) := by
  unfold runPipeline at h
  by_cases hRouter : routerPass cfg.layer1RoutingEnabled r = true
  case pos =>
    rw [ite_eq_left hRouter] at h
    by_cases hAuth : authCsrfPass cfg.layer2AuthCsrfEnabled r = true
    case pos =>
      rw [ite_eq_left hAuth] at h
      by_cases hPolicy : controllerPolicyPass cfg.layer4PolicyEnabled cfg.maxAmount
          (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true
      case pos =>
        rw [ite_eq_left hPolicy] at h
        by_cases hModel : modelValidPass cfg.layer5ModelEnabled
            (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true
        case pos =>
          rw [ite_eq_left hModel] at h
          by_cases hDb : dbLayerPass cfg.layer6DbEnabled db
              (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true
          case pos =>
            rw [ite_eq_left hDb] at h
            cases h
            exact And.intro hRouter
              (And.intro hAuth
                (And.intro rfl
                  (And.intro hPolicy
                    (And.intro hModel
                      (And.intro hDb rfl)))))
          case neg =>
            rw [ite_eq_right hDb] at h
            cases h
        case neg =>
          rw [ite_eq_right hModel] at h
          cases h
      case neg =>
        rw [ite_eq_right hPolicy] at h
        cases h
    case neg =>
      rw [ite_eq_right hAuth] at h
      cases h
  case neg =>
    rw [ite_eq_right hRouter] at h
    cases h

/-- Per-layer Assume-Guarantee contracts for the fixed Rails 8 application. -/
def Layer1Contract (cfg : AppConfig) : Prop :=
  cfg.layer1RoutingEnabled = true

def Layer2Contract (cfg : AppConfig) : Prop :=
  cfg.layer2AuthCsrfEnabled = true

def Layer3Contract (cfg : AppConfig) : Prop :=
  cfg.layer3StrongParamsEnabled = true /\
  cfg.permitList.contains "admin" = false /\
  cfg.permitList.contains "role" = false /\
  cfg.permitList.contains "approved_by" = false

def Layer4Contract (cfg : AppConfig) (contract : Contract) : Prop :=
  cfg.layer4PolicyEnabled = true /\
  cfg.maxAmount <= contract.maxAmount

def Layer5Contract (cfg : AppConfig) : Prop :=
  cfg.layer5ModelEnabled = true

def Layer6Contract (cfg : AppConfig) : Prop :=
  cfg.layer6DbEnabled = true

def Layer7Contract (cfg : AppConfig) (consumer0 : ConsumerState) : Prop :=
  cfg.layer7OutboxEnabled = true /\
  consumer0.effects = 0

/-- Assume-Guarantee contract of the seven-layer composition. -/
def AssumeGuaranteeContract (cfg : AppConfig) (contract : Contract)
    (consumer0 : ConsumerState) : Prop :=
  Layer1Contract cfg /\
  Layer2Contract cfg /\
  Layer3Contract cfg /\
  Layer4Contract cfg contract /\
  Layer5Contract cfg /\
  Layer6Contract cfg /\
  Layer7Contract cfg consumer0

/-- Global application invariant preserved by the seven-layer pipeline. -/
def GlobalSafety (contract : Contract) (accepted : Request)
    (consumer : ConsumerState) : Prop :=
  accepted.httpMethod = HttpMethod.post /\
  accepted.path = RoutePath.orders /\
  accepted.action = Action.createOrder /\
  accepted.authenticated = true /\
  accepted.authorized = true /\
  accepted.csrfValid = true /\
  accepted.admin = false /\
  accepted.role = false /\
  accepted.approvedBy = false /\
  0 <= accepted.amount /\
  accepted.amount <= contract.maxAmount /\
  accepted.actorTenant = accepted.recordTenant /\
  accepted.currentState = OrderState.draft /\
  accepted.nextState = OrderState.confirmed /\
  consumer.effects <= 1

/-- Theorem 1 (7-layer Assume-Guarantee end-to-end safety):
    if all seven layers satisfy their local Assume-Guarantee contracts and the
    explicit spec/closed-codebase gate is true, every request accepted by the
    pipeline preserves the global invariant: no unauthorized write, no
    privilege escalation, no negative DB balance, and at-most-once outbox
    job effect. -/
theorem seven_layer_assume_guarantee_end_to_end_safe
    (cfg : AppConfig) (contract : Contract) (db : DbState)
    (consumer0 : ConsumerState) (r : Request)
    (accepted : Request) (consumerAfter : ConsumerState)
    (hasExplicitSpec closedCodebase : Bool)
    (hGate : hasExplicitSpec = true /\ closedCodebase = true)
    (hContract : AssumeGuaranteeContract cfg contract consumer0)
    (hAccepted : runPipeline cfg contract db consumer0 r =
      some (accepted, consumerAfter)) :
    gateVerdict hasExplicitSpec closedCodebase = FullstackVerdict.verified /\
    GlobalSafety contract accepted consumerAfter := by
  have hLayer1 : cfg.layer1RoutingEnabled = true := hContract.1
  have hLayer2 : cfg.layer2AuthCsrfEnabled = true := hContract.2.1
  have hLayer3Contract : Layer3Contract cfg := hContract.2.2.1
  have hLayer3 : cfg.layer3StrongParamsEnabled = true := hLayer3Contract.1
  have hAdminPermit : cfg.permitList.contains "admin" = false :=
    hLayer3Contract.2.1
  have hRolePermit : cfg.permitList.contains "role" = false :=
    hLayer3Contract.2.2.1
  have hApprovedPermit : cfg.permitList.contains "approved_by" = false :=
    hLayer3Contract.2.2.2
  have hLayer4Contract : Layer4Contract cfg contract :=
    hContract.2.2.2.1
  have hLayer4 : cfg.layer4PolicyEnabled = true := hLayer4Contract.1
  have hMaxLe : cfg.maxAmount <= contract.maxAmount := hLayer4Contract.2
  have hLayer5 : cfg.layer5ModelEnabled = true := hContract.2.2.2.2.1
  have hLayer6 : cfg.layer6DbEnabled = true := hContract.2.2.2.2.2.1
  have hLayer7Contract : Layer7Contract cfg consumer0 :=
    hContract.2.2.2.2.2.2
  have hLayer7 : cfg.layer7OutboxEnabled = true := hLayer7Contract.1
  have hConsumerEmpty : consumer0.effects = 0 := hLayer7Contract.2
  have hSpec := runPipeline_some_spec cfg contract db consumer0 r
    accepted consumerAfter hAccepted
  have hRouterPass : routerPass cfg.layer1RoutingEnabled r = true := hSpec.1
  have hAuthPass : authCsrfPass cfg.layer2AuthCsrfEnabled r = true :=
    hSpec.2.1
  have hAccEq : accepted =
      strongParams cfg.layer3StrongParamsEnabled cfg.permitList r :=
    hSpec.2.2.1
  have hPolicyPass : controllerPolicyPass cfg.layer4PolicyEnabled
      cfg.maxAmount
      (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true :=
    hSpec.2.2.2.1
  have hModelPass : modelValidPass cfg.layer5ModelEnabled
      (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true :=
    hSpec.2.2.2.2.1
  have hDbPass : dbLayerPass cfg.layer6DbEnabled db
      (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) = true :=
    hSpec.2.2.2.2.2.1
  have hConsumerEq : consumerAfter =
      dispatchOutbox cfg.layer7OutboxEnabled consumer0
        (strongParams cfg.layer3StrongParamsEnabled cfg.permitList r) :=
    hSpec.2.2.2.2.2.2
  rw [hLayer1] at hRouterPass
  rw [hLayer2] at hAuthPass
  rw [hLayer3] at hAccEq hPolicyPass hModelPass hDbPass hConsumerEq
  have hRoute := routerPass_true_spec r hRouterPass
  have hAuth := authCsrfPass_true_spec r hAuthPass
  let hSan : Request := strongParams true cfg.permitList r
  have hAccSan : accepted = hSan := hAccEq
  rw [hLayer4] at hPolicyPass
  have hPolicy := controllerPolicyPass_true_spec cfg.maxAmount hSan
    hPolicyPass
  rw [hLayer5] at hModelPass
  have hModel := modelValidPass_true_spec hSan hModelPass
  rw [hLayer6] at hDbPass
  have hDbSpec := dbLayerPass_true_spec db hSan hDbPass
  rw [hLayer7] at hConsumerEq
  have hConsumerLe : consumerAfter.effects <= 1 := by
    rw [hConsumerEq]
    simpa [dispatchOutbox] using consume_effects_at_most_once consumer0
      (outboxEventFor hSan) hConsumerEmpty
  have hSanHTTP : hSan.httpMethod = r.httpMethod := by
    simp [hSan, strongParams]
  have hSanPath : hSan.path = r.path := by
    simp [hSan, strongParams]
  have hSanAction : hSan.action = r.action := by
    simp [hSan, strongParams]
  have hSanAuth : hSan.authenticated = r.authenticated := by
    simp [hSan, strongParams]
  have hSanAuthorized : hSan.authorized = r.authorized := by
    simp [hSan, strongParams]
  have hSanCsrf : hSan.csrfValid = r.csrfValid := by
    simp [hSan, strongParams]
  have hSanAdmin : hSan.admin = false :=
    strongParams_admin_false cfg.permitList r hAdminPermit
  have hSanRole : hSan.role = false :=
    strongParams_role_false cfg.permitList r hRolePermit
  have hSanApproved : hSan.approvedBy = false :=
    strongParams_approvedBy_false cfg.permitList r hApprovedPermit
  have hGateVerdict : gateVerdict hasExplicitSpec closedCodebase =
      FullstackVerdict.verified := by
    rw [gateVerdict, hGate.1, hGate.2]
    rfl
  have hF1 : hSan.httpMethod = HttpMethod.post := by
    rw [hSanHTTP]
    exact hRoute.1
  have hF2 : hSan.path = RoutePath.orders := by
    rw [hSanPath]
    exact hRoute.2.1
  have hF3 : hSan.action = Action.createOrder := by
    rw [hSanAction]
    exact hRoute.2.2
  have hF4 : hSan.authenticated = true := by
    rw [hSanAuth]
    exact hAuth.1
  have hF5 : hSan.authorized = true := by
    rw [hSanAuthorized]
    exact hAuth.2.1
  have hF6 : hSan.csrfValid = true := by
    rw [hSanCsrf]
    exact hAuth.2.2
  have hF9 : 0 <= hSan.amount := hModel.1
  have hF10 : hSan.amount <= contract.maxAmount :=
    Int.le_trans hPolicy.2.2 hMaxLe
  have hF11 : hSan.actorTenant = hSan.recordTenant := hPolicy.1
  have hF12 : hSan.currentState = OrderState.draft := hModel.2.1
  have hF13 : hSan.nextState = OrderState.confirmed := hModel.2.2
  refine And.intro hGateVerdict ?_
  rw [hAccSan]
  repeat (first | apply And.intro | assumption)

/-! ### Concrete baseline and counterexamples -/

def emptyDb : DbState := { usedKeys := [] }

def emptyConsumer : ConsumerState := { processedKeys := [], effects := 0 }

def safeContract : Contract :=
  { maxAmount := 1000,
    permittedParams := ["amount", "key"],
    allowedFromState := OrderState.draft,
    allowedToState := OrderState.confirmed }

def safeConfig : AppConfig :=
  { layer1RoutingEnabled := true,
    layer2AuthCsrfEnabled := true,
    layer3StrongParamsEnabled := true,
    layer4PolicyEnabled := true,
    layer5ModelEnabled := true,
    layer6DbEnabled := true,
    layer7OutboxEnabled := true,
    permitList := ["amount", "key"],
    maxAmount := 1000 }

/-- Theorem 2 (Missing CSRF/auth middleware counterexample):
    disabling Layer 2 lets an unauthenticated forged POST with an invalid CSRF
    token be accepted and violate the global safety invariant. -/
def bypassAuthConfig : AppConfig :=
  { safeConfig with layer2AuthCsrfEnabled := false }

def forgedRequest : Request :=
  { httpMethod := HttpMethod.post,
    path := RoutePath.orders,
    action := Action.createOrder,
    authenticated := false,
    authorized := false,
    csrfValid := false,
    admin := false,
    role := false,
    approvedBy := false,
    amount := 100,
    key := 2,
    actorTenant := 1,
    recordTenant := 1,
    currentState := OrderState.draft,
    nextState := OrderState.confirmed }

def forgedAccepted : Request := forgedRequest

def forgedConsumer : ConsumerState :=
  consume emptyConsumer (outboxEventFor forgedAccepted)

theorem missing_csrf_or_auth_bypass_counterexample :
    bypassAuthConfig.layer2AuthCsrfEnabled = false /\
    forgedRequest.authenticated = false /\
    forgedRequest.csrfValid = false /\
    runPipeline bypassAuthConfig safeContract emptyDb emptyConsumer
      forgedRequest = some (forgedAccepted, forgedConsumer) /\
    forgedAccepted.authenticated = false /\
    Not (GlobalSafety safeContract forgedAccepted forgedConsumer) := by
  have hRun : runPipeline bypassAuthConfig safeContract emptyDb emptyConsumer
      forgedRequest = some (forgedAccepted, forgedConsumer) := by decide
  have hNot : Not (GlobalSafety safeContract forgedAccepted forgedConsumer) := by
    intro hSafe
    have hAuthTrue : forgedAccepted.authenticated = true :=
      hSafe.2.2.2.1
    change false = true at hAuthTrue
    cases hAuthTrue
  exact And.intro rfl
    (And.intro rfl
      (And.intro rfl
        (And.intro hRun
          (And.intro rfl hNot))))

/-- Theorem 3 (Mass assignment privilege escalation counterexample):
    disabling Layer 3 lets injected `admin`/`role` fields persist and violate
    the privilege invariant. -/
def bypassStrongParamsConfig : AppConfig :=
  { safeConfig with layer3StrongParamsEnabled := false }

def escalatedRequest : Request :=
  { httpMethod := HttpMethod.post,
    path := RoutePath.orders,
    action := Action.createOrder,
    authenticated := true,
    authorized := true,
    csrfValid := true,
    admin := true,
    role := true,
    approvedBy := true,
    amount := 100,
    key := 3,
    actorTenant := 1,
    recordTenant := 1,
    currentState := OrderState.draft,
    nextState := OrderState.confirmed }

def escalatedAccepted : Request := escalatedRequest

def escalatedConsumer : ConsumerState :=
  consume emptyConsumer (outboxEventFor escalatedAccepted)

theorem mass_assignment_privilege_escalation_counterexample :
    bypassStrongParamsConfig.layer3StrongParamsEnabled = false /\
    escalatedRequest.admin = true /\
    escalatedRequest.role = true /\
    runPipeline bypassStrongParamsConfig safeContract emptyDb emptyConsumer
      escalatedRequest = some (escalatedAccepted, escalatedConsumer) /\
    escalatedAccepted.admin = true /\
    escalatedAccepted.role = true /\
    Not (GlobalSafety safeContract escalatedAccepted escalatedConsumer) := by
  have hRun : runPipeline bypassStrongParamsConfig safeContract emptyDb
      emptyConsumer escalatedRequest =
      some (escalatedAccepted, escalatedConsumer) := by decide
  have hNot : Not (GlobalSafety safeContract escalatedAccepted
      escalatedConsumer) := by
    intro hSafe
    have hAdminFalse : escalatedAccepted.admin = false :=
      hSafe.2.2.2.2.2.2.1
    change true = false at hAdminFalse
    cases hAdminFalse
  exact And.intro rfl
    (And.intro rfl
      (And.intro rfl
        (And.intro hRun
          (And.intro rfl
            (And.intro rfl hNot)))))

/-- Theorem 4 (DB trigger defense-in-depth):
    even when Layer 5 ActiveRecord validations are disabled/bypassed by raw
    SQL, Layer 6 SQLite WAL constraints and the BEFORE INSERT trigger reject
    negative balances and preserve the non-negative balance invariant. -/
def rawSqlBypassConfig : AppConfig :=
  { safeConfig with layer5ModelEnabled := false }

def negativeBalanceRequest : Request :=
  { httpMethod := HttpMethod.post,
    path := RoutePath.orders,
    action := Action.createOrder,
    authenticated := true,
    authorized := true,
    csrfValid := true,
    admin := false,
    role := false,
    approvedBy := false,
    amount := -50,
    key := 4,
    actorTenant := 1,
    recordTenant := 1,
    currentState := OrderState.draft,
    nextState := OrderState.confirmed }

theorem db_trigger_defense_in_depth_blocks_raw_sql_bypass :
    rawSqlBypassConfig.layer5ModelEnabled = false /\
    modelValidPass rawSqlBypassConfig.layer5ModelEnabled
      negativeBalanceRequest = true /\
    negativeBalanceRequest.amount = -50 /\
    rawSqlInsert rawSqlBypassConfig emptyDb negativeBalanceRequest = none /\
    Not (0 <= negativeBalanceRequest.amount) /\
    (forall (cfg : AppConfig) (db : DbState) (r acc : Request),
      cfg.layer6DbEnabled = true ->
      rawSqlInsert cfg db r = some acc ->
      0 <= acc.amount) := by
  have hModel : modelValidPass rawSqlBypassConfig.layer5ModelEnabled
      negativeBalanceRequest = true := by decide
  have hRaw : rawSqlInsert rawSqlBypassConfig emptyDb
      negativeBalanceRequest = none := by decide
  have hNeg : Not (0 <= negativeBalanceRequest.amount) := by decide
  refine And.intro rfl
    (And.intro hModel
      (And.intro rfl
        (And.intro hRaw
          (And.intro hNeg ?_))))
  intro cfg db r acc hDbEnabled hRun
  exact raw_sql_insert_preserves_nonnegative cfg db r acc hDbEnabled hRun

/-- Theorem 5 (Outbox idempotence under duplicate dispatch):
    dispatching the same persisted outbox job event twice produces the exact
    same consumer state and applies the side effect at most once (`effects` is
    exactly 1 from the clean initial consumer). -/
def sampleOutboxEvent : OutboxEvent := { orderKey := 5 }

theorem outbox_job_idempotent_under_duplicate_dispatch :
    (forall (s : ConsumerState) (ev : OutboxEvent),
      consume (consume s ev) ev = consume s ev) /\
    consume (consume emptyConsumer sampleOutboxEvent) sampleOutboxEvent =
      consume emptyConsumer sampleOutboxEvent /\
    (consume (consume emptyConsumer sampleOutboxEvent)
      sampleOutboxEvent).effects = 1 /\
    (consume emptyConsumer sampleOutboxEvent).effects = 1 := by
  have hGeneral : forall (s : ConsumerState) (ev : OutboxEvent),
      consume (consume s ev) ev = consume s ev := by
    intro s ev
    exact consume_idempotent s ev
  have hConcrete : consume (consume emptyConsumer sampleOutboxEvent)
      sampleOutboxEvent = consume emptyConsumer sampleOutboxEvent :=
    consume_idempotent emptyConsumer sampleOutboxEvent
  have hEffectsTwice : (consume (consume emptyConsumer sampleOutboxEvent)
      sampleOutboxEvent).effects = 1 := by decide
  have hEffectsOnce : (consume emptyConsumer sampleOutboxEvent).effects = 1 := by
    decide
  exact And.intro hGeneral
    (And.intro hConcrete (And.intro hEffectsTwice hEffectsOnce))

/-- Theorem 6 (Arbitrary unseen Rails app without spec fails closed):
    when `hasExplicitSpec = false` or `closedCodebase = false`, the verifier
    returns `FullstackVerdict.unknown` and never `verified`. -/
theorem arbitrary_unseen_rails_app_without_spec_fails_closed
    (hasExplicitSpec closedCodebase : Bool)
    (hMissing : hasExplicitSpec = false \/ closedCodebase = false) :
    gateVerdict hasExplicitSpec closedCodebase = FullstackVerdict.unknown /\
    Not (gateVerdict hasExplicitSpec closedCodebase =
      FullstackVerdict.verified) := by
  cases hMissing with
  | inl hSpec =>
      rw [gateVerdict, hSpec]
      simp
  | inr hClosed =>
      rw [gateVerdict, hClosed]
      simp

end DeepRailsFullstack
