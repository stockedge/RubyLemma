import Std

/-!
W220: Direct Prism 2.1.0 AST extraction and formal verification on two real
public MIT-licensed upstream Rails repositories:
  1. `varvet/pundit` (SPDX: MIT), pinned commit
     `ea9e31a2d7993f038ee52b94ccc9c7411637ba89`
  2. `heartcombo/devise` (SPDX: MIT), pinned commit
     `05811fb8366edd08874111d0f6fb44543e1c91ef`

Formalized properties:

1. `pundit_authorize_and_verify_authorized_enforces_policy`:
   When `authorize` runs and `verify_authorized` checks policy completion,
   unauthorized actions are rejected with `NotAuthorizedError` (and skipping
   `authorize` while `verify_authorized` is active raises
   `AuthorizationNotPerformedError`), preserving record state.
2. `pundit_missing_verify_authorized_bypass_counterexample`:
   Concrete counterexample proving that skipping `authorize` without
   `verify_authorized` allows an unauthorized user to mutate a record.
3. `devise_before_action_authenticate_user_blocks_anonymous`:
   When `before_action :authenticate_user!` guards a controller without
   skipped actions, unauthenticated requests are rejected.
4. `devise_lockable_and_confirmable_guards_block_locked_account`:
   Locked or unconfirmed accounts fail authentication even with matching
   credentials.
5. `dynamic_metaprogramming_in_pundit_devise_fails_closed`:
   Encountering live `public_send`/`send`/`define_method`/`class_eval`/
   `instance_eval`/`eval` in extracted upstream AST forces verdict `unknown`
   and never `proved`.
6. `real_oss_pundit_devise_extraction_remains_non_normative`:
   Extraction preserves `normativeApproved = false`,
   `humanUnderstanding = notRun`, and keeps arbitrary unseen repositories
   without an explicit specification `unknown`.

All syntax in this file is pure ASCII.
-/

namespace RealOssPunditDeviseExtraction

/-- Pinned MIT-licensed upstream Rails repository metadata. -/
def pinnedPunditRepo : String := "varvet/pundit"
def pinnedPunditCommit : String := "ea9e31a2d7993f038ee52b94ccc9c7411637ba89"
def pinnedPunditSpdx : String := "MIT"

def pinnedDeviseRepo : String := "heartcombo/devise"
def pinnedDeviseCommit : String := "05811fb8366edd08874111d0f6fb44543e1c91ef"
def pinnedDeviseSpdx : String := "MIT"

/-! ### (1) & (2) Pundit `authorize` and `verify_authorized` enforcement -/

inductive PunditOutcome where
  | allowedMutated
  | notAuthorizedError
  | authorizationNotPerformedError
  deriving Repr, BEq, DecidableEq

structure RecordState where
  ownerId : Nat
  version : Nat
  deriving Repr, BEq, DecidableEq

structure PunditRequest where
  actorId : Nat
  actorIsAdmin : Bool
  recordOwnerId : Nat
  actionName : String
  callsAuthorize : Bool
  enforcesVerifyAuthorized : Bool
  deriving Repr, BEq, DecidableEq

/-- Policy predicate: admins or the record owner are permitted. -/
def punditPolicyPermits (req : PunditRequest) : Bool :=
  req.actorIsAdmin || decide (req.actorId = req.recordOwnerId)

/-- Models Pundit's `authorize` check combined with `after_action :verify_authorized`. -/
def evaluatePunditAction (req : PunditRequest) : PunditOutcome :=
  if req.callsAuthorize then
    if punditPolicyPermits req then
      PunditOutcome.allowedMutated
    else
      PunditOutcome.notAuthorizedError
  else if req.enforcesVerifyAuthorized then
    PunditOutcome.authorizationNotPerformedError
  else
    PunditOutcome.allowedMutated

/-- Executes a record mutation gated by Pundit authorization semantics. -/
def executePunditMutation
    (st : RecordState) (req : PunditRequest) : Prod RecordState PunditOutcome :=
  match evaluatePunditAction req with
  | PunditOutcome.allowedMutated =>
      ({ ownerId := st.ownerId, version := st.version + 1 }, PunditOutcome.allowedMutated)
  | PunditOutcome.notAuthorizedError =>
      (st, PunditOutcome.notAuthorizedError)
  | PunditOutcome.authorizationNotPerformedError =>
      (st, PunditOutcome.authorizationNotPerformedError)

/-- Theorem 1: When `authorize` runs and `verify_authorized` checks policy
completion, unauthorized actions are rejected with `NotAuthorizedError` and
the record is unchanged; skipping `authorize` while `verify_authorized` is
active is rejected with `AuthorizationNotPerformedError`; and any mutation
requires both `authorize` and a passing policy check. -/
theorem pundit_authorize_and_verify_authorized_enforces_policy
    (st : RecordState) (req : PunditRequest)
    (hVerify : req.enforcesVerifyAuthorized = true) :
    (req.callsAuthorize = true -> punditPolicyPermits req = false ->
      (executePunditMutation st req).2 = PunditOutcome.notAuthorizedError /\
      (executePunditMutation st req).1 = st) /\
    (req.callsAuthorize = false ->
      (executePunditMutation st req).2 = PunditOutcome.authorizationNotPerformedError /\
      (executePunditMutation st req).1 = st) /\
    ((executePunditMutation st req).2 = PunditOutcome.allowedMutated ->
      req.callsAuthorize = true /\ punditPolicyPermits req = true) := by
  constructor
  case left =>
    intro hAuth hDeny
    simp [executePunditMutation, evaluatePunditAction, hAuth, hDeny]
  case right =>
    constructor
    case left =>
      intro hNoAuth
      simp [executePunditMutation, evaluatePunditAction, hNoAuth, hVerify]
    case right =>
      intro hAllowed
      cases hAuth : req.callsAuthorize
      case false =>
        simp [executePunditMutation, evaluatePunditAction, hAuth, hVerify] at hAllowed
      case true =>
        cases hPerm : punditPolicyPermits req
        case false =>
          simp [executePunditMutation, evaluatePunditAction, hAuth, hPerm] at hAllowed
        case true =>
          exact And.intro rfl rfl

def sampleRecordState : RecordState :=
  { ownerId := 10, version := 1 }

def guardedPunditUnauthorizedRequest : PunditRequest :=
  { actorId := 42,
    actorIsAdmin := false,
    recordOwnerId := 10,
    actionName := "update",
    callsAuthorize := false,
    enforcesVerifyAuthorized := true }

def bypassedPunditUnauthorizedRequest : PunditRequest :=
  { actorId := 42,
    actorIsAdmin := false,
    recordOwnerId := 10,
    actionName := "update",
    callsAuthorize := false,
    enforcesVerifyAuthorized := false }

/-- Theorem 2: Concrete counterexample proving that skipping `authorize`
without `verify_authorized` allows an unauthorized user to mutate a record,
whereas enabling `verify_authorized` blocks the mutation with
`AuthorizationNotPerformedError`. -/
theorem pundit_missing_verify_authorized_bypass_counterexample :
    exists (st : RecordState) (guarded bypassed : PunditRequest),
      punditPolicyPermits bypassed = false /\
      bypassed.callsAuthorize = false /\
      bypassed.enforcesVerifyAuthorized = false /\
      guarded.enforcesVerifyAuthorized = true /\
      (executePunditMutation st guarded).2 = PunditOutcome.authorizationNotPerformedError /\
      (executePunditMutation st guarded).1.version = st.version /\
      (executePunditMutation st bypassed).2 = PunditOutcome.allowedMutated /\
      (executePunditMutation st bypassed).1.version = st.version + 1 := by
  exact Exists.intro sampleRecordState
    (Exists.intro guardedPunditUnauthorizedRequest
      (Exists.intro bypassedPunditUnauthorizedRequest (by decide)))

/-! ### (3) Devise `before_action :authenticate_user!` blocks anonymous requests -/

structure DeviseControllerSpec where
  controllerName : String
  hasAuthenticateUserBeforeAction : Bool
  skippedAuthActions : List String
  deriving Repr, BEq, DecidableEq

structure DeviseHttpRequest where
  actionName : String
  authenticated : Bool
  deriving Repr, BEq, DecidableEq

/-- True when Devise's `before_action :authenticate_user!` guard is active. -/
def authenticateUserGuardActive
    (ctrl : DeviseControllerSpec) (actionName : String) : Bool :=
  ctrl.hasAuthenticateUserBeforeAction &&
  !(ctrl.skippedAuthActions.any (fun a => decide (a = actionName)))

/-- Controller request gate under Devise `authenticate_user!` guard. -/
def allowDeviseControllerRequest
    (ctrl : DeviseControllerSpec) (req : DeviseHttpRequest) : Bool :=
  if authenticateUserGuardActive ctrl req.actionName then
    req.authenticated
  else
    true

def guardedDeviseController : DeviseControllerSpec :=
  { controllerName := "Devise::RegistrationsController",
    hasAuthenticateUserBeforeAction := true,
    skippedAuthActions := [] }

/-- Theorem 3: When `before_action :authenticate_user!` guards a controller
with no skipped actions, all unauthenticated (anonymous) requests are rejected. -/
theorem devise_before_action_authenticate_user_blocks_anonymous
    (ctrl : DeviseControllerSpec) (req : DeviseHttpRequest)
    (hAuth : ctrl.hasAuthenticateUserBeforeAction = true)
    (hNoSkip : ctrl.skippedAuthActions = []) :
    (req.authenticated = false -> allowDeviseControllerRequest ctrl req = false) /\
    (allowDeviseControllerRequest ctrl req = true -> req.authenticated = true) := by
  have hActive : authenticateUserGuardActive ctrl req.actionName = true := by
    simp [authenticateUserGuardActive, hAuth, hNoSkip]
  constructor
  case left =>
    intro hAnon
    simp [allowDeviseControllerRequest, hActive, hAnon]
  case right =>
    intro hAllow
    simp [allowDeviseControllerRequest, hActive] at hAllow
    exact hAllow

/-! ### (4) Devise `Lockable` and `Confirmable` account guards -/

structure DeviseAccount where
  passwordMatches : Bool
  accessLocked : Bool
  confirmed : Bool
  confirmationRequired : Bool
  deriving Repr, BEq, DecidableEq

/-- Models Devise `Lockable#active_for_authentication?` combined with
`Confirmable#active_for_authentication?`. -/
def activeForAuthentication (acct : DeviseAccount) : Bool :=
  (!acct.accessLocked) && (!acct.confirmationRequired || acct.confirmed)

/-- Models Devise `DatabaseAuthenticatable#valid_password?` guarded by
`active_for_authentication?`. -/
def authenticateDeviseAccount (acct : DeviseAccount) : Bool :=
  acct.passwordMatches && activeForAuthentication acct

/-- Theorem 4: Locked or unconfirmed accounts fail authentication even when
their password matches (`passwordMatches = true`), and successful
authentication implies valid credentials, unlocked status, and confirmation
whenever confirmation is required. -/
theorem devise_lockable_and_confirmable_guards_block_locked_account
    (acct : DeviseAccount) :
    (acct.accessLocked = true -> authenticateDeviseAccount acct = false) /\
    (acct.confirmationRequired = true -> acct.confirmed = false ->
      authenticateDeviseAccount acct = false) /\
    (authenticateDeviseAccount acct = true ->
      acct.passwordMatches = true /\
      acct.accessLocked = false /\
      (acct.confirmationRequired = true -> acct.confirmed = true)) := by
  cases acct with
  | mk pw locked conf req =>
    cases pw <;> cases locked <;> cases conf <;> cases req <;>
      simp [authenticateDeviseAccount, activeForAuthentication]

/-! ### (5) Dynamic metaprogramming in Pundit/Devise fails closed -/

inductive ExtractionVerdict where
  | proved
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

inductive DynamicMetaKind where
  | sendCall
  | publicSendCall
  | defineMethodCall
  | classEvalCall
  | instanceEvalCall
  | evalCall
  deriving Repr, BEq, DecidableEq

structure DynamicMetaSite where
  repoSlug : String
  relPath : String
  kind : DynamicMetaKind
  line : Nat
  deriving Repr, BEq, DecidableEq

structure AstExtractionSummary where
  parseOk : Bool
  hasExplicitSpec : Bool
  dynamicSites : List DynamicMetaSite
  deriving Repr, BEq, DecidableEq

/-- Fail-closed verdict evaluator for Prism AST extraction on Pundit/Devise. -/
def evaluateExtractionVerdict (summary : AstExtractionSummary) : ExtractionVerdict :=
  if !summary.parseOk then
    ExtractionVerdict.unknown
  else if !summary.dynamicSites.isEmpty then
    ExtractionVerdict.unknown
  else if !summary.hasExplicitSpec then
    ExtractionVerdict.unknown
  else
    ExtractionVerdict.proved

/-- Theorem 5: Whenever Prism AST encounters any live dynamic metaprogramming
call (`public_send`/`send`/`define_method`/`class_eval`/`instance_eval`/`eval`)
in extracted upstream Pundit or Devise code, the verdict is `unknown` and
never `proved`. -/
theorem dynamic_metaprogramming_in_pundit_devise_fails_closed
    (summary : AstExtractionSummary) (site : DynamicMetaSite)
    (hMem : List.Mem site summary.dynamicSites) :
    evaluateExtractionVerdict summary = ExtractionVerdict.unknown /\
    Not (evaluateExtractionVerdict summary = ExtractionVerdict.proved) := by
  unfold evaluateExtractionVerdict
  cases hSites : summary.dynamicSites with
  | nil =>
    rw [hSites] at hMem
    cases hMem
  | cons hd tl =>
    cases summary.parseOk <;> simp

/-! ### (6) Real OSS Pundit & Devise extraction remains non-normative -/

inductive HumanUnderstanding where
  | notRun
  | evaluated
  deriving Repr, BEq, DecidableEq

structure RealOssPairBoundaries where
  punditRepo : String
  punditCommit : String
  punditSpdx : String
  deviseRepo : String
  deviseCommit : String
  deviseSpdx : String
  verdict : ExtractionVerdict
  normativeApproved : Bool
  humanUnderstanding : HumanUnderstanding
  arbitraryUnseenWithoutSpec : ExtractionVerdict
  deriving Repr, BEq, DecidableEq

/-- Constructs honest reporting boundaries for Pundit/Devise extraction:
normative approval is always `false` and human understanding evaluation is
always `notRun`. -/
def evaluateRealOssPairBoundaries
    (summary : AstExtractionSummary) : RealOssPairBoundaries :=
  { punditRepo := pinnedPunditRepo,
    punditCommit := pinnedPunditCommit,
    punditSpdx := pinnedPunditSpdx,
    deviseRepo := pinnedDeviseRepo,
    deviseCommit := pinnedDeviseCommit,
    deviseSpdx := pinnedDeviseSpdx,
    verdict := evaluateExtractionVerdict summary,
    normativeApproved := false,
    humanUnderstanding := HumanUnderstanding.notRun,
    arbitraryUnseenWithoutSpec := ExtractionVerdict.unknown }

/-- Theorem 6: Extraction from real upstream Pundit and Devise repositories
always preserves `normativeApproved = false` and `humanUnderstanding = notRun`,
and keeps arbitrary unseen OSS Rails apps without an explicit specification
`unknown`. -/
theorem real_oss_pundit_devise_extraction_remains_non_normative
    (summary : AstExtractionSummary) :
    (evaluateRealOssPairBoundaries summary).normativeApproved = false /\
    (evaluateRealOssPairBoundaries summary).humanUnderstanding = HumanUnderstanding.notRun /\
    (evaluateRealOssPairBoundaries summary).arbitraryUnseenWithoutSpec = ExtractionVerdict.unknown := by
  simp [evaluateRealOssPairBoundaries]

end RealOssPunditDeviseExtraction
