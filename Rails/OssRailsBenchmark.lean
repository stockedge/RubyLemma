import Std

/-!
W208: Cleanroom OSS-architecture Rails 8 policy extraction and ActiveRecord
replay benchmark.

Formalized cleanroom domains (MIT-compatible, independent implementations):

* Discourse-pattern `TrustLevelPolicy`: monotonic trust-level promotion
  (`topics_entered >= 5 && posts_read >= 30 && time_read_sec >= 600`) and
  daily post rate limit guard.
* Mastodon-pattern `StatusVisibilityPolicy`: 4-tier visibility
  (`public`, `unlisted`, `private`, `direct`) with suspended-account
  fail-closed access control.
* Redmine-pattern `IssueWorkflowPolicy`: membership- and role-gated status
  transitions (`new -> in_progress -> resolved -> closed`), preventing
  `reporter` from jumping `new -> closed`.
* Extracted-spec ambiguity witness separating observationally equivalent
  candidates on limited tests.
* Policy regression counterexample when the suspended-account guard is omitted.
* Unseen OSS Rails applications without an explicit specification remain
  `unknown`, are never normatively approved, and never claim human
  understanding evaluation was run.

All syntax in this file is pure ASCII.
-/

namespace OssRailsBenchmark

/-- SHA256 digest of the cleanroom OSS Rails benchmark sources and dataset. -/
def expectedBenchmarkDigest : String :=
  "3d951130f2130f8059f20ef17ba43637b5322f35ab124aad78593c4f66c67edc"

/-! ### (a) Discourse-pattern TrustLevelPolicy -/

structure TrustMetrics where
  currentLevel : Nat
  topicsEntered : Nat
  postsRead : Nat
  timeReadSec : Nat
  postsToday : Nat
  deriving Repr, BEq, DecidableEq

/-- Discourse-pattern TL0 -> TL1 promotion threshold predicate:
`topics_entered >= 5 && posts_read >= 30 && time_read_sec >= 600`. -/
def meetsTl1Threshold (m : TrustMetrics) : Bool :=
  decide (m.topicsEntered >= 5) &&
  decide (m.postsRead >= 30) &&
  decide (m.timeReadSec >= 600)

/-- Discourse-pattern monotonic trust-level promotion: never demotes. -/
def promotedTrustLevel (m : TrustMetrics) : Nat :=
  if decide (m.currentLevel = 0) && meetsTl1Threshold m then
    1
  else
    m.currentLevel

/-- Daily post rate limit guard: TL0 allows 3 posts/day, TL1+ allows 20. -/
def dailyPostLimit (level : Nat) : Nat :=
  if level = 0 then 3 else 20

/-- Discourse-pattern post creation guard based on promoted trust level. -/
def canCreatePost (m : TrustMetrics) : Bool :=
  decide (m.postsToday < dailyPostLimit (promotedTrustLevel m))

/-- Theorem 1: Trust-level promotion is monotonic (never demotes and is
monotone in reading metrics), preserves rate-limit monotonicity, and is sound
with respect to the TL1 thresholds. -/
theorem oss_trust_level_monotonic_promotion_sound
    (m1 m2 : TrustMetrics)
    (hLevel : m1.currentLevel = m2.currentLevel)
    (hTopics : m1.topicsEntered <= m2.topicsEntered)
    (hPosts : m1.postsRead <= m2.postsRead)
    (hTime : m1.timeReadSec <= m2.timeReadSec) :
    m1.currentLevel <= promotedTrustLevel m1 /\
    promotedTrustLevel m1 <= promotedTrustLevel m2 /\
    dailyPostLimit (promotedTrustLevel m1) <= dailyPostLimit (promotedTrustLevel m2) /\
    (m1.currentLevel = 0 -> promotedTrustLevel m1 = 1 ->
      m1.topicsEntered >= 5 /\ m1.postsRead >= 30 /\ m1.timeReadSec >= 600) := by
  unfold promotedTrustLevel meetsTl1Threshold dailyPostLimit
  by_cases h0 : m1.currentLevel = 0
  case pos =>
    have h02 : m2.currentLevel = 0 := by omega
    by_cases ht1 : m1.topicsEntered >= 5
    case pos =>
      by_cases hp1 : m1.postsRead >= 30
      case pos =>
        by_cases hs1 : m1.timeReadSec >= 600
        case pos =>
          have ht2 : m2.topicsEntered >= 5 := by omega
          have hp2 : m2.postsRead >= 30 := by omega
          have hs2 : m2.timeReadSec >= 600 := by omega
          simp [h0, h02, ht1, hp1, hs1, ht2, hp2, hs2]
        case neg =>
          simp [h0, h02, ht1, hp1, hs1]
          split <;> simp
      case neg =>
        simp [h0, h02, ht1, hp1]
        split <;> simp
    case neg =>
      simp [h0, h02, ht1]
      split <;> simp
  case neg =>
    have h02 : Not (m2.currentLevel = 0) := by omega
    simp [h02, hLevel]

/-! ### (b) Mastodon-pattern StatusVisibilityPolicy -/

inductive StatusVisibility where
  | pub
  | unlisted
  | priv
  | direct
  deriving Repr, BEq, DecidableEq

structure Account where
  id : Nat
  suspended : Bool
  deriving Repr, BEq, DecidableEq

structure Follow where
  followerId : Nat
  targetId : Nat
  accepted : Bool
  deriving Repr, BEq, DecidableEq

structure Status where
  id : Nat
  authorId : Nat
  visibility : StatusVisibility
  mentionedIds : List Nat
  deriving Repr, BEq, DecidableEq

def isAcceptedFollower (follows : List Follow) (viewerId authorId : Nat) : Bool :=
  follows.any (fun f =>
    decide (f.followerId = viewerId) &&
    decide (f.targetId = authorId) &&
    f.accepted)

def isMentionedInStatus (s : Status) (viewerId : Nat) : Bool :=
  s.mentionedIds.any (fun mid => decide (mid = viewerId))

/-- Mastodon-pattern 4-tier visibility access control with suspended-account
fail-closed guard. -/
def canViewStatus
    (follows : List Follow) (viewer author : Account) (s : Status) : Bool :=
  if viewer.suspended || author.suspended then
    false
  else if decide (viewer.id = author.id) then
    true
  else
    match s.visibility with
    | StatusVisibility.pub => true
    | StatusVisibility.unlisted => true
    | StatusVisibility.priv => isAcceptedFollower follows viewer.id author.id
    | StatusVisibility.direct => isMentionedInStatus s viewer.id

/-- Theorem 2: Suspended viewers or authors are always denied fail-closed,
and any granted view satisfies non-suspension and the tier-specific follower
or mention requirement. -/
theorem oss_status_visibility_access_control_sound
    (follows : List Follow) (viewer author : Account) (s : Status) :
    ((viewer.suspended = true \/ author.suspended = true) ->
      canViewStatus follows viewer author s = false) /\
    (canViewStatus follows viewer author s = true ->
      viewer.suspended = false /\
      author.suspended = false /\
      (s.visibility = StatusVisibility.priv ->
        viewer.id = author.id \/ isAcceptedFollower follows viewer.id author.id = true) /\
      (s.visibility = StatusVisibility.direct ->
        viewer.id = author.id \/ isMentionedInStatus s viewer.id = true)) := by
  constructor
  case left =>
    intro hSusp
    cases hSusp with
    | inl hv => simp [canViewStatus, hv]
    | inr ha => simp [canViewStatus, ha]
  case right =>
    intro hAllow
    unfold canViewStatus at hAllow
    cases hv : viewer.suspended
    case true =>
      simp [hv] at hAllow
    case false =>
      cases ha : author.suspended
      case true =>
        simp [hv, ha] at hAllow
      case false =>
        simp only [hv, ha, Bool.or_self, Bool.false_eq_true, ite_false] at hAllow
        by_cases hEq : viewer.id = author.id
        case pos =>
          exact And.intro rfl (And.intro rfl
            (And.intro (fun _ => Or.inl hEq) (fun _ => Or.inl hEq)))
        case neg =>
          simp only [hEq, decide_false, Bool.false_eq_true, ite_false] at hAllow
          exact And.intro rfl (And.intro rfl
            (And.intro
              (fun hPriv => by rw [hPriv] at hAllow; exact Or.inr hAllow)
              (fun hDir => by rw [hDir] at hAllow; exact Or.inr hAllow)))

/-! ### (c) Redmine-pattern IssueWorkflowPolicy -/

inductive IssueStatus where
  | issueNew
  | inProgress
  | resolved
  | closed
  deriving Repr, BEq, DecidableEq

inductive ProjectRole where
  | reporter
  | developer
  | manager
  deriving Repr, BEq, DecidableEq

structure WorkflowTransition where
  role : ProjectRole
  fromStatus : IssueStatus
  toStatus : IssueStatus
  deriving Repr, BEq, DecidableEq

/-- Canonical cleanroom Redmine-pattern role-gated workflow transition table. -/
def canonicalWorkflowTransitions : List WorkflowTransition :=
  [ { role := ProjectRole.reporter,  fromStatus := IssueStatus.issueNew,   toStatus := IssueStatus.inProgress },
    { role := ProjectRole.reporter,  fromStatus := IssueStatus.resolved,   toStatus := IssueStatus.inProgress },
    { role := ProjectRole.developer, fromStatus := IssueStatus.issueNew,   toStatus := IssueStatus.inProgress },
    { role := ProjectRole.developer, fromStatus := IssueStatus.inProgress, toStatus := IssueStatus.resolved },
    { role := ProjectRole.developer, fromStatus := IssueStatus.resolved,   toStatus := IssueStatus.inProgress },
    { role := ProjectRole.manager,   fromStatus := IssueStatus.issueNew,   toStatus := IssueStatus.inProgress },
    { role := ProjectRole.manager,   fromStatus := IssueStatus.inProgress, toStatus := IssueStatus.resolved },
    { role := ProjectRole.manager,   fromStatus := IssueStatus.resolved,   toStatus := IssueStatus.closed },
    { role := ProjectRole.manager,   fromStatus := IssueStatus.resolved,   toStatus := IssueStatus.inProgress },
    { role := ProjectRole.manager,   fromStatus := IssueStatus.closed,     toStatus := IssueStatus.inProgress } ]

/-- Redmine-pattern workflow transition guard: requires project membership
and a matching role-gated transition entry. -/
def canTransitionIssue
    (rules : List WorkflowTransition)
    (isProjectMember : Bool)
    (role : ProjectRole)
    (fromStatus toStatus : IssueStatus) : Bool :=
  if !isProjectMember then
    false
  else
    rules.any (fun r =>
      decide (r.role = role) &&
      decide (r.fromStatus = fromStatus) &&
      decide (r.toStatus = toStatus))

/-- Theorem 3: Every permitted transition requires active project membership
and an explicit matching rule, and under the canonical workflow table a
`reporter` can never jump directly from `issueNew` to `closed`. -/
theorem oss_issue_workflow_transition_guard_sound
    (rules : List WorkflowTransition) (isMember : Bool)
    (role : ProjectRole) (fromS toS : IssueStatus) :
    (canTransitionIssue rules isMember role fromS toS = true ->
      isMember = true /\
      exists r : WorkflowTransition,
        List.Mem r rules /\
        r.role = role /\
        r.fromStatus = fromS /\
        r.toStatus = toS) /\
    canTransitionIssue canonicalWorkflowTransitions isMember
      ProjectRole.reporter IssueStatus.issueNew IssueStatus.closed = false := by
  constructor
  case left =>
    intro hAllow
    unfold canTransitionIssue at hAllow
    cases hm : isMember
    case false =>
      simp [hm] at hAllow
    case true =>
      simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false] at hAllow
      rw [List.any_eq_true] at hAllow
      cases hAllow with
      | intro r hrAnd =>
        have hrMem : List.Mem r rules := hrAnd.1
        have hpred := hrAnd.2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        exact And.intro rfl
          (Exists.intro r (And.intro hrMem
            (And.intro hpred.1.1 (And.intro hpred.1.2 hpred.2))))
  case right =>
    cases isMember <;> decide

/-! ### (d) Extracted-spec ambiguity witness -/

/-- Alternative candidate TL1 predicate using strict `topicsEntered > 5`. -/
def meetsTl1StrictCandidate (m : TrustMetrics) : Bool :=
  decide (m.topicsEntered > 5) &&
  decide (m.postsRead >= 30) &&
  decide (m.timeReadSec >= 600)

/-- Limited test sample set where both candidate policies agree. -/
def limitedTrustSamples : List TrustMetrics :=
  [ { currentLevel := 0, topicsEntered := 4, postsRead := 30, timeReadSec := 600, postsToday := 0 },
    { currentLevel := 0, topicsEntered := 6, postsRead := 35, timeReadSec := 900, postsToday := 1 } ]

/-- Concrete boundary input separating `>= 5` from `> 5`. -/
def boundaryTrustWitness : TrustMetrics :=
  { currentLevel := 0, topicsEntered := 5, postsRead := 30, timeReadSec := 600, postsToday := 0 }

/-- Theorem 4: Two candidate extracted specs agree on every sample in the
limited test suite yet disagree on a concrete boundary witness. -/
theorem oss_extracted_spec_ambiguity_witness :
    (forall m : TrustMetrics, List.Mem m limitedTrustSamples ->
      meetsTl1Threshold m = meetsTl1StrictCandidate m) /\
    exists w : TrustMetrics,
      meetsTl1Threshold w = true /\ meetsTl1StrictCandidate w = false := by
  constructor
  case left =>
    intro m hm
    unfold limitedTrustSamples at hm
    cases hm with
    | head => decide
    | tail _ hm2 =>
      cases hm2 with
      | head => decide
      | tail _ hm3 => cases hm3
  case right =>
    exact Exists.intro boundaryTrustWitness (by decide)

/-! ### (e) Policy regression counterexample -/

/-- Regressed visibility policy with the suspended-account guard omitted. -/
def canViewStatusMissingSuspensionGuard
    (follows : List Follow) (viewer author : Account) (s : Status) : Bool :=
  if decide (viewer.id = author.id) then
    true
  else
    match s.visibility with
    | StatusVisibility.pub => true
    | StatusVisibility.unlisted => true
    | StatusVisibility.priv => isAcceptedFollower follows viewer.id author.id
    | StatusVisibility.direct => isMentionedInStatus s viewer.id

def suspendedViewerWitness : Account :=
  { id := 10, suspended := true }

def activeAuthorWitness : Account :=
  { id := 20, suspended := false }

def publicStatusWitness : Status :=
  { id := 100, authorId := 20, visibility := StatusVisibility.pub, mentionedIds := [] }

/-- Theorem 5: Omitting the suspended-account guard admits a concrete
regression counterexample where a suspended viewer is granted access that the
safe policy denies. -/
theorem oss_policy_regression_counterexample :
    exists (follows : List Follow) (viewer author : Account) (s : Status),
      viewer.suspended = true /\
      canViewStatus follows viewer author s = false /\
      canViewStatusMissingSuspensionGuard follows viewer author s = true := by
  exact Exists.intro []
    (Exists.intro suspendedViewerWitness
      (Exists.intro activeAuthorWitness
        (Exists.intro publicStatusWitness (by decide))))

/-! ### (f) Honest unseen-app fail-closed boundary -/

inductive BenchmarkVerdict where
  | checked
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

structure UnseenOssAppDecision where
  verdict : BenchmarkVerdict
  normativeApproved : Bool
  humanUnderstandingEvaluated : Bool
  deriving Repr, BEq, DecidableEq

/-- Decision function for an unseen OSS Rails application: normative approval
and human understanding evaluation are never claimed; an absent explicit
specification yields `unknown`. -/
def evaluateUnseenOssApp (hasExplicitSpec : Bool) : UnseenOssAppDecision :=
  if hasExplicitSpec then
    { verdict := BenchmarkVerdict.checked,
      normativeApproved := false,
      humanUnderstandingEvaluated := false }
  else
    { verdict := BenchmarkVerdict.unknown,
      normativeApproved := false,
      humanUnderstandingEvaluated := false }

/-- Theorem 6: An unseen OSS Rails application without an explicit
specification remains `unknown`, is never normatively approved, and never
claims human understanding evaluation was executed. -/
theorem unseen_oss_rails_app_without_spec_remains_unknown
    (hasExplicitSpec : Bool) (hNoSpec : hasExplicitSpec = false) :
    (evaluateUnseenOssApp hasExplicitSpec).verdict = BenchmarkVerdict.unknown /\
    (evaluateUnseenOssApp hasExplicitSpec).normativeApproved = false /\
    (evaluateUnseenOssApp hasExplicitSpec).humanUnderstandingEvaluated = false := by
  subst hNoSpec
  decide

end OssRailsBenchmark
