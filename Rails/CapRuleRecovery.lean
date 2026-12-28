import Std

/-!
W180: Capability 9 -- Fully Automated Business-Rule Recovery.

Multi-source rule recovery combines three artifact layers (tests, model
validations, and database schema) under an artifact digest and a human
governance gate. Automated recovery can propose a candidate hypothesis and
detect cross-layer discrepancies, but it can never promote a hypothesis to
normative status without matching human sign-off. Moreover, without an
unrecorded business-intent oracle, a consistent bug shared by code and tests
is observationally indistinguishable from true business intent.
-/

namespace CapRuleRecovery

structure RuleInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def RuleInterval.allows (r : RuleInterval) (x : Int) : Bool :=
  decide (r.lo <= x) && decide (x <= r.hi)

structure ModelRule where
  interval : RuleInterval
  allowNil : Bool
  deriving DecidableEq, Repr

structure SchemaRule where
  interval : RuleInterval
  notNull : Bool
  deriving DecidableEq, Repr

structure ArtifactBundle where
  testRule : RuleInterval
  modelRule : ModelRule
  schemaRule : SchemaRule
  deriving DecidableEq, Repr

inductive NormativeStatus where
  | unapprovedHypothesis
  | discrepancyDetected
  | staleApproval
  | humanApproved
  deriving DecidableEq, Repr

inductive HumanApproval where
  | none
  | approved (approvedDigest : Nat)
  deriving DecidableEq, Repr

structure RecoveryState where
  artifacts : ArtifactBundle
  currentDigest : Nat
  approval : HumanApproval
  deriving DecidableEq, Repr

/-- Abstract digest of all recovered artifact layers. The runtime binds this
role to a SHA-256 digest over the canonical multi-source bundle. -/
def artifactDigest (a : ArtifactBundle) : Nat :=
  Int.natAbs
      (a.testRule.lo * 1000003 + a.testRule.hi * 10007 +
       a.modelRule.interval.lo * 101 + a.modelRule.interval.hi * 17 +
       a.schemaRule.interval.lo * 13 + a.schemaRule.interval.hi * 7) +
    (if a.modelRule.allowNil then 1 else 0) +
    (if a.schemaRule.notNull then 2 else 0)

def nilConsistent (m : ModelRule) (s : SchemaRule) : Bool :=
  m.allowNil == !s.notNull

def ArtifactBundle.agree (a : ArtifactBundle) : Bool :=
  (a.testRule == a.modelRule.interval) &&
  (a.modelRule.interval == a.schemaRule.interval) &&
  nilConsistent a.modelRule a.schemaRule

def recoveryCandidate (state : RecoveryState) : Option RuleInterval :=
  if state.artifacts.agree then some state.artifacts.testRule else none

def recoveryStatus (state : RecoveryState) : NormativeStatus :=
  match state.approval with
  | .approved approvedDigest =>
      if approvedDigest == state.currentDigest then
        if state.artifacts.agree then .humanApproved else .discrepancyDetected
      else
        .staleApproval
  | .none =>
      if state.artifacts.agree then .unapprovedHypothesis else .discrepancyDetected

/-! ## 1. Cross-layer agreement yields an unapproved candidate hypothesis -/

theorem cross_layer_agreement_preserves_candidate
    (lo hi : Int) (state : RecoveryState)
    (htest : state.artifacts.testRule = { lo := lo, hi := hi })
    (hmodel : state.artifacts.modelRule.interval = { lo := lo, hi := hi })
    (hschema : state.artifacts.schemaRule.interval = { lo := lo, hi := hi })
    (hnil : state.artifacts.modelRule.allowNil = !state.artifacts.schemaRule.notNull)
    (hnone : state.approval = .none) :
    recoveryCandidate state = some { lo := lo, hi := hi } /\
    recoveryStatus state = .unapprovedHypothesis := by
  have hagree : state.artifacts.agree = true := by
    simp [ArtifactBundle.agree, nilConsistent, htest, hmodel, hschema, hnil]
  simp [recoveryCandidate, recoveryStatus, hagree, hnone, htest]

/-! ## 2. Test-vs-model discrepancy has concrete witness 75000 -/

def testVsModelState : RecoveryState :=
  { artifacts :=
      { testRule := { lo := 0, hi := 100000 }
        modelRule := { interval := { lo := 0, hi := 50000 }, allowNil := false }
        schemaRule := { interval := { lo := 0, hi := 50000 }, notNull := true } }
    currentDigest := 1
    approval := .none }

theorem test_vs_model_discrepancy_detected :
    recoveryStatus testVsModelState = .discrepancyDetected /\
    RuleInterval.allows testVsModelState.artifacts.testRule 75000 = true /\
    RuleInterval.allows testVsModelState.artifacts.modelRule.interval 75000 = false := by
  decide

/-! ## 3. Schema-vs-model NOT NULL drift is detected -/

def schemaVsModelDriftState : RecoveryState :=
  { artifacts :=
      { testRule := { lo := 0, hi := 100000 }
        modelRule := { interval := { lo := 0, hi := 100000 }, allowNil := true }
        schemaRule := { interval := { lo := 0, hi := 100000 }, notNull := true } }
    currentDigest := 2
    approval := .none }

theorem schema_vs_model_drift_detected :
    recoveryStatus schemaVsModelDriftState = .discrepancyDetected /\
    schemaVsModelDriftState.artifacts.modelRule.allowNil = true /\
    schemaVsModelDriftState.artifacts.schemaRule.notNull = true := by
  decide

/-! ## 4. Editing an approved artifact invalidates prior approval -/

theorem code_edit_invalidates_prior_approval
    (state : RecoveryState) (digest1 digest2 : Nat)
    (happroved : state.approval = .approved digest1)
    (hcurrent : state.currentDigest = digest2)
    (hdiff : digest1 != digest2) :
    recoveryStatus state = .staleApproval /\
    (recoveryStatus state != .humanApproved) := by
  have hne : Not (digest1 = digest2) := by
    intro heq
    subst heq
    simp at hdiff
  simp [recoveryStatus, happroved, hcurrent, hne]

/-! ## 5. Human sign-off is required for normative approval -/

theorem human_signoff_required_for_normative_status
    (state : RecoveryState) (hnone : state.approval = .none) :
    (recoveryStatus state != .humanApproved) := by
  simp [recoveryStatus, hnone]
  cases state.artifacts.agree <;> decide

/-! ## 6. Bug vs. intent is observationally indistinguishable without an oracle -/

structure BusinessWorld where
  intendedRule : RuleInterval
  testRule : RuleInterval
  modelRule : ModelRule
  schemaRule : SchemaRule
  deriving DecidableEq, Repr

def BusinessWorld.observable (w : BusinessWorld) : ArtifactBundle :=
  { testRule := w.testRule
    modelRule := w.modelRule
    schemaRule := w.schemaRule }

def BusinessWorld.codeMatchesIntent (w : BusinessWorld) : Bool :=
  w.modelRule.interval == w.intendedRule

def BusinessWorld.testsMatchIntent (w : BusinessWorld) : Bool :=
  w.testRule == w.intendedRule

def BusinessWorld.consistentBug (w : BusinessWorld) : Bool :=
  (!(w.modelRule.interval == w.intendedRule)) &&
  (!(w.testRule == w.intendedRule)) &&
  (w.testRule == w.modelRule.interval)

def world1Correct : BusinessWorld :=
  { intendedRule := { lo := 0, hi := 50000 }
    testRule := { lo := 0, hi := 50000 }
    modelRule := { interval := { lo := 0, hi := 50000 }, allowNil := false }
    schemaRule := { interval := { lo := 0, hi := 50000 }, notNull := true } }

def world2ConsistentBug : BusinessWorld :=
  { intendedRule := { lo := 0, hi := 100000 }
    testRule := { lo := 0, hi := 50000 }
    modelRule := { interval := { lo := 0, hi := 50000 }, allowNil := false }
    schemaRule := { interval := { lo := 0, hi := 50000 }, notNull := true } }

theorem bug_vs_intent_indistinguishable_without_oracle :
    world1Correct.observable = world2ConsistentBug.observable /\
    world1Correct.intendedRule != world2ConsistentBug.intendedRule /\
    world1Correct.codeMatchesIntent = true /\
    world1Correct.testsMatchIntent = true /\
    world2ConsistentBug.consistentBug = true /\
    world2ConsistentBug.codeMatchesIntent = false /\
    world2ConsistentBug.testsMatchIntent = false := by
  decide

end CapRuleRecovery
