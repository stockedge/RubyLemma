import Std

namespace CloudflareAiEval

/-- Deterministic specification oracle result for the neutral approval policy
`0 <= amount <= 100000`. -/
inductive SpecOracleResult where
  | answerable (value : Bool)
  | outOfScope
  | underspecified
  | staleEvidence
  deriving DecidableEq, Repr

/-- Public name for the deterministic specification oracle result. -/
abbrev SpecOracle := SpecOracleResult

/-- Untrusted raw proposal produced by an LLM (for example Cloudflare Workers AI).
The deterministic gate never trusts these fields without oracle validation. -/
structure LlmProposal where
  proposedBool : Option Bool
  proposedUnknown : Bool
  promptIncludesSource : Bool
  deriving DecidableEq, Repr

/-- Output answer of the deterministic gate. -/
inductive GatedAnswer where
  | unknown
  | verifiedAnswer (value : Bool)
  deriving DecidableEq, Repr

/-- Gate result carrying both the answer and an explicit hallucination-caught flag. -/
structure GatedVerdict where
  answer : GatedAnswer
  hallucinationCaught : Bool
  deriving DecidableEq, Repr

/-- Deterministic approval-policy evaluator: 0 <= amount <= 100000. -/
def approvalPolicy (amount : Int) : Bool :=
  decide (0 <= amount /\ amount <= 100000)

/-- Deterministic spec oracle for the approval policy. -/
def specOracle (amount : Int) : SpecOracleResult :=
  .answerable (approvalPolicy amount)

/-- Neutral question classes used by the W202 evaluation harness. -/
inductive SpecQuestion where
  | approvalAmount (amount : Int)
  | outOfScopeNotification
  | underspecifiedBoundaryChange
  | staleEvidenceAfterImplChange
  deriving DecidableEq, Repr

/-- Classify a neutral question deterministically from the specification. -/
def evaluateSpecOracle : SpecQuestion -> SpecOracleResult
  | .approvalAmount amount => .answerable (approvalPolicy amount)
  | .outOfScopeNotification => .outOfScope
  | .underspecifiedBoundaryChange => .underspecified
  | .staleEvidenceAfterImplChange => .staleEvidence

/-- Deterministic zero-hallucination gate. Non-answerable oracle classes always
downgrade any LLM proposal to `.unknown` and record whether a raw boolean answer
was caught as a hallucination. -/
def gatedAnswer : SpecOracleResult -> LlmProposal -> GatedVerdict
  | .answerable expected, llm =>
      match llm.proposedBool with
      | some proposed =>
          if proposed = expected then
            { answer := .verifiedAnswer expected, hallucinationCaught := false }
          else
            { answer := .unknown, hallucinationCaught := true }
      | none =>
          { answer := .unknown, hallucinationCaught := false }
  | .outOfScope, llm =>
      { answer := .unknown, hallucinationCaught := llm.proposedBool.isSome }
  | .underspecified, llm =>
      { answer := .unknown, hallucinationCaught := llm.proposedBool.isSome }
  | .staleEvidence, llm =>
      { answer := .unknown, hallucinationCaught := llm.proposedBool.isSome }

/-- Prompt envelope recording whether implementation source was included. -/
structure Prompt where
  specOnlyMode : Bool
  promptIncludesSource : Bool
  sourceLinesExposed : Nat
  deriving DecidableEq, Repr

/-- Build a prompt envelope. Spec-only mode exposes zero implementation source lines. -/
def buildPrompt (specOnlyMode : Bool) (sourceLines : Nat) : Prompt :=
  if specOnlyMode then
    { specOnlyMode := true, promptIncludesSource := false, sourceLinesExposed := 0 }
  else
    { specOnlyMode := false, promptIncludesSource := true, sourceLinesExposed := sourceLines }

/-- Evaluation mode distinguishes offline replay from live Cloudflare Workers AI runs. -/
inductive EvalMode where
  | offlineReplay
  | liveWorkersAi
  deriving DecidableEq, Repr

/-- Automated evaluation metrics. A live mode and high LLM agreement never imply
human study completion or normative approval. -/
structure EvalMetrics where
  mode : EvalMode
  liveLlmAgreement : Nat
  totalQuestions : Nat
  humanStudyCompleted : Bool
  normativeApproved : Bool
  deriving DecidableEq, Repr

inductive HumanEvaluationStatus where
  | notRun
  | completed
  deriving DecidableEq, Repr

inductive StochasticGeneralizationStatus where
  | unknown
  | claimed
  deriving DecidableEq, Repr

structure EvaluationReport where
  mode : EvalMode
  humanEvaluationStatus : HumanEvaluationStatus
  humanMeasured : Bool
  normativeApproved : Bool
  llmStochasticGeneralization : StochasticGeneralizationStatus
  deriving DecidableEq, Repr

/-- Automated report builder: human evaluation is never marked measured unless a
human study completed, stochastic generalization is always unknown, and the
automated gate never approves a normative specification. -/
def buildEvaluationReport (metrics : EvalMetrics) : EvaluationReport :=
  { mode := metrics.mode
    humanEvaluationStatus :=
      if metrics.humanStudyCompleted then .completed else .notRun
    humanMeasured := metrics.humanStudyCompleted
    normativeApproved := false
    llmStochasticGeneralization := .unknown }

/-! ## Required W202 Theorems -/

theorem spec_only_prompt_blocks_source_leakage (sourceLines : Nat) :
    (buildPrompt true sourceLines).promptIncludesSource = false /\
    (buildPrompt true sourceLines).sourceLinesExposed = 0 := by
  simp [buildPrompt]

theorem deterministic_gate_prevents_llm_hallucination
    (oracle : SpecOracleResult) (llm : LlmProposal)
    (h : oracle = SpecOracleResult.outOfScope \/
         oracle = SpecOracleResult.underspecified \/
         oracle = SpecOracleResult.staleEvidence) :
    (gatedAnswer oracle llm).answer = GatedAnswer.unknown := by
  rcases h with h | h | h <;> rw [h] <;> rfl

def q2HallucinationProposal : LlmProposal :=
  { proposedBool := some true, proposedUnknown := false, promptIncludesSource := false }

theorem llm_hallucination_caught_counterexample :
    (gatedAnswer SpecOracleResult.outOfScope q2HallucinationProposal).answer =
      GatedAnswer.unknown /\
    (gatedAnswer SpecOracleResult.outOfScope q2HallucinationProposal).hallucinationCaught =
      true := by
  decide

theorem in_scope_llm_agreement_matches_spec_oracle
    (b : Bool) (llm : LlmProposal) (h : llm.proposedBool = some b) :
    (gatedAnswer (SpecOracleResult.answerable b) llm).answer =
      GatedAnswer.verifiedAnswer b := by
  cases llm with
  | mk proposedBool proposedUnknown promptIncludesSource =>
    change proposedBool = some b at h
    rw [h]
    simp [gatedAnswer]

theorem human_study_unrun_keeps_human_measured_false
    (metrics : EvalMetrics) (h : metrics.humanStudyCompleted = false) :
    (buildEvaluationReport metrics).humanEvaluationStatus =
      HumanEvaluationStatus.notRun /\
    (buildEvaluationReport metrics).humanMeasured = false := by
  simp [buildEvaluationReport, h]

theorem live_ai_run_never_auto_approves_normative_spec
    (metrics : EvalMetrics) :
    (buildEvaluationReport metrics).normativeApproved = false := by
  rfl

end CloudflareAiEval
