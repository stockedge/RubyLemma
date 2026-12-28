import Std

namespace CapSpecQA

/-- SHA-256 digest pair binding a specification answer to source and spec artifacts. -/
structure Digest where
  sourceSha256 : String
  specSha256 : String
  deriving BEq, DecidableEq, Repr

/-- Typed specification-only query kinds. -/
inductive QueryKind where
  | approvalAmount
  | outOfScopeEffect
  | prDiffBoundary
  | multiHopChain
  | underspecifiedQuery
  deriving BEq, DecidableEq, Repr

/-- A query carries all zero-hallucination gate premises explicitly. -/
structure Query where
  kind : QueryKind
  inScope : Bool
  storedDigest : Digest
  proofProved : Bool
  candidatesUnambiguous : Bool
  candidatesDisagreeOnInput : Bool
  hasNormativeRequirement : Bool
  normativeApproved : Bool
  answerValue : Bool
  deriving Repr

/-- Answer verdicts. Only `.answerable` carries a value; all other verdicts refuse. -/
inductive AnswerVerdict where
  | answerable (b : Bool)
  | evidenceStale
  | underspecified
  | unsupported
  | unknown
  deriving BEq, DecidableEq, Repr

def isAnswerable : AnswerVerdict -> Bool
  | .answerable _ => true
  | _ => false

def digestsMatch (stored actual : Digest) : Bool :=
  decide (stored = actual)

/-- Shared gates for in-scope answerable query kinds. -/
def gateAnswer (q : Query) : AnswerVerdict :=
  if q.candidatesDisagreeOnInput then .underspecified
  else if !q.inScope then .unsupported
  else if !q.candidatesUnambiguous then .underspecified
  else if !q.proofProved then .unknown
  else if q.hasNormativeRequirement && !q.normativeApproved then .unknown
  else .answerable q.answerValue

/-- Total specification-only QA decision procedure with freshness checked first. -/
def answerQA (q : Query) (actualDigest : Digest) : AnswerVerdict :=
  if !digestsMatch q.storedDigest actualDigest then
    .evidenceStale
  else
    match q.kind with
    | .outOfScopeEffect => .unsupported
    | .underspecifiedQuery => .underspecified
    | .approvalAmount => gateAnswer q
    | .prDiffBoundary => gateAnswer q
    | .multiHopChain => gateAnswer q

theorem gate_answerable_gates (q : Query) (b : Bool)
    (h : gateAnswer q = .answerable b) :
    q.inScope = true /\ q.candidatesUnambiguous = true /\ q.proofProved = true /\
    (q.hasNormativeRequirement = true -> q.normativeApproved = true) := by
  unfold gateAnswer at h
  by_cases hdis : q.candidatesDisagreeOnInput = true
  case pos => simp [hdis] at h
  case neg =>
    simp [hdis] at h
    by_cases hin : q.inScope = true
    case pos =>
      simp [hin] at h
      by_cases hun : q.candidatesUnambiguous = true
      case pos =>
        simp [hun] at h
        by_cases hp : q.proofProved = true
        case pos =>
          simp [hp] at h
          by_cases hr : q.hasNormativeRequirement = true
          case pos =>
            simp [hr] at h
            by_cases ha : q.normativeApproved = true
            case pos =>
              exact And.intro hin (And.intro hun (And.intro hp (by intro _; exact ha)))
            case neg => simp [ha] at h
          case neg =>
            exact And.intro hin (And.intro hun (And.intro hp (by
              intro hreq
              exact False.elim (hr hreq))))
        case neg => simp [hp] at h
      case neg => simp [hun] at h
    case neg => simp [hin] at h

/-- All zero-hallucination gates hold whenever an answerable verdict is returned. -/
theorem qa_zero_hallucination_all_gates
    (q : Query) (actualDigest : Digest) (b : Bool)
    (h : answerQA q actualDigest = .answerable b) :
    q.inScope = true /\ q.storedDigest = actualDigest /\ q.proofProved = true /\
    q.candidatesUnambiguous = true /\
    (q.hasNormativeRequirement = true -> q.normativeApproved = true) := by
  cases hf : digestsMatch q.storedDigest actualDigest with
  | false =>
      simp [answerQA, hf] at h
  | true =>
      have hdigeq : q.storedDigest = actualDigest := by
        have hdec : decide (q.storedDigest = actualDigest) = true := hf
        exact of_decide_eq_true hdec
      cases hk : q.kind
      case outOfScopeEffect =>
        simp [answerQA, hf, hk] at h
      case underspecifiedQuery =>
        simp [answerQA, hf, hk] at h
      case approvalAmount =>
        have hg : gateAnswer q = .answerable b := by simpa [answerQA, hf, hk] using h
        have hs := gate_answerable_gates q b hg
        exact And.intro hs.1 (And.intro hdigeq (And.intro hs.2.2.1
          (And.intro hs.2.1 hs.2.2.2)))
      case prDiffBoundary =>
        have hg : gateAnswer q = .answerable b := by simpa [answerQA, hf, hk] using h
        have hs := gate_answerable_gates q b hg
        exact And.intro hs.1 (And.intro hdigeq (And.intro hs.2.2.1
          (And.intro hs.2.1 hs.2.2.2)))
      case multiHopChain =>
        have hg : gateAnswer q = .answerable b := by simpa [answerQA, hf, hk] using h
        have hs := gate_answerable_gates q b hg
        exact And.intro hs.1 (And.intro hdigeq (And.intro hs.2.2.1
          (And.intro hs.2.1 hs.2.2.2)))

/-- Tampering any bound digest always invalidates the answer as stale evidence. -/
theorem qa_digest_tamper_invalidates_answer
    (q : Query) (actualDigest : Digest)
    (h : Not (q.storedDigest = actualDigest)) :
    answerQA q actualDigest = .evidenceStale := by
  have hfalse : digestsMatch q.storedDigest actualDigest = false := by
    simp [digestsMatch, h]
  simp [answerQA, hfalse]

/-- Base approval policy from the README: 0 <= amount <= 100000. -/
def basePolicy (amount : Int) : Bool :=
  decide (0 <= amount /\ amount <= 100000)

/-- Head approval policy in the PR diff: 0 <= amount < 100000. -/
def headPolicy (amount : Int) : Bool :=
  decide (0 <= amount /\ amount < 100000)

/-- README PR diff boundary detection: agreement at 50000, change at 100000, agreement at 100001. -/
theorem qa_pr_diff_detects_boundary_change :
    basePolicy 50000 = headPolicy 50000 /\
    basePolicy 100000 = true /\ headPolicy 100000 = false /\
    basePolicy 100001 = headPolicy 100001 /\
    basePolicy 100001 = false /\ headPolicy 100001 = false := by
  decide

/-- A digest-verified, proved, in-scope, approved, acyclic contract node. -/
structure ContractNode (alpha beta : Type) where
  name : String
  sourceDigest : Digest
  specDigest : Digest
  proved : Bool
  acyclic : Bool
  inScope : Bool
  approved : Bool
  eval : alpha -> beta

def nodeVerified {alpha beta : Type} (n : ContractNode alpha beta)
    (actualSource actualSpec : Digest) : Bool :=
  digestsMatch n.sourceDigest actualSource &&
  digestsMatch n.specDigest actualSpec &&
  n.proved && n.acyclic && n.inScope && n.approved

/-- Compose two contract nodes using only digests and metadata, never source text. -/
def multiHopQA (n1 : ContractNode Int Int) (n2 : ContractNode Int Bool)
    (actualSource1 actualSpec1 actualSource2 actualSpec2 : Digest) (x : Int) : AnswerVerdict :=
  if nodeVerified n1 actualSource1 actualSpec1 && nodeVerified n2 actualSource2 actualSpec2 then
    .answerable (n2.eval (n1.eval x))
  else
    .unknown

/-- Two digest-verified acyclic nodes preserve end-to-end spec answerability. -/
theorem qa_multihop_contract_graph_sound
    (n1 : ContractNode Int Int) (n2 : ContractNode Int Bool)
    (actualSource1 actualSpec1 actualSource2 actualSpec2 : Digest) (x : Int)
    (h1 : nodeVerified n1 actualSource1 actualSpec1 = true)
    (h2 : nodeVerified n2 actualSource2 actualSpec2 = true) :
    multiHopQA n1 n2 actualSource1 actualSpec1 actualSource2 actualSpec2 x =
      .answerable (n2.eval (n1.eval x)) /\
    nodeVerified n1 actualSource1 actualSpec1 = true /\
    nodeVerified n2 actualSource2 actualSpec2 = true := by
  simp [multiHopQA, h1, h2]

/-- Named two-hop contract functions: amount -> tier -> approval. -/
def tierFromAmount (amount : Int) : Int :=
  if amount < 0 then 0
  else if amount <= 100000 then 1
  else 2

def approvalForTier (tier : Int) : Bool :=
  tier == 1

/-- The named tier chain agrees with the approved amount policy on README inputs. -/
theorem qa_named_tier_chain_matches_policy :
    approvalForTier (tierFromAmount 50000) = basePolicy 50000 /\
    approvalForTier (tierFromAmount 100000) = basePolicy 100000 /\
    approvalForTier (tierFromAmount 100001) = basePolicy 100001 := by
  decide

/-- Unmodeled side-effect queries never produce `.answerable`. -/
theorem qa_out_of_scope_always_unknown
    (q : Query) (actualDigest : Digest) (hk : q.kind = .outOfScopeEffect) :
    (digestsMatch q.storedDigest actualDigest = true ->
        answerQA q actualDigest = .unsupported) /\
    (forall b : Bool, answerQA q actualDigest = .answerable b -> False) := by
  constructor
  case left =>
    intro hfresh
    simp [answerQA, hk, hfresh]
  case right =>
    intro b hb
    by_cases hfresh : digestsMatch q.storedDigest actualDigest = true
    case pos => simp [answerQA, hk, hfresh] at hb
    case neg => simp [answerQA, hfresh] at hb

/-- When two surviving candidates disagree on the queried input, refuse with underspecified. -/
theorem qa_underspecified_refuses_guess
    (q : Query) (actualDigest : Digest)
    (hk : q.kind = .underspecifiedQuery)
    (hdis : q.candidatesDisagreeOnInput = true) :
    (digestsMatch q.storedDigest actualDigest = true ->
        answerQA q actualDigest = .underspecified) /\
    (forall b : Bool, answerQA q actualDigest = .answerable b -> False) := by
  have _hdisPremise : q.candidatesDisagreeOnInput = true := hdis
  constructor
  case left =>
    intro hfresh
    simp [answerQA, hk, hfresh]
  case right =>
    intro b hb
    by_cases hfresh : digestsMatch q.storedDigest actualDigest = true
    case pos => simp [answerQA, hk, hfresh] at hb
    case neg => simp [answerQA, hfresh] at hb

end CapSpecQA
