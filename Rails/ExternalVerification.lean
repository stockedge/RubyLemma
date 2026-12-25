import Rails.PolicyCertificate

set_option linter.unusedSimpArgs false

/-!
# USAP-18 / AXON.179.A1: external verification, TCB closure, and invalidation

This module is the small kernel-checked model behind the independent external
verification inventory in `lib/rails_formal/external_verification.rb`.

It records three fail-closed facts without claiming that the Ruby checker or
external tools are formally verified:

* a bound certificate is accepted only when its proposition and artifact
  digests match the independently supplied expectations, and an absent
  certificate is rejected rather than promoted to a proof;
* stage composition requires matching intermediate artifact digests even when
  both stages independently pass their own checks;
* changing any upstream metadata field (axioms, semantics version, or external
  contract) invalidates dependent evidence even when the downstream artifact
  output is identical, and the final TCB closure recomputes from the current
  upstream metadata.

The concrete Ruby implementation invokes the real Lean kernel and Z3
toolchains; this module only proves properties of the record-level checks.
-/

namespace Rails.ExternalVerification

/-- Verification categories inventoried for USAP-18.C1. -/
inductive VerificationType where
  | leanKernel
  | smtProof
  | smtCountermodel
  | externalChecker
  | executionEvidence
  deriving DecidableEq, Repr, Inhabited

/-- A certificate binds proposition, artifact, and proof digests.  There is no
self-declared success field. -/
structure BoundCertificate where
  propositionDigest : String
  artifactDigest : String
  proofDigest : String
  deriving DecidableEq, Repr, Inhabited

/-- Proposition and artifact binding check. -/
def boundCheck (expectedProposition expectedArtifact : String)
    (cert : BoundCertificate) : Bool :=
  if cert.propositionDigest = expectedProposition ∧
      cert.artifactDigest = expectedArtifact then
    true
  else
    false

/-- Proof digest check (mutated proof source or proof metadata is rejected). -/
def proofIntact (expectedProofDigest : String) (cert : BoundCertificate) : Bool :=
  if cert.proofDigest = expectedProofDigest then true else false

/-- Optional-certificate verification is fail-closed: a missing certificate is
never accepted as a proof. -/
def verifyCertificate (expectedProposition expectedArtifact expectedProof : String)
    (cert : Option BoundCertificate) : Bool :=
  match cert with
  | none => false
  | some bound => boundCheck expectedProposition expectedArtifact bound &&
      proofIntact expectedProof bound

theorem missing_certificate_rejected
    (expectedProposition expectedArtifact expectedProof : String) :
    verifyCertificate expectedProposition expectedArtifact expectedProof none = false := by
  rfl

theorem present_matching_certificate_accepted
    (expectedProposition expectedArtifact expectedProof : String) :
    verifyCertificate expectedProposition expectedArtifact expectedProof
      (some ⟨expectedProposition, expectedArtifact, expectedProof⟩) = true := by
  simp [verifyCertificate, boundCheck, proofIntact]

theorem different_proposition_rejected
    (expectedProposition expectedArtifact expectedProof : String)
    (cert : BoundCertificate)
    (hdiff : cert.propositionDigest ≠ expectedProposition) :
    verifyCertificate expectedProposition expectedArtifact expectedProof (some cert) = false := by
  have hprop : ¬ (cert.propositionDigest = expectedProposition ∧
      cert.artifactDigest = expectedArtifact) := by
    intro h
    exact hdiff h.1
  simp [verifyCertificate, boundCheck, hprop]

theorem different_artifact_rejected
    (expectedProposition expectedArtifact expectedProof : String)
    (cert : BoundCertificate)
    (hdiff : cert.artifactDigest ≠ expectedArtifact) :
    verifyCertificate expectedProposition expectedArtifact expectedProof (some cert) = false := by
  have hbind : ¬ (cert.propositionDigest = expectedProposition ∧
      cert.artifactDigest = expectedArtifact) := by
    intro h
    exact hdiff h.2
  simp [verifyCertificate, boundCheck, hbind]

theorem mutated_proof_rejected
    (expectedProposition expectedArtifact expectedProof : String)
    (cert : BoundCertificate)
    (hprop : cert.propositionDigest = expectedProposition)
    (hart : cert.artifactDigest = expectedArtifact)
    (hdiff : cert.proofDigest ≠ expectedProof) :
    verifyCertificate expectedProposition expectedArtifact expectedProof (some cert) = false := by
  have hproof : ¬ (cert.proofDigest = expectedProof) := hdiff
  simp [verifyCertificate, boundCheck, proofIntact, hprop, hart, hproof]

/-- An independently checked stage certificate records its input/output
artifacts and semantics endpoint. -/
structure StageCertificate where
  stageId : String
  inputDigest : String
  outputDigest : String
  sourceSemantics : String
  targetSemantics : String
  independentlyValid : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Two stages connect only when both independently validate, their semantics
versions chain, and the intermediate artifact digest is identical. -/
def stagesConnect (first second : StageCertificate) : Bool :=
  first.independentlyValid &&
    second.independentlyValid &&
    (if first.targetSemantics = second.sourceSemantics then true else false) &&
    (if first.outputDigest = second.inputDigest then true else false)

theorem individually_valid_mismatched_intermediate_rejected
    (first second : StageCertificate)
    (hfirst : first.independentlyValid = true)
    (hsecond : second.independentlyValid = true)
    (hmismatch : first.outputDigest ≠ second.inputDigest) :
    stagesConnect first second = false := by
  have hneq : ¬ (first.outputDigest = second.inputDigest) := hmismatch
  simp [stagesConnect, hfirst, hsecond, hneq]

theorem individually_valid_mismatched_semantics_rejected
    (first second : StageCertificate)
    (hfirst : first.independentlyValid = true)
    (hsecond : second.independentlyValid = true)
    (hmismatch : first.targetSemantics ≠ second.sourceSemantics) :
    stagesConnect first second = false := by
  have hneq : ¬ (first.targetSemantics = second.sourceSemantics) := hmismatch
  simp [stagesConnect, hfirst, hsecond, hneq]

/-- Upstream proof/semantics/contract metadata used when deciding whether
dependent evidence is reusable and when recomputing the final TCB. -/
structure UpstreamMetadata where
  axioms : List String
  semanticsVersion : String
  externalContract : List String
  proofDigest : String
  deriving DecidableEq, Repr, Inhabited

/-- Evidence is reusable only when the current upstream metadata equals the
metadata recorded when the evidence was produced and the output digest still
matches.  The output digest is checked separately so an unchanged downstream
artifact never overrides a changed upstream axiom, semantics version, or
external contract. -/
def evidenceReusable (recorded current : UpstreamMetadata)
    (recordOutput currentOutput : String) : Bool :=
  if current = recorded then
    if currentOutput = recordOutput then true else false
  else
    false

theorem upstream_change_invalidates_with_same_output
    (recorded current : UpstreamMetadata) (output : String)
    (hchange : current ≠ recorded) :
    evidenceReusable recorded current output output = false := by
  simp [evidenceReusable, hchange]

theorem upstream_change_invalidates_axioms
    (recorded current : UpstreamMetadata) (output : String)
    (hchange : current.axioms ≠ recorded.axioms) :
    evidenceReusable recorded current output output = false := by
  have hne : current ≠ recorded := by
    intro h
    exact hchange (by rw [h])
  exact upstream_change_invalidates_with_same_output recorded current output hne

theorem upstream_change_invalidates_semantics
    (recorded current : UpstreamMetadata) (output : String)
    (hchange : current.semanticsVersion ≠ recorded.semanticsVersion) :
    evidenceReusable recorded current output output = false := by
  have hne : current ≠ recorded := by
    intro h
    exact hchange (by rw [h])
  exact upstream_change_invalidates_with_same_output recorded current output hne

theorem upstream_change_invalidates_external_contract
    (recorded current : UpstreamMetadata) (output : String)
    (hchange : current.externalContract ≠ recorded.externalContract) :
    evidenceReusable recorded current output output = false := by
  have hne : current ≠ recorded := by
    intro h
    exact hchange (by rw [h])
  exact upstream_change_invalidates_with_same_output recorded current output hne

/-- Transitive TCB closure over the current upstream nodes.  The Ruby report
sorts and deduplicates the same fields; Lean tracks concatenated membership so
kernel proofs can state that every current node's axioms, semantics version,
and external contract are reflected in the recomputed TCB. -/
structure TCB where
  axioms : List String
  semanticsVersions : List String
  contracts : List String
  deriving DecidableEq, Repr, Inhabited

def tcbAxioms : List UpstreamMetadata → List String
  | [] => []
  | node :: rest => node.axioms ++ tcbAxioms rest

def tcbSemantics : List UpstreamMetadata → List String
  | [] => []
  | node :: rest => node.semanticsVersion :: tcbSemantics rest

def tcbContracts : List UpstreamMetadata → List String
  | [] => []
  | node :: rest => node.externalContract ++ tcbContracts rest

def computeTCB (nodes : List UpstreamMetadata) : TCB :=
  { axioms := tcbAxioms nodes
    semanticsVersions := tcbSemantics nodes
    contracts := tcbContracts nodes }

theorem mem_tcbAxioms_of_node_axiom
    (nodes : List UpstreamMetadata) (node : UpstreamMetadata)
    (hnode : node ∈ nodes) (ax : String) (hax : ax ∈ node.axioms) :
    ax ∈ (computeTCB nodes).axioms := by
  induction nodes with
  | nil => cases hnode
  | cons head tail ih =>
    rcases List.mem_cons.mp hnode with rfl | htail
    · simp [computeTCB, tcbAxioms, List.mem_append, hax]
    · simp [computeTCB, tcbAxioms, List.mem_append]
      exact Or.inr (ih htail)

theorem mem_tcbSemantics_of_node_semantics
    (nodes : List UpstreamMetadata) (node : UpstreamMetadata)
    (hnode : node ∈ nodes) :
    node.semanticsVersion ∈ (computeTCB nodes).semanticsVersions := by
  induction nodes with
  | nil => cases hnode
  | cons head tail ih =>
    rcases List.mem_cons.mp hnode with rfl | htail
    · simp [computeTCB, tcbSemantics, List.mem_cons]
    · simp [computeTCB, tcbSemantics, List.mem_cons]
      exact Or.inr (ih htail)

theorem mem_tcbContracts_of_node_contract
    (nodes : List UpstreamMetadata) (node : UpstreamMetadata)
    (hnode : node ∈ nodes) (contract : String) (hc : contract ∈ node.externalContract) :
    contract ∈ (computeTCB nodes).contracts := by
  induction nodes with
  | nil => cases hnode
  | cons head tail ih =>
    rcases List.mem_cons.mp hnode with rfl | htail
    · simp [computeTCB, tcbContracts, List.mem_append, hc]
    · simp [computeTCB, tcbContracts, List.mem_append]
      exact Or.inr (ih htail)

theorem computeTCB_recomputed_on_axiom_change
    (nodes : List UpstreamMetadata) (node : UpstreamMetadata)
    (hnode : node ∈ nodes) (ax : String) (hax : ax ∈ node.axioms) :
    ax ∈ (computeTCB nodes).axioms :=
  mem_tcbAxioms_of_node_axiom nodes node hnode ax hax

theorem computeTCB_recomputed_on_semantics_change
    (nodes : List UpstreamMetadata) (node : UpstreamMetadata)
    (hnode : node ∈ nodes) :
    node.semanticsVersion ∈ (computeTCB nodes).semanticsVersions :=
  mem_tcbSemantics_of_node_semantics nodes node hnode

theorem computeTCB_recomputed_on_contract_change
    (nodes : List UpstreamMetadata) (node : UpstreamMetadata)
    (hnode : node ∈ nodes) (contract : String) (hc : contract ∈ node.externalContract) :
    contract ∈ (computeTCB nodes).contracts :=
  mem_tcbContracts_of_node_contract nodes node hnode contract hc

end Rails.ExternalVerification
