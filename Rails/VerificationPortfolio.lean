namespace Rails.VerificationPortfolio

inductive MethodKind where
  | normal_test
  | pbt
  | model_check
  | theorem
  | contract_test
  | differential
deriving DecidableEq, Repr

inductive GuaranteeScope where
  | implementation
  | model
  | formal_proof
deriving DecidableEq, Repr

def methodScope : MethodKind → GuaranteeScope
  | .normal_test => .implementation
  | .pbt => .implementation
  | .contract_test => .implementation
  | .differential => .implementation
  | .model_check => .model
  | .theorem => .formal_proof

inductive ExecutionResult where
  | passed
  | failed
  | skipped
  | timeout
  | unknown
  | incomplete
  | not_run
deriving DecidableEq, Repr

inductive MethodMetrics where
  | normalTest (runs assertions failures errors skips : Nat) (nonTrivialCmd : Bool)
  | pbt (trials accepted failures : Nat) (hasSeed : Bool)
  | modelCheck (statesExplored : Nat) (completed : Bool) (modelHashBound : Bool)
  | theoremProof (axiomsClean : Bool) (kernelVerified : Bool) (statementBound : Bool)
  | contractTest (casesExecuted failures : Nat)
  | differential (casesExecuted disagreements : Nat)
deriving DecidableEq, Repr

structure TypedEvidence where
  propertyId : String
  specHash : String
  subjectHash : String
  artifactHash : String
  actualArtifactHash : String
  methodKind : MethodKind
  result : ExecutionResult
  metrics : MethodMetrics
deriving DecidableEq, Repr

structure PropertyPlan where
  id : String
  specHash : String
  subjectHash : String
  requiredMethods : List MethodKind
  allowedGaps : List MethodKind
deriving DecidableEq, Repr

def metricsValidFor : MethodKind → MethodMetrics → Bool
  | .normal_test, .normalTest runs assertions failures errors skips nonTrivialCmd =>
      runs > 0 && assertions > 0 && failures == 0 && errors == 0 && skips == 0 && nonTrivialCmd
  | .pbt, .pbt trials accepted failures hasSeed =>
      trials > 0 && accepted > 0 && failures == 0 && hasSeed
  | .model_check, .modelCheck statesExplored completed modelHashBound =>
      statesExplored > 0 && completed && modelHashBound
  | .theorem, .theoremProof axiomsClean kernelVerified statementBound =>
      axiomsClean && kernelVerified && statementBound
  | .contract_test, .contractTest casesExecuted failures =>
      casesExecuted > 0 && failures == 0
  | .differential, .differential casesExecuted disagreements =>
      casesExecuted > 0 && disagreements == 0
  | _, _ => false

def evidenceValid (prop : PropertyPlan) (req : MethodKind) (ev : TypedEvidence) : Bool :=
  (ev.methodKind == req) &&
  (ev.propertyId == prop.id) &&
  (ev.specHash == prop.specHash) &&
  (ev.subjectHash == prop.subjectHash) &&
  (ev.artifactHash == ev.actualArtifactHash) &&
  (ev.result == .passed) &&
  metricsValidFor req ev.metrics

def hasValidEvidence (prop : PropertyPlan) (req : MethodKind) (evidences : List TypedEvidence) : Bool :=
  evidences.any (fun ev => evidenceValid prop req ev)

def propertyStrictComplete (prop : PropertyPlan) (evidences : List TypedEvidence) : Bool :=
  prop.requiredMethods.all (fun req => hasValidEvidence prop req evidences)

def hasNoDupIds : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDupIds xs

def strictClosurePassed (plans : List PropertyPlan) (evidences : List TypedEvidence) : Bool :=
  !plans.isEmpty &&
  hasNoDupIds (plans.map (·.id)) &&
  plans.all (fun prop => propertyStrictComplete prop evidences)

/-- No silent promotion: evidence of a different method kind can never satisfy `req`. -/
theorem no_silent_promotion (prop : PropertyPlan) (req : MethodKind) (ev : TypedEvidence)
    (hDiff : ev.methodKind ≠ req) :
    evidenceValid prop req ev = false := by
  unfold evidenceValid
  have hBeq : (ev.methodKind == req) = false := beq_false_of_ne hDiff
  simp [hBeq]

/-- Cross-property evidence reuse is rejected (Counterexample B). -/
theorem cross_property_reuse_rejected (prop : PropertyPlan) (req : MethodKind) (ev : TypedEvidence)
    (hDiff : ev.propertyId ≠ prop.id) :
    evidenceValid prop req ev = false := by
  unfold evidenceValid
  have hBeq : (ev.propertyId == prop.id) = false := beq_false_of_ne hDiff
  simp [hBeq]

/-- Tampered artifact content is rejected (Counterexample C). -/
theorem tampered_artifact_rejected (prop : PropertyPlan) (req : MethodKind) (ev : TypedEvidence)
    (hDiff : ev.artifactHash ≠ ev.actualArtifactHash) :
    evidenceValid prop req ev = false := by
  unfold evidenceValid
  have hBeq : (ev.artifactHash == ev.actualArtifactHash) = false := beq_false_of_ne hDiff
  simp [hBeq]

/-- Stale subject hash is rejected. -/
theorem stale_subject_rejected (prop : PropertyPlan) (req : MethodKind) (ev : TypedEvidence)
    (hDiff : ev.subjectHash ≠ prop.subjectHash) :
    evidenceValid prop req ev = false := by
  unfold evidenceValid
  have hBeq : (ev.subjectHash == prop.subjectHash) = false := beq_false_of_ne hDiff
  simp [hBeq]

/-- Non-passed execution results (failed, skipped, timeout, unknown, incomplete, not_run)
never satisfy evidence validity. -/
theorem non_passed_result_rejected (prop : PropertyPlan) (req : MethodKind) (ev : TypedEvidence)
    (hNotPassed : ev.result ≠ .passed) :
    evidenceValid prop req ev = false := by
  unfold evidenceValid
  have hBeq : (ev.result == .passed) = false := beq_false_of_ne hNotPassed
  simp [hBeq]

/-- Soundness of guarantee promotion: if `evidenceValid` returns true, every binding
(method kind, property ID, spec hash, subject hash, artifact digest, passed result,
and method-specific metrics) holds. -/
theorem passed_evidence_soundness (prop : PropertyPlan) (req : MethodKind) (ev : TypedEvidence)
    (hValid : evidenceValid prop req ev = true) :
    ev.methodKind = req ∧
    ev.propertyId = prop.id ∧
    ev.specHash = prop.specHash ∧
    ev.subjectHash = prop.subjectHash ∧
    ev.artifactHash = ev.actualArtifactHash ∧
    ev.result = .passed ∧
    metricsValidFor req ev.metrics = true := by
  unfold evidenceValid at hValid
  simp only [Bool.and_eq_true, beq_iff_eq] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- A theorem proof cannot replace an implementation test (`normal_test`). -/
theorem theorem_cannot_replace_normal_test (prop : PropertyPlan) (ev : TypedEvidence)
    (hThm : ev.methodKind = .theorem) :
    methodScope ev.methodKind ≠ methodScope .normal_test ∧
    evidenceValid prop .normal_test ev = false := by
  constructor
  · rw [hThm]; decide
  · apply no_silent_promotion
    rw [hThm]; decide

/-- Incomplete, unknown, or missing required method evidence blocks strict closure. -/
theorem incomplete_or_unknown_blocks_closure (plans : List PropertyPlan)
    (evidences : List TypedEvidence) (prop : PropertyPlan) (req : MethodKind)
    (hInPlans : prop ∈ plans)
    (hReq : req ∈ prop.requiredMethods)
    (hNoValid : ∀ ev ∈ evidences, evidenceValid prop req ev = false) :
    strictClosurePassed plans evidences = false := by
  unfold strictClosurePassed
  cases hClose : plans.all (fun p => propertyStrictComplete p evidences) with
  | false => simp
  | true =>
    exfalso
    have hProp : propertyStrictComplete prop evidences = true :=
      List.all_eq_true.mp hClose prop hInPlans
    have hHas : hasValidEvidence prop req evidences = true :=
      List.all_eq_true.mp hProp req hReq
    rcases List.any_eq_true.mp hHas with ⟨ev, hEvMem, hEvValid⟩
    have hFalse := hNoValid ev hEvMem
    rw [hFalse] at hEvValid
    contradiction

theorem hasNoDupIds_iff_nodup : ∀ (xs : List String), hasNoDupIds xs = true ↔ xs.Nodup
  | [] => by simp [hasNoDupIds]
  | x :: xs => by
    simp only [hasNoDupIds, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    have hMem : xs.contains x = false ↔ x ∉ xs := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
    rw [hMem]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hasNoDupIds_iff_nodup xs).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (hasNoDupIds_iff_nodup xs).mpr h2⟩⟩

/-- Duplicate property IDs block strict closure (Counterexample D). -/
theorem duplicate_property_ids_block_closure (plans : List PropertyPlan)
    (evidences : List TypedEvidence)
    (hDup : ¬ (plans.map (·.id)).Nodup) :
    strictClosurePassed plans evidences = false := by
  unfold strictClosurePassed
  have hFalse : hasNoDupIds (plans.map (·.id)) = false := by
    cases h : hasNoDupIds (plans.map (·.id)) with
    | false => rfl
    | true => exact absurd ((hasNoDupIds_iff_nodup _).mp h) hDup
  simp [hFalse]

/-- Strict closure supplies a bound witness for every declared obligation.
The caller remains responsible for choosing the required methods and collecting real evidence. -/
theorem strict_closure_evidence_soundness (plans : List PropertyPlan)
    (records : List TypedEvidence) (passed : strictClosurePassed plans records = true) :
    plans ≠ [] ∧ (plans.map (·.id)).Nodup ∧
      ∀ p ∈ plans, ∀ m ∈ p.requiredMethods, ∃ e ∈ records,
        e.methodKind = m ∧ e.propertyId = p.id ∧ e.specHash = p.specHash ∧
        e.subjectHash = p.subjectHash ∧ e.artifactHash = e.actualArtifactHash ∧
        e.result = .passed ∧ metricsValidFor m e.metrics = true := by
  simp only [strictClosurePassed, Bool.and_eq_true] at passed
  obtain ⟨⟨nonempty, unique⟩, complete⟩ := passed
  refine ⟨?_, (hasNoDupIds_iff_nodup _).mp unique, ?_⟩
  · intro empty
    simp [empty] at nonempty
  · intro p hp m hm
    have allMethods : propertyStrictComplete p records = true :=
      List.all_eq_true.mp complete p hp
    have found : hasValidEvidence p m records = true :=
      List.all_eq_true.mp allMethods m hm
    obtain ⟨e, member, valid⟩ := List.any_eq_true.mp found
    exact ⟨e, member, passed_evidence_soundness p m e valid⟩

/-- Expose the concrete metrics of each required witness independently of the Boolean
validator. These are claims about the supplied records, not the origin of their contents. -/
theorem strict_closure_metric_witness (plans : List PropertyPlan) (records : List TypedEvidence)
    (passed : strictClosurePassed plans records = true) (p : PropertyPlan) (hp : p ∈ plans)
    (m : MethodKind) (hm : m ∈ p.requiredMethods) :
    ∃ e ∈ records, e.methodKind = m ∧ e.propertyId = p.id ∧ e.specHash = p.specHash ∧
      e.subjectHash = p.subjectHash ∧ e.artifactHash = e.actualArtifactHash ∧
      e.result = .passed ∧
      match m, e.metrics with
      | .normal_test, .normalTest runs assertions failures errors skips cmd =>
        0 < runs ∧ 0 < assertions ∧ failures = 0 ∧ errors = 0 ∧ skips = 0 ∧ cmd = true
      | .pbt, .pbt trials accepted failures seed =>
        0 < trials ∧ 0 < accepted ∧ failures = 0 ∧ seed = true
      | .model_check, .modelCheck states complete bound =>
        0 < states ∧ complete = true ∧ bound = true
      | .theorem, .theoremProof clean verified bound =>
        clean = true ∧ verified = true ∧ bound = true
      | .contract_test, .contractTest count failures => 0 < count ∧ failures = 0
      | .differential, .differential count disagreements => 0 < count ∧ disagreements = 0
      | _, _ => False := by
  obtain ⟨e, member, kind, id, spec, subject, artifact, result, valid⟩ :=
    (strict_closure_evidence_soundness plans records passed).2.2 p hp m hm
  refine ⟨e, member, kind, id, spec, subject, artifact, result, ?_⟩
  generalize e.metrics = metrics at valid ⊢
  cases m <;> cases metrics <;> simp_all only [metricsValidFor, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.false_eq_true, and_assoc, true_and]

end Rails.VerificationPortfolio
