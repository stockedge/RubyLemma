namespace Rails.EvidenceGraph

inductive NodeKind where
  | requirement
  | spec
  | test
  | code
  | contract
  | proof
  | counterexample
deriving DecidableEq, Repr

structure NodeId where
  kind : NodeKind
  localId : String
deriving DecidableEq, Repr

inductive EdgeKind where
  | requirement_dependency
  | spec_requirement
  | test_spec
  | code_test
  | contract_spec
  | contract_code
  | proof_spec
  | proof_contract
  | counterexample_spec
  | counterexample_requirement
deriving DecidableEq, Repr

def allowedSourceKind : EdgeKind → NodeKind
  | .requirement_dependency => .requirement
  | .spec_requirement => .spec
  | .test_spec => .test
  | .code_test => .code
  | .contract_spec => .contract
  | .contract_code => .contract
  | .proof_spec => .proof
  | .proof_contract => .proof
  | .counterexample_spec => .counterexample
  | .counterexample_requirement => .counterexample

def allowedTargetKind : EdgeKind → NodeKind
  | .requirement_dependency => .requirement
  | .spec_requirement => .requirement
  | .test_spec => .spec
  | .code_test => .test
  | .contract_spec => .spec
  | .contract_code => .code
  | .proof_spec => .spec
  | .proof_contract => .contract
  | .counterexample_spec => .spec
  | .counterexample_requirement => .requirement

inductive ArtifactStatus where
  | present
  | missing
  | drift
  | external
  | unverified
deriving DecidableEq, Repr

inductive ApprovalStatus where
  | verifiedApproved
  | unverifiedClaim
  | inferredHypothesis
  | revoked
  | stale
  | notApplicable
deriving DecidableEq, Repr

inductive SupportStatus where
  | verifiedSupport
  | declaredOnly
  | mismatchedSubject
  | unverified
deriving DecidableEq, Repr

structure Node where
  id : NodeId
  artifactStatus : ArtifactStatus
  approvalStatus : ApprovalStatus
deriving DecidableEq, Repr

structure Edge where
  edgeId : String
  fromId : NodeId
  toId : NodeId
  kind : EdgeKind
  supportStatus : SupportStatus
deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  edges : List Edge
deriving DecidableEq, Repr

/-- Positive-length reachability in a directed graph. -/
inductive ReachablePos (g : Graph) : NodeId → NodeId → Prop where
  | step {e : Edge} : e ∈ g.edges → ReachablePos g e.fromId e.toId
  | trans {u v w : NodeId} : ReachablePos g u v → ReachablePos g v w → ReachablePos g u w

def Acyclic (g : Graph) : Prop :=
  ∀ u : NodeId, ¬ ReachablePos g u u

def nodeExists (g : Graph) (nid : NodeId) : Prop :=
  ∃ n ∈ g.nodes, n.id = nid

def GraphValid (g : Graph) : Prop :=
  (g.nodes.map (·.id)).Nodup ∧
  (g.edges.map (·.edgeId)).Nodup ∧
  (∀ e ∈ g.edges,
    e.fromId.kind = allowedSourceKind e.kind ∧
    e.toId.kind = allowedTargetKind e.kind ∧
    nodeExists g e.fromId ∧
    nodeExists g e.toId) ∧
  Acyclic g ∧
  (∀ n ∈ g.nodes, n.artifactStatus = .present) ∧
  (∀ e ∈ g.edges, e.supportStatus ≠ .mismatchedSubject) ∧
  (∀ n ∈ g.nodes, n.id.kind = .requirement → n.approvalStatus = .verifiedApproved)

/-- Approved intent includes ONLY nodes with verified cryptographic approval. -/
def approvedIntent (g : Graph) : List NodeId :=
  (g.nodes.filter (fun n => n.approvalStatus == .verifiedApproved)).map (·.id)

/-- Verified support edges are strictly separated from declared-only or mismatched edges. -/
def verifiedSupportEdges (g : Graph) : List Edge :=
  g.edges.filter (fun e => e.supportStatus == .verifiedSupport)

/-- Bidirectional reverse edges preserve the exact `edgeId`. -/
def reverseEdge (e : Edge) : Edge :=
  { e with fromId := e.toId, toId := e.fromId }

def backwardEdges (g : Graph) : List Edge :=
  g.edges.map reverseEdge

/-- Effective approval requires the node itself and every reachable requirement dependency
to hold `verifiedApproved`. -/
def effectiveApproval (g : Graph) (u : NodeId) : Prop :=
  (∃ n ∈ g.nodes, n.id = u ∧ n.approvalStatus = .verifiedApproved) ∧
  ∀ v, ReachablePos g u v →
    ∀ m ∈ g.nodes, m.id = v → m.id.kind = .requirement → m.approvalStatus = .verifiedApproved

/-- Helper: if `(xs.map f).Nodup` and `a, b ∈ xs` with `f a = f b`, then `a = b`. -/
theorem eq_of_map_nodup {α β : Type} {f : α → β} {xs : List α}
    (hNodup : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hEq : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotMem, hRestNodup⟩
    rcases List.mem_cons.mp ha with rfl | haRest
    · rcases List.mem_cons.mp hb with rfl | hbRest
      · rfl
      · exfalso
        apply hNotMem
        rw [hEq]
        exact List.mem_map.mpr ⟨b, hbRest, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hbRest
      · exfalso
        apply hNotMem
        rw [← hEq]
        exact List.mem_map.mpr ⟨a, haRest, rfl⟩
      · exact ih hRestNodup haRest hbRest

/-- 41.R1 / 41.R5: In a valid graph, every edge resolves to a UNIQUE target node
whose kind matches `allowedTargetKind e.kind` (eliminating Counterexamples A and B). -/
theorem unique_typed_resolution (g : Graph) (hValid : GraphValid g) (e : Edge) (he : e ∈ g.edges) :
    ∃ n ∈ g.nodes, n.id = e.toId ∧ n.id.kind = allowedTargetKind e.kind ∧
      ∀ m ∈ g.nodes, m.id = e.toId → m = n := by
  rcases hValid with ⟨hNodup, _, hEdges, _, _, _, _⟩
  rcases hEdges e he with ⟨_, hTargetKind, _, ⟨n, hnMem, hnId⟩⟩
  refine ⟨n, hnMem, hnId, by rw [hnId]; exact hTargetKind, ?_⟩
  intro m hmMem hmId
  exact eq_of_map_nodup hNodup hmMem hnMem (hmId.trans hnId.symm)

/-- 41.R1 / 41.R5: A valid graph has no self-loops. -/
theorem valid_graph_no_self_loop (g : Graph) (hValid : GraphValid g) (e : Edge) (he : e ∈ g.edges) :
    e.fromId ≠ e.toId := by
  intro hEq
  rcases hValid with ⟨_, _, _, hAcyclic, _, _, _⟩
  have hReach : ReachablePos g e.fromId e.fromId := by
    rw [hEq]
    exact ReachablePos.step he |> fun h => by rwa [hEq] at h
  exact hAcyclic e.fromId hReach

/-- 41.R3 / 41.R5: Nodes with unverified claims, inferred hypotheses, revoked, or stale
approvals are NEVER included in `approvedIntent` (eliminating Counterexample C). -/
theorem approved_intent_excludes_unverified (g : Graph) (n : Node)
    (hNodup : (g.nodes.map (·.id)).Nodup)
    (hMem : n ∈ g.nodes)
    (hNotVerified : n.approvalStatus ≠ .verifiedApproved) :
    n.id ∉ approvedIntent g := by
  intro hIn
  unfold approvedIntent at hIn
  rcases List.mem_map.mp hIn with ⟨m, hmFilt, hmId⟩
  rcases List.mem_filter.mp hmFilt with ⟨hmMem, hmApp⟩
  have hmEq : m = n := eq_of_map_nodup hNodup hmMem hMem hmId
  subst hmEq
  simp only [beq_iff_eq] at hmApp
  exact hNotVerified hmApp

/-- 41.R2 / 41.R5: An external unverified artifact node cannot appear in a valid graph. -/
theorem external_node_invalidates_graph (g : Graph) (n : Node)
    (hMem : n ∈ g.nodes) (hExt : n.artifactStatus = .external) :
    ¬ GraphValid g := by
  intro hValid
  rcases hValid with ⟨_, _, _, _, hPresent, _, _⟩
  have hP := hPresent n hMem
  rw [hExt] at hP
  contradiction

/-- 41.R2 / 41.R5: A mismatched-subject edge cannot appear in a valid graph (Counterexample D). -/
theorem mismatched_support_invalidates_graph (g : Graph) (e : Edge)
    (hMem : e ∈ g.edges) (hMis : e.supportStatus = .mismatchedSubject) :
    ¬ GraphValid g := by
  intro hValid
  rcases hValid with ⟨_, _, _, _, _, hNoMis, _⟩
  exact hNoMis e hMem hMis

/-- 41.R2 / 41.R5: Declared-only links are never promoted into `verifiedSupportEdges`. -/
theorem declared_only_not_verified_support (g : Graph) (e : Edge)
    (hDecl : e.supportStatus = .declaredOnly) :
    e ∉ verifiedSupportEdges g := by
  intro hIn
  unfold verifiedSupportEdges at hIn
  rcases List.mem_filter.mp hIn with ⟨_, hVer⟩
  simp only [beq_iff_eq, hDecl] at hVer
  contradiction

/-- 41.R3 / 41.R5: Approval propagation — if a reachable requirement dependency is revoked
or stale, effective approval fails. -/
theorem approval_propagation_blocks_revoked_dependency (g : Graph) (u v : NodeId) (m : Node)
    (hReach : ReachablePos g u v)
    (hmMem : m ∈ g.nodes) (hmId : m.id = v) (hmKind : m.id.kind = .requirement)
    (hmNotApproved : m.approvalStatus ≠ .verifiedApproved) :
    ¬ effectiveApproval g u := by
  rintro ⟨_, hDep⟩
  exact hmNotApproved (hDep v hReach m hmMem hmId hmKind)

/-- 41.R4: Backward edges preserve the exact same `edgeId` list as forward edges. -/
theorem backward_edges_preserve_edgeIds (g : Graph) :
    (backwardEdges g).map (·.edgeId) = g.edges.map (·.edgeId) := by
  unfold backwardEdges
  rw [List.map_map]
  rfl

end Rails.EvidenceGraph
