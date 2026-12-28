import Std

/-!
W197: Complex Rails 8 ActiveRecord relational patterns and an honest external
evaluation gate.

Formalized patterns:

* `has_many :through` join-table composition (User -> Membership -> Project).
* Polymorphic association disjoint-type dispatch (Order vs Invoice comments
  never collide even with identical numeric IDs).
* Chained ActiveRecord scopes satisfying logical conjunction.
* Custom `GROUP BY ... HAVING sum >= threshold` filtering soundness.
* Honest external evaluation gate: unrun live AI comparison or human study can
  never claim `measured = true` or `proved = true`.
* Unseen Rails applications without an explicit specification remain `unknown`
  and are never normatively approved.

All syntax in this file is pure ASCII.
-/

namespace FrontierRailsEval

/-- SHA256 digest of the fixed unseen Rails benchmark dataset. -/
def expectedBenchmarkDigest : String :=
  "a5711c28abe38d0b1d475bfd9e7baf30a171000e921f746cc5b30df5c861498a"

/-! ### (a) has_many :through join-table composition -/

structure User where
  id : Nat
  deriving Repr, BEq, DecidableEq

structure Project where
  id : Nat
  deriving Repr, BEq, DecidableEq

structure Membership where
  userId : Nat
  projectId : Nat
  deriving Repr, BEq, DecidableEq

structure RelationalDb where
  users : List User
  projects : List Project
  memberships : List Membership
  deriving Repr, BEq, DecidableEq

/-- Rails `has_many :projects, through: :memberships` query semantics.
A project is returned for a user iff a membership row links the user to that
project AND the project row exists in the projects table. -/
def throughProjects (db : RelationalDb) (u : User) : List Project :=
  db.projects.filter (fun p =>
    db.memberships.any (fun m =>
      decide (m.userId = u.id) && decide (m.projectId = p.id)))

/-- Theorem 1: join-table composition is sound and complete with respect to
a join record linking `u` to `p` together with project existence. -/
theorem has_many_through_join_composition_sound
    (db : RelationalDb) (u : User) (p : Project) :
    List.Mem p (throughProjects db u) <->
      (exists m : Membership,
        List.Mem m db.memberships /\
        m.userId = u.id /\
        m.projectId = p.id) /\
      List.Mem p db.projects := by
  unfold throughProjects
  constructor
  case mp =>
    intro h
    have hfilter := List.mem_filter.mp h
    have hp : List.Mem p db.projects := hfilter.1
    have hAny :
        List.any db.memberships
          (fun m => decide (m.userId = u.id) && decide (m.projectId = p.id)) = true :=
      hfilter.2
    rw [List.any_eq_true] at hAny
    cases hAny with
    | intro m hmAnd =>
      have hm : List.Mem m db.memberships := hmAnd.1
      have hpred := hmAnd.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact And.intro
        (Exists.intro m (And.intro hm (And.intro hpred.1 hpred.2)))
        hp
  case mpr =>
    intro h
    have hp : List.Mem p db.projects := h.2
    have hwitness := h.1
    cases hwitness with
    | intro m hmAnd =>
      have hm : List.Mem m db.memberships := hmAnd.1
      have hmu : m.userId = u.id := hmAnd.2.1
      have hmp : m.projectId = p.id := hmAnd.2.2
      refine List.mem_filter.mpr (And.intro hp ?_)
      rw [List.any_eq_true]
      exact Exists.intro m (And.intro hm (by simp [hmu, hmp]))

/-! ### (b) Polymorphic association disjoint-type dispatch -/

inductive CommentableType where
  | order
  | invoice
  deriving Repr, BEq, DecidableEq

structure Comment where
  id : Nat
  commentableType : CommentableType
  commentableId : Nat
  deriving Repr, BEq, DecidableEq

/-- Rails polymorphic query `Comment.where(commentable_type: ty,
commentable_id: cid)` semantics. -/
def commentsFor
    (ty : CommentableType) (cid : Nat) (comments : List Comment) : List Comment :=
  comments.filter (fun c =>
    decide (c.commentableType = ty) && decide (c.commentableId = cid))

/-- Theorem 2: for an identical numeric ID, an Order comment never appears in
the Invoice polymorphic query result. -/
theorem polymorphic_type_disjoint_no_id_collision
    (comments : List Comment) (id : Nat) (orderComment : Comment)
    (htype : orderComment.commentableType = CommentableType.order)
    (hid : orderComment.commentableId = id) :
    orderComment.commentableId = id /\
    Not (List.Mem orderComment
      (commentsFor CommentableType.invoice id comments)) := by
  refine And.intro hid ?_
  intro hmem
  unfold commentsFor at hmem
  have hpred :
      (decide (orderComment.commentableType = CommentableType.invoice) &&
        decide (orderComment.commentableId = id)) = true :=
    (List.mem_filter.mp hmem).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  rw [htype] at hpred
  exact absurd hpred.1 (by decide)

/-! ### (c) Chained ActiveRecord scopes and conjunction -/

structure Row where
  id : Nat
  amount : Int
  active : Bool
  deriving Repr, BEq, DecidableEq

/-- A pure ActiveRecord scope `scope.where(...)`. -/
def applyScope {A : Type} (p : A -> Bool) (rows : List A) : List A :=
  rows.filter p

/-- Theorem 3: chaining two pure ActiveRecord scopes is exactly single-pass
logical conjunction. -/
theorem chained_scopes_eq_conjunction
    {A : Type} (p1 p2 : A -> Bool) (rows : List A) :
    applyScope p2 (applyScope p1 rows) =
      applyScope (fun r => p1 r && p2 r) rows := by
  unfold applyScope
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    cases h1 : p1 r <;> cases h2 : p2 r <;> simp [h1, h2, ih]

/-! ### (d) Custom GROUP BY ... HAVING sum >= threshold -/

structure GroupSum where
  groupKey : Nat
  groupSum : Int
  deriving Repr, BEq, DecidableEq

/-- Rails custom SQL `GROUP BY ... HAVING SUM(amount) >= threshold` filter. -/
def groupHavingSum (threshold : Int) (groups : List GroupSum) : List GroupSum :=
  groups.filter (fun g => decide (g.groupSum >= threshold))

/-- Theorem 4: every group returned by the HAVING threshold filter satisfies
the threshold predicate. -/
theorem group_having_threshold_sound
    (threshold : Int) (groups : List GroupSum) (g : GroupSum)
    (hg : List.Mem g (groupHavingSum threshold groups)) :
    g.groupSum >= threshold := by
  unfold groupHavingSum at hg
  have hdec : decide (g.groupSum >= threshold) = true :=
    (List.mem_filter.mp hg).2
  exact of_decide_eq_true hdec

/-! ### (e) Honest external evaluation gate -/

inductive EvalGateStatus where
  | notRun
  | measured
  | unknown
  deriving Repr, BEq, DecidableEq

inductive EvalVerdict where
  | checked
  | unknown
  | refuted
  deriving Repr, BEq, DecidableEq

structure EvalGate where
  hasLiveAiRun : Bool
  hasHumanStudy : Bool
  deriving Repr, BEq, DecidableEq

structure EvalGateResult where
  status : EvalGateStatus
  verdict : EvalVerdict
  measured : Bool
  proved : Bool
  deriving Repr, BEq, DecidableEq

/-- Honest gate: measurement/proof is claimed only when both a live AI
comparison and a human evaluation study have actually been run. -/
def evalGateStatus (gate : EvalGate) : EvalGateResult :=
  if gate.hasLiveAiRun && gate.hasHumanStudy then
    { status := EvalGateStatus.measured,
      verdict := EvalVerdict.checked,
      measured := true,
      proved := true }
  else
    { status := EvalGateStatus.notRun,
      verdict := EvalVerdict.unknown,
      measured := false,
      proved := false }

/-- Theorem 5: if the live AI comparison or human evaluation has not been run,
the gate reports `notRun` / `unknown` and never claims measured or proved. -/
theorem unrun_ai_or_human_eval_cannot_claim_measured
    (gate : EvalGate)
    (hMissing : gate.hasLiveAiRun = false \/ gate.hasHumanStudy = false) :
    (evalGateStatus gate).measured = false /\
    (evalGateStatus gate).proved = false /\
    (evalGateStatus gate).verdict = EvalVerdict.unknown /\
    ((evalGateStatus gate).status = EvalGateStatus.notRun \/
      (evalGateStatus gate).status = EvalGateStatus.unknown) := by
  cases hMissing with
  | inl hAi =>
      rw [evalGateStatus, hAi]
      simp
  | inr hHuman =>
      rw [evalGateStatus, hHuman]
      simp

/-- Explicit decision for an unseen Rails application. Normative approval is
always false; an absent explicit specification yields `unknown`. -/
structure UnseenAppDecision where
  verdict : EvalVerdict
  normativeApproved : Bool
  deriving Repr, BEq, DecidableEq

def evaluateUnseenApp (hasExplicitSpec : Bool) : UnseenAppDecision :=
  if hasExplicitSpec then
    { verdict := EvalVerdict.checked, normativeApproved := false }
  else
    { verdict := EvalVerdict.unknown, normativeApproved := false }

/-- Theorem 6: an unseen Rails application without an explicit specification
remains `unknown` and is never normatively approved. -/
theorem unseen_rails_app_without_spec_remains_unknown
    (hasExplicitSpec : Bool) (hNoSpec : hasExplicitSpec = false) :
    (evaluateUnseenApp hasExplicitSpec).verdict = EvalVerdict.unknown /\
    (evaluateUnseenApp hasExplicitSpec).normativeApproved = false := by
  rw [evaluateUnseenApp, hNoSpec]
  simp

end FrontierRailsEval
