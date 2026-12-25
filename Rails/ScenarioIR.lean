import Lean
import Rails.ApplicationWorld
import Rails.LeaveApproval
import Rails.QuintCorrespondence

namespace Rails.ScenarioIR

open Lean
open Examples.Authorization
open Examples.PaidLeave
open Rails.ApprovalWorld
open Rails.ApplicationWorld
open Rails.RequestCreation

def maxScenarioNat : Nat := 10 ^ 12

inductive Action where
  | approve (actorId requestId : Nat)
  | createRequest (requestId employeeId actorId : Nat) (key : String)
  | expectStatus (status : Nat)
  | expectUsed (used : Nat)
  deriving Repr, BEq, DecidableEq

structure Scenario where
  name : String
  total : Nat
  requestDays : Nat
  actions : List Action
  deriving Repr, BEq, DecidableEq

def requestIdSupported (id : Nat) : Bool := id == 1 || id == 2

def validKeyChar (c : Char) : Bool :=
  let code := c.toNat
  (code ≥ 'A'.toNat && code ≤ 'Z'.toNat) ||
    (code ≥ 'a'.toNat && code ≤ 'z'.toNat) ||
    (code ≥ '0'.toNat && code ≤ '9'.toNat) || c == '_' || c == '-'

def validIdempotencyKey (key : String) : Bool :=
  0 < key.length && key.length ≤ 64 && key.toList.all validKeyChar

def actionSupported : Action → Bool
  | .approve actorId requestId =>
      (actorId == 10 || actorId == 11) && requestIdSupported requestId
  | .createRequest requestId employeeId actorId key =>
      requestIdSupported requestId && employeeId == 1 && actorId == 1 &&
        validIdempotencyKey key
  | .expectStatus status => status == 200 || status == 201 || status == 403 || status == 422
  | .expectUsed used => used ≤ maxScenarioNat

def hasOperation (actions : List Action) : Bool :=
  actions.any fun
    | .approve .. => true
    | .createRequest .. => true
    | _ => false

def hasExpectation (actions : List Action) : Bool :=
  actions.any fun
    | .expectStatus .. => true
    | .expectUsed .. => true
    | _ => false

def createdRequestIds (actions : List Action) : List Nat :=
  actions.filterMap fun
    | .createRequest requestId .. => some requestId
    | _ => none

def approvalRequestIds (actions : List Action) : List Nat :=
  actions.filterMap fun
    | .approve _ requestId => some requestId
    | _ => none

def createKeyPairs (actions : List Action) : List (Nat × String) :=
  actions.filterMap fun
    | .createRequest requestId _ _ key => some (requestId, key)
    | _ => none

def compatibleKeyPairs (left : Nat × String) (pairs : List (Nat × String)) : Bool :=
  pairs.all fun right => (left.1 == right.1) == (left.2 == right.2)

def createMapConsistent : List (Nat × String) → Bool
  | [] => true
  | pair :: rest => compatibleKeyPairs pair rest && createMapConsistent rest

theorem createMapConsistent_pair_sound {pairs : List (Nat × String)}
    (hConsistent : createMapConsistent pairs = true)
    {left right : Nat × String} (hLeft : left ∈ pairs) (hRight : right ∈ pairs) :
    ((left.1 == right.1) == (left.2 == right.2)) = true := by
  induction pairs with
  | nil => simp at hLeft
  | cons head tail ih =>
      simp only [createMapConsistent, Bool.and_eq_true] at hConsistent
      rcases List.mem_cons.mp hLeft with hLeftHead | hLeftTail
      · subst left
        rcases List.mem_cons.mp hRight with hRightHead | hRightTail
        · subst right
          simp
        · have h := (List.all_eq_true.mp hConsistent.1) right hRightTail
          simpa [compatibleKeyPairs] using h
      · rcases List.mem_cons.mp hRight with hRightHead | hRightTail
        · subst right
          have h := (List.all_eq_true.mp hConsistent.1) left hLeftTail
          have hSymm : ((head.1 == left.1) == (head.2 == left.2)) =
              ((left.1 == head.1) == (left.2 == head.2)) := by
            have hId : (left.1 == head.1) = (head.1 == left.1) := by
              apply Bool.eq_iff_iff.mpr
              constructor
              · intro h
                apply beq_iff_eq.mpr
                exact Eq.symm (beq_iff_eq.mp h)
              · intro h
                apply beq_iff_eq.mpr
                exact Eq.symm (beq_iff_eq.mp h)
            have hKey : (left.2 == head.2) = (head.2 == left.2) := by
              apply Bool.eq_iff_iff.mpr
              constructor
              · intro h
                apply beq_iff_eq.mpr
                exact Eq.symm (beq_iff_eq.mp h)
              · intro h
                apply beq_iff_eq.mpr
                exact Eq.symm (beq_iff_eq.mp h)
            rw [hId, hKey]
          simpa [compatibleKeyPairs, hSymm] using h
        · exact ih hConsistent.2 hLeftTail hRightTail

def collectFixtureRequestIds (created : List Nat) (requested accumulated : List Nat) :
    List Nat :=
  match requested with
  | [] => accumulated
  | requestId :: rest =>
      if requestId ∈ created ∨ requestId ∈ accumulated then
        collectFixtureRequestIds created rest accumulated
      else
        collectFixtureRequestIds created rest (accumulated ++ [requestId])

theorem collectFixtureRequestIds_preserves_accumulated
    (created requested accumulated : List Nat) :
    ∀ id, id ∈ accumulated → id ∈ collectFixtureRequestIds created requested accumulated := by
  induction requested generalizing accumulated with
  | nil =>
      intro id hId
      simp [collectFixtureRequestIds, hId]
  | cons requestId rest ih =>
      intro id hId
      by_cases hSeen : requestId ∈ created ∨ requestId ∈ accumulated
      · simpa [collectFixtureRequestIds, hSeen] using ih accumulated id hId
      · simpa [collectFixtureRequestIds, hSeen] using
          ih (accumulated ++ [requestId]) id (List.mem_append_left _ hId)

theorem collectFixtureRequestIds_contains_requested_not_created
    (created requested accumulated : List Nat) :
    ∀ id, id ∈ requested → id ∉ created →
      id ∈ collectFixtureRequestIds created requested accumulated := by
  induction requested generalizing accumulated with
  | nil =>
      intro id hId _
      simp at hId
  | cons requestId rest ih =>
      intro id hId hNotCreated
      rcases List.mem_cons.mp hId with hSame | hRest
      · subst id
        by_cases hSeen : requestId ∈ created ∨ requestId ∈ accumulated
        · rcases hSeen with hCreated | hAccumulated
          · exact False.elim (hNotCreated hCreated)
          · simpa only [collectFixtureRequestIds, ite_eq_left (Or.inr hAccumulated)] using
              collectFixtureRequestIds_preserves_accumulated created rest accumulated
                requestId hAccumulated
        · have hAppended : requestId ∈ accumulated ++ [requestId] := by simp
          simpa only [collectFixtureRequestIds, ite_eq_right hSeen] using
            collectFixtureRequestIds_preserves_accumulated created rest
              (accumulated ++ [requestId]) requestId hAppended
      · by_cases hSeen : requestId ∈ created ∨ requestId ∈ accumulated
        · simpa [collectFixtureRequestIds, hSeen] using
            ih accumulated id hRest hNotCreated
        · simpa [collectFixtureRequestIds, hSeen] using
            ih (accumulated ++ [requestId]) id hRest hNotCreated

theorem collectFixtureRequestIds_preserves_disjoint (created requested accumulated : List Nat)
    (hAccumulated : ∀ id, id ∈ accumulated → id ∉ created) :
    ∀ id, id ∈ collectFixtureRequestIds created requested accumulated → id ∉ created := by
  induction requested generalizing accumulated with
  | nil =>
      intro id hMem
      exact hAccumulated id hMem
  | cons requestId rest ih =>
      intro id hMem
      simp only [collectFixtureRequestIds] at hMem
      by_cases hSeen : requestId ∈ created ∨ requestId ∈ accumulated
      · have hMem' : id ∈ collectFixtureRequestIds created rest accumulated := by
          simpa [hSeen] using hMem
        exact ih accumulated hAccumulated id hMem'
      · have hRequestNotCreated : requestId ∉ created := by
          intro h
          exact hSeen (Or.inl h)
        have hRequestNotAccumulated : requestId ∉ accumulated := by
          intro h
          exact hSeen (Or.inr h)
        have hExtended : ∀ candidate, candidate ∈ accumulated ++ [requestId] →
            candidate ∉ created := by
          intro candidate hCandidate
          rcases List.mem_append.mp hCandidate with hOld | hNew
          · exact hAccumulated candidate hOld
          · have hEq := List.mem_singleton.mp hNew
            subst candidate
            exact hRequestNotCreated
        have hMem' : id ∈ collectFixtureRequestIds created rest
            (accumulated ++ [requestId]) := by
          simpa [hSeen] using hMem
        exact ih (accumulated ++ [requestId]) hExtended id hMem'

def fixtureRequestIds (actions : List Action) : List Nat :=
  collectFixtureRequestIds (createdRequestIds actions) (approvalRequestIds actions) []

theorem approval_request_without_create_is_fixture
    (actions : List Action) (requestId : Nat)
    (hApproval : requestId ∈ approvalRequestIds actions)
    (hNotCreated : requestId ∉ createdRequestIds actions) :
    requestId ∈ fixtureRequestIds actions := by
  exact collectFixtureRequestIds_contains_requested_not_created
    (createdRequestIds actions) (approvalRequestIds actions) [] requestId hApproval
    hNotCreated

def fixtureKeysConsistent (actions : List Action) : Bool :=
  (fixtureRequestIds actions).all fun fixtureId =>
    (createKeyPairs actions).all fun pair => pair.2 != s!"fixture-{fixtureId}"

theorem fixtureKeysConsistent_disjoint (actions : List Action)
    (hConsistent : fixtureKeysConsistent actions = true)
    {fixtureId : Nat} (hFixture : fixtureId ∈ fixtureRequestIds actions)
    {pair : Nat × String} (hPair : pair ∈ createKeyPairs actions) :
    pair.2 ≠ s!"fixture-{fixtureId}" := by
  have hFixtureAll := (List.all_eq_true.mp hConsistent) fixtureId hFixture
  have hPairNotEq := (List.all_eq_true.mp hFixtureAll) pair hPair
  intro hEq
  simp [hEq] at hPairNotEq

theorem fixtureRequestIds_disjoint_createdRequestIds (actions : List Action)
    {requestId : Nat} (hFixture : requestId ∈ fixtureRequestIds actions) :
    requestId ∉ createdRequestIds actions := by
  have hCollect := collectFixtureRequestIds_preserves_disjoint
    (createdRequestIds actions) (approvalRequestIds actions) []
    (by intro id hMem; simp at hMem) requestId hFixture
  exact hCollect

theorem createKeyPair_mem_createdRequestIds (actions : List Action)
    {requestId : Nat} {key : String}
    (hPair : (requestId, key) ∈ createKeyPairs actions) :
    requestId ∈ createdRequestIds actions := by
  rcases List.mem_filterMap.mp hPair with ⟨action, hAction, hMapped⟩
  cases action with
  | approve actorId targetId => simp at hMapped
  | createRequest targetId employeeId actorId targetKey =>
      rcases hMapped with ⟨rfl, rfl⟩
      unfold createdRequestIds
      apply List.mem_filterMap.mpr
      exact ⟨.createRequest requestId employeeId actorId key, hAction, rfl⟩
  | expectStatus status => simp at hMapped
  | expectUsed used => simp at hMapped

def chronologyValid (future createdSeen : List Nat) (seenOperation : Bool) :
    List Action → Bool
  | [] => seenOperation
  | .approve _ requestId :: rest =>
      (!(future.contains requestId) || createdSeen.contains requestId) &&
        chronologyValid future createdSeen true rest
  | .createRequest requestId .. :: rest =>
      chronologyValid future (requestId :: createdSeen) true rest
  | .expectStatus .. :: rest =>
      seenOperation && chronologyValid future createdSeen seenOperation rest
  | .expectUsed .. :: rest =>
      seenOperation && chronologyValid future createdSeen seenOperation rest

/-- The IDs seen by `chronologyValid` after traversing a prefix. Creates are
    prepended, matching the validator's recursive accumulator. -/
def chronologySeenAfter : List Action → List Nat → List Nat
  | [], seen => seen
  | .createRequest requestId .. :: rest, seen =>
      chronologySeenAfter rest (requestId :: seen)
  | _ :: rest, seen => chronologySeenAfter rest seen

theorem chronologySeenAfter_mem (actions : List Action) (seen : List Nat)
    (requestId : Nat) :
    requestId ∈ chronologySeenAfter actions seen ↔
      requestId ∈ seen ∨ requestId ∈ createdRequestIds actions := by
  induction actions generalizing seen with
  | nil => simp [chronologySeenAfter, createdRequestIds]
  | cons action rest ih =>
      cases action with
      | createRequest createdId employeeId actorId key =>
          simp [chronologySeenAfter, createdRequestIds, ih, or_assoc, or_left_comm]
      | approve actorId approvedId =>
          simpa [chronologySeenAfter, createdRequestIds] using ih seen
      | expectStatus status =>
          simpa [chronologySeenAfter, createdRequestIds] using ih seen
      | expectUsed used =>
          simpa [chronologySeenAfter, createdRequestIds] using ih seen

/-- Chronology only tests membership in `createdSeen`, so accumulator order
    does not affect its result. -/
theorem chronologyValid_congr_seen (future : List Nat) (seenLeft seenRight : List Nat)
    (seenOperation : Bool) (actions : List Action)
    (hSeen : ∀ requestId, requestId ∈ seenLeft ↔ requestId ∈ seenRight) :
    chronologyValid future seenLeft seenOperation actions =
      chronologyValid future seenRight seenOperation actions := by
  induction actions generalizing seenLeft seenRight seenOperation with
  | nil => rfl
  | cons action rest ih =>
      cases action with
      | approve actorId requestId =>
          have hContains : seenLeft.contains requestId = seenRight.contains requestId := by
            simpa [List.contains_iff_mem] using hSeen requestId
          simp only [chronologyValid]
          rw [hContains, ih seenLeft seenRight true hSeen]
      | createRequest requestId employeeId actorId key =>
          simp only [chronologyValid]
          rw [ih (requestId :: seenLeft) (requestId :: seenRight) true (by
            intro seenId
            simp [hSeen seenId])]
      | expectStatus status =>
          simp only [chronologyValid]
          rw [ih seenLeft seenRight seenOperation hSeen]
      | expectUsed used =>
          simp only [chronologyValid]
          rw [ih seenLeft seenRight seenOperation hSeen]

/-- A successful whole chronology check can be resumed at any approve
    position after consuming its prefix. -/
theorem chronologyValid_suffix_at_approval
    (future initialSeen : List Nat) (seenOperation : Bool) (prior : List Action)
    (actorId requestId : Nat) (rest : List Action)
    (hValid : chronologyValid future initialSeen seenOperation
      (prior ++ (.approve actorId requestId :: rest)) = true) :
    chronologyValid future (chronologySeenAfter prior initialSeen) true
      (.approve actorId requestId :: rest) = true := by
  induction prior generalizing initialSeen seenOperation with
  | nil => simpa [chronologyValid, chronologySeenAfter] using hValid
  | cons action priorTail ih =>
      cases action with
      | approve previousActor previousId =>
          have hParts :
              ((!(future.contains previousId) || initialSeen.contains previousId) = true) ∧
              chronologyValid future initialSeen true
                (priorTail ++ (.approve actorId requestId :: rest)) = true := by
            simpa [List.cons_append, chronologyValid, Bool.and_eq_true] using hValid
          exact ih initialSeen true hParts.2
      | createRequest createdId employeeId creatorId key =>
          have hTail : chronologyValid future (createdId :: initialSeen) true
              (priorTail ++ (.approve actorId requestId :: rest)) = true := by
            simpa [List.cons_append, chronologyValid] using hValid
          simpa [chronologySeenAfter] using ih (createdId :: initialSeen) true hTail
      | expectStatus expected =>
          have hParts : seenOperation = true ∧ chronologyValid future initialSeen seenOperation
              (priorTail ++ (.approve actorId requestId :: rest)) = true := by
            simpa [List.cons_append, chronologyValid, Bool.and_eq_true] using hValid
          exact ih initialSeen seenOperation hParts.2
      | expectUsed expected =>
          have hParts : seenOperation = true ∧ chronologyValid future initialSeen seenOperation
              (priorTail ++ (.approve actorId requestId :: rest)) = true := by
            simpa [List.cons_append, chronologyValid, Bool.and_eq_true] using hValid
          exact ih initialSeen seenOperation hParts.2

/-- If a request is created somewhere in the scenario, an approval of it is
    permitted only after a create for that request has appeared in the prefix.
    This is the structural chronology fact needed to establish that the
    lowerer's approval action has a seeded or previously created request row. -/
theorem chronologyValid_approval_requires_prior_create
    (future createdSeen : List Nat) (actorId requestId : Nat) (rest : List Action)
    (hValid : chronologyValid future createdSeen true
      (.approve actorId requestId :: rest) = true)
    (hFuture : requestId ∈ future) :
    requestId ∈ createdSeen := by
  simp only [chronologyValid, Bool.and_eq_true] at hValid
  have hFutureContains : future.contains requestId = true := by
    simp [hFuture]
  rw [hFutureContains] at hValid
  simp only [Bool.not_true, Bool.false_or] at hValid
  simpa [List.contains_iff_mem] using hValid.1

/-- Under valid scenario chronology, an approval's request is either created
    earlier in the scenario or is one of the approval-only fixture IDs seeded
    in the initial state. -/
theorem chronologyValid_approval_has_prior_create_or_fixture
    (actions : List Action) (createdSeen : List Nat) (actorId requestId : Nat)
    (rest : List Action)
    (hValid : chronologyValid (createdRequestIds actions) createdSeen true
      (.approve actorId requestId :: rest) = true)
    (hApproval : Action.approve actorId requestId ∈ actions) :
    requestId ∈ createdSeen ∨ requestId ∈ fixtureRequestIds actions := by
  by_cases hCreated : requestId ∈ createdRequestIds actions
  · exact Or.inl (chronologyValid_approval_requires_prior_create
      (createdRequestIds actions) createdSeen actorId requestId rest hValid hCreated)
  · apply Or.inr
    apply approval_request_without_create_is_fixture actions requestId
    · unfold approvalRequestIds
      exact List.mem_filterMap.mpr ⟨Action.approve actorId requestId, hApproval, rfl⟩
    · exact hCreated

def semanticCreateStep (total requestDays used requestId : Nat) (key : String)
    (created : List (Nat × String)) (rejected : List Nat) :
    List (Nat × String) × List Nat :=
  if created.contains (requestId, key) then (created, rejected)
  else if used + requestDays > total then (created, requestId :: rejected)
  else ((requestId, key) :: created, rejected)

theorem semanticCreateStep_classifies_request
    (total requestDays used requestId : Nat) (key : String)
    (created : List (Nat × String)) (rejected : List Nat) :
    (∃ pair, pair ∈ (semanticCreateStep total requestDays used requestId key
      created rejected).1 ∧ pair.1 = requestId) ∨
      requestId ∈ (semanticCreateStep total requestDays used requestId key
        created rejected).2 := by
  by_cases hReplay : (requestId, key) ∈ created
  · left
    exact ⟨(requestId, key), by
      simp [semanticCreateStep, hReplay], rfl⟩
  · by_cases hOver : used + requestDays > total
    · right
      simp [semanticCreateStep, hReplay, hOver]
    · left
      exact ⟨(requestId, key), by
        simp [semanticCreateStep, hReplay, hOver], rfl⟩

theorem semanticCreateStep_preserves_pair
    (total requestDays used requestId : Nat) (key : String)
    (created : List (Nat × String)) (rejected : List Nat)
    (pair : Nat × String) (hPair : pair ∈ created) :
    pair ∈ (semanticCreateStep total requestDays used requestId key
      created rejected).1 := by
  unfold semanticCreateStep
  split
  · exact hPair
  · split
    · exact hPair
    · exact List.mem_cons_of_mem _ hPair

theorem semanticCreateStep_preserves_rejected_id
    (total requestDays used requestId rejectedId : Nat) (key : String)
    (created : List (Nat × String)) (rejected : List Nat)
    (hRejected : rejectedId ∈ rejected) :
    rejectedId ∈ (semanticCreateStep total requestDays used requestId key
      created rejected).2 := by
  unfold semanticCreateStep
  split
  · exact hRejected
  · split
    · exact List.mem_cons_of_mem _ hRejected
    · exact hRejected

def semanticSequenceWalk (total requestDays used : Nat) (approved : List Nat)
    (created : List (Nat × String)) (rejected : List Nat) : List Action → Bool
  | [] => true
  | .createRequest requestId _ _ key :: rest =>
      let (nextCreated, nextRejected) := semanticCreateStep total requestDays used
        requestId key created rejected
      semanticSequenceWalk total requestDays used approved nextCreated nextRejected rest
  | .approve actorId requestId :: rest =>
      if rejected.contains requestId then false
      else if actorId == 10 && !(approved.contains requestId) &&
          used + requestDays ≤ total then
        semanticSequenceWalk total requestDays (used + requestDays)
          (requestId :: approved) created rejected rest
      else
        semanticSequenceWalk total requestDays used approved created rejected rest
  | _ :: rest => semanticSequenceWalk total requestDays used approved created rejected rest

def semanticSequenceValid (total requestDays : Nat) (actions : List Action) : Bool :=
  semanticSequenceWalk total requestDays 0 [] [] [] actions

structure SemanticSequenceState where
  usedDays : Nat
  approvedIds : List Nat
  createdPairs : List (Nat × String)
  rejectedIds : List Nat
  deriving Repr, DecidableEq

/-- A state-returning evaluator for the semantic walk. It keeps evaluating the
    suffix after a rejected-ID violation so prefix/suffix composition has an
    explicit state result; its Boolean result remains exactly the validator's. -/
def semanticSequenceRun (total requestDays : Nat) :
    List Action → SemanticSequenceState → Bool × SemanticSequenceState
  | [], state => (true, state)
  | .createRequest requestId _ _ key :: rest, state =>
      let (nextCreated, nextRejected) := semanticCreateStep total requestDays
        state.usedDays requestId key state.createdPairs state.rejectedIds
      semanticSequenceRun total requestDays rest
        { state with
          createdPairs := nextCreated
          rejectedIds := nextRejected }
  | .approve actorId requestId :: rest, state =>
      if state.rejectedIds.contains requestId then
        let (_, finalState) := semanticSequenceRun total requestDays rest state
        (false, finalState)
      else
        let nextState := if actorId == 10 && !(state.approvedIds.contains requestId) &&
            state.usedDays + requestDays ≤ total then
          { state with
            usedDays := state.usedDays + requestDays
            approvedIds := requestId :: state.approvedIds }
        else state
        semanticSequenceRun total requestDays rest nextState
  | _ :: rest, state => semanticSequenceRun total requestDays rest state

theorem semanticSequenceRun_matches_walk (total requestDays : Nat)
    (actions : List Action) (used : Nat) (approved : List Nat)
    (created : List (Nat × String)) (rejected : List Nat) :
    (semanticSequenceRun total requestDays actions
      { usedDays := used, approvedIds := approved, createdPairs := created,
        rejectedIds := rejected }).1 =
      semanticSequenceWalk total requestDays used approved created rejected actions := by
  induction actions generalizing used approved created rejected with
  | nil => rfl
  | cons action rest ih =>
      cases action with
      | createRequest requestId employeeId actorId key =>
          simp [semanticSequenceRun, semanticSequenceWalk, ih]
      | approve actorId requestId =>
          by_cases hRejected : requestId ∈ rejected
          · simp [semanticSequenceRun, semanticSequenceWalk, hRejected]
          · by_cases hActor : actorId = 10 <;>
              by_cases hApproved : requestId ∈ approved <;>
              by_cases hWithin : used + requestDays ≤ total <;>
              simp [semanticSequenceRun, semanticSequenceWalk, hRejected,
                hActor, hApproved, hWithin, ih]
      | expectStatus status =>
          simp [semanticSequenceRun, semanticSequenceWalk, ih]
      | expectUsed usedDays =>
          simp [semanticSequenceRun, semanticSequenceWalk, ih]

/-- The state-returning semantic evaluator composes over action-list
    concatenation. Its validity flag is sticky: a rejected-ID approval in the
    prefix keeps the complete run invalid, while the final semantic state still
    reflects evaluation of the suffix. This exposes exact prefix/suffix state
    boundaries for the Rails simulation proof. -/
theorem semanticSequenceRun_append (total requestDays : Nat)
    (before suffix : List Action) (state : SemanticSequenceState) :
    semanticSequenceRun total requestDays (before ++ suffix) state =
      let (beforeValid, beforeState) := semanticSequenceRun total requestDays before state
      let (suffixValid, finalState) := semanticSequenceRun total requestDays suffix beforeState
      (beforeValid && suffixValid, finalState) := by
  induction before generalizing state with
  | nil => rfl
  | cons action rest ih =>
      cases action with
      | createRequest requestId employeeId actorId key =>
          simp only [List.cons_append, semanticSequenceRun]
          simpa [semanticSequenceRun] using
            ih { state with
              createdPairs := (semanticCreateStep total requestDays state.usedDays
                requestId key state.createdPairs state.rejectedIds).1
              rejectedIds := (semanticCreateStep total requestDays state.usedDays
                requestId key state.createdPairs state.rejectedIds).2 }
      | approve actorId requestId =>
          by_cases hRejected : requestId ∈ state.rejectedIds
          · simp [List.cons_append, semanticSequenceRun, hRejected, ih]
          · by_cases hActor : actorId = 10 <;>
              by_cases hApproved : requestId ∈ state.approvedIds <;>
              by_cases hWithin : state.usedDays + requestDays ≤ total <;>
              simp [List.cons_append, semanticSequenceRun, hRejected, hActor,
                hApproved, hWithin, ih]
      | expectStatus status =>
          simpa [List.cons_append, semanticSequenceRun] using ih state
      | expectUsed usedDays =>
          simpa [List.cons_append, semanticSequenceRun] using ih state

/-- If a complete semantic run is accepted, both sides of any action-list
    split are accepted, with the suffix starting from the exact state returned
    by the prefix run. -/
theorem semanticSequenceRun_suffix_valid_of_append
    (total requestDays : Nat) (before suffix : List Action)
    (state : SemanticSequenceState)
    (hValid : (semanticSequenceRun total requestDays (before ++ suffix) state).1 = true) :
    (semanticSequenceRun total requestDays suffix
      (semanticSequenceRun total requestDays before state).2).1 = true := by
  rw [semanticSequenceRun_append] at hValid
  have hParts : (semanticSequenceRun total requestDays before state).1 = true ∧
      (semanticSequenceRun total requestDays suffix
        (semanticSequenceRun total requestDays before state).2).1 = true := by
    simpa [Bool.and_eq_true] using hValid
  exact hParts.2

theorem semanticSequenceRun_prefix_valid_of_append
    (total requestDays : Nat) (before suffix : List Action)
    (state : SemanticSequenceState)
    (hValid : (semanticSequenceRun total requestDays (before ++ suffix) state).1 = true) :
    (semanticSequenceRun total requestDays before state).1 = true := by
  rw [semanticSequenceRun_append] at hValid
  have hParts : (semanticSequenceRun total requestDays before state).1 = true ∧
      (semanticSequenceRun total requestDays suffix
        (semanticSequenceRun total requestDays before state).2).1 = true := by
    simpa [Bool.and_eq_true] using hValid
  exact hParts.1

/-- The state update performed by the semantic walk's approval branch after
    its rejected-ID guard has passed. Approved IDs are prepended here, while
    the Rails model appends them; correspondence is therefore by membership. -/
def semanticApprovalStateStep (total requestDays used actorId requestId : Nat)
    (approved : List Nat) : Nat × List Nat :=
  if actorId == 10 && !(approved.contains requestId) &&
      used + requestDays ≤ total then
    (used + requestDays, requestId :: approved)
  else
    (used, approved)

/-- A successful semantic walk that approves an ID cannot take the rejected-ID
    failure branch; after that guard, its suffix is exactly the recursive walk
    from `semanticApprovalStateStep`'s resulting usage and approval state. -/
theorem semanticSequenceWalk_approval_step
    (total requestDays used : Nat) (approved : List Nat)
    (created : List (Nat × String)) (rejected : List Nat)
    (actorId requestId : Nat) (rest : List Action)
    (hValid : semanticSequenceWalk total requestDays used approved created rejected
      (.approve actorId requestId :: rest) = true) :
    semanticSequenceWalk total requestDays
      (semanticApprovalStateStep total requestDays used actorId requestId approved).1
      (semanticApprovalStateStep total requestDays used actorId requestId approved).2
      created rejected rest = true := by
  simp [semanticSequenceWalk] at hValid
  rcases hValid with ⟨_hNotRejected, hTail⟩
  by_cases hTake : (actorId = 10 ∧ requestId ∉ approved) ∧
      used + requestDays ≤ total
  · have hSuffix : semanticSequenceWalk total requestDays
        (used + requestDays) (requestId :: approved) created rejected rest = true := by
      simpa [hTake] using hTail
    simpa [semanticApprovalStateStep, hTake] using hSuffix
  · have hSuffix : semanticSequenceWalk total requestDays used approved
        created rejected rest = true := by
      simpa [hTake] using hTail
    simpa [semanticApprovalStateStep, hTake] using hSuffix

/-- A successful semantic suffix cannot begin by approving an ID already
    recorded as rejected by a preceding create. -/
theorem semanticSequenceWalk_approval_not_rejected
    (total requestDays used : Nat) (approved : List Nat)
    (created : List (Nat × String)) (rejected : List Nat)
    (actorId requestId : Nat) (rest : List Action)
    (hValid : semanticSequenceWalk total requestDays used approved created rejected
      (.approve actorId requestId :: rest) = true) :
    rejected.contains requestId = false := by
  cases hRejected : rejected.contains requestId with
  | false => rfl
  | true =>
      have hValid' := hValid
      simp [semanticSequenceWalk] at hValid'
      have hMem : requestId ∈ rejected := by
        simpa [List.contains_iff_mem] using hRejected
      exact False.elim (hValid'.1 hMem)

/-- Once a request ID is in the semantic walk's rejected set, no successful
    suffix may contain an approval of that ID. Creates and unrelated
    operations preserve the rejected marker until the walk reaches the
    forbidden approval. -/
theorem semanticSequenceWalk_rejected_request_cannot_be_approved
    (total requestDays used requestId : Nat) (approved : List Nat)
    (created : List (Nat × String)) (rejected : List Nat) (actions : List Action)
    (hRejected : rejected.contains requestId = true)
    (hApproval : ∃ actorId, Action.approve actorId requestId ∈ actions) :
    semanticSequenceWalk total requestDays used approved created rejected actions = false := by
  induction actions generalizing used approved created rejected with
  | nil =>
      rcases hApproval with ⟨_, hMem⟩
      simp at hMem
  | cons action rest ih =>
      rcases hApproval with ⟨actorId, hApproval⟩
      rcases List.mem_cons.mp hApproval with hHead | hTail
      · cases action with
        | approve currentActor currentRequest =>
            cases hHead
            have hRejectedProp : requestId ∈ rejected := by
              simpa [List.contains_iff_mem] using hRejected
            simp [semanticSequenceWalk, hRejectedProp]
        | createRequest request employee actor key => cases hHead
        | expectStatus status => cases hHead
        | expectUsed usedDays => cases hHead
      · cases action with
        | approve actor target =>
            simp only [semanticSequenceWalk]
            split
            · rfl
            · split
              · exact ih (used + requestDays) (target :: approved) created rejected
                  hRejected ⟨actorId, hTail⟩
              · exact ih used approved created rejected hRejected ⟨actorId, hTail⟩
        | createRequest requestId' _ _ key =>
            simp only [semanticSequenceWalk, semanticCreateStep]
            split
            · exact ih used approved created rejected hRejected ⟨actorId, hTail⟩
            · split
              · have hRejectedNext : (requestId' :: rejected).contains requestId = true := by
                  have hRejectedProp : requestId ∈ rejected := by
                    simpa [List.contains_iff_mem] using hRejected
                  simp [hRejectedProp]
                exact ih used approved created (requestId' :: rejected) hRejectedNext
                  ⟨actorId, hTail⟩
              · exact ih used approved ((requestId', key) :: created) rejected
                  hRejected ⟨actorId, hTail⟩
        | expectStatus status =>
            exact ih used approved created rejected hRejected ⟨actorId, hTail⟩
        | expectUsed usedDays =>
            exact ih used approved created rejected hRejected ⟨actorId, hTail⟩

/-- A balance-rejected create records its request ID in the rejected set, so
    any later approval of that ID makes the complete semantic suffix invalid. -/
theorem semanticSequenceWalk_rejected_create_blocks_later_approval
    (total requestDays used requestId employeeId actorId : Nat) (key : String)
    (approved : List Nat) (created : List (Nat × String)) (rejected : List Nat)
    (rest : List Action)
    (hFresh : created.contains (requestId, key) = false)
    (hOver : used + requestDays > total)
    (hApproval : ∃ laterActor,
      Action.approve laterActor requestId ∈ rest) :
    semanticSequenceWalk total requestDays used approved created rejected
      (.createRequest requestId employeeId actorId key :: rest) = false := by
  have hRejected : (requestId :: rejected).contains requestId = true := by simp
  have hSuffix := semanticSequenceWalk_rejected_request_cannot_be_approved
    total requestDays used requestId approved created (requestId :: rejected) rest
    hRejected hApproval
  have hFreshMem : (requestId, key) ∉ created := by
    simpa [List.contains_iff_mem] using hFresh
  simpa [semanticSequenceWalk, semanticCreateStep, hFreshMem, hOver] using hSuffix

def validScenario (scenario : Scenario) : Bool :=
  0 < scenario.total && scenario.total ≤ maxScenarioNat &&
    0 < scenario.requestDays && scenario.requestDays ≤ maxScenarioNat &&
    hasOperation scenario.actions && hasExpectation scenario.actions &&
    scenario.actions.all actionSupported &&
    createMapConsistent (createKeyPairs scenario.actions) &&
    fixtureKeysConsistent scenario.actions &&
    chronologyValid (createdRequestIds scenario.actions) [] false scenario.actions &&
    semanticSequenceValid scenario.total scenario.requestDays scenario.actions

structure CheckedScenario where
  value : Scenario
  valid : validScenario value = true

theorem checkedScenario_chronologyValid (checked : CheckedScenario) :
    chronologyValid (createdRequestIds checked.value.actions) [] false
      checked.value.actions = true := by
  have hParts := checked.valid
  simp only [validScenario, Bool.and_eq_true] at hParts
  exact hParts.1.2

/-- Checked-scenario validity induces an accepted semantic evaluator run, and
    splitting the action stream at any position exposes the exact accepted
    semantic suffix state after the preceding actions. -/
theorem checkedScenario_semantic_suffix_valid_at_position
    (checked : CheckedScenario) (before : List Action)
    (action : Action) (rest : List Action)
    (hPosition : checked.value.actions = before ++ (action :: rest)) :
    (semanticSequenceRun checked.value.total checked.value.requestDays
      (action :: rest)
      (semanticSequenceRun checked.value.total checked.value.requestDays before
        { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).2).1 = true := by
  have hSemantic : semanticSequenceValid checked.value.total checked.value.requestDays
      checked.value.actions = true := by
    have hParts := checked.valid
    simp only [validScenario, Bool.and_eq_true] at hParts
    exact hParts.2
  have hRunValid : (semanticSequenceRun checked.value.total checked.value.requestDays
      checked.value.actions
      { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).1 = true := by
    calc
      _ = semanticSequenceWalk checked.value.total checked.value.requestDays 0 [] [] []
          checked.value.actions := semanticSequenceRun_matches_walk
            checked.value.total checked.value.requestDays checked.value.actions
            0 [] [] []
      _ = true := by simpa [semanticSequenceValid] using hSemantic
  rw [hPosition] at hRunValid
  exact semanticSequenceRun_suffix_valid_of_append checked.value.total
    checked.value.requestDays before (action :: rest)
    { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] } hRunValid

theorem checkedScenario_semantic_prefix_valid_at_position
    (checked : CheckedScenario) (before : List Action)
    (action : Action) (rest : List Action)
    (hPosition : checked.value.actions = before ++ (action :: rest)) :
    (semanticSequenceRun checked.value.total checked.value.requestDays before
      { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).1 = true := by
  have hSemantic : semanticSequenceValid checked.value.total checked.value.requestDays
      checked.value.actions = true := by
    have hParts := checked.valid
    simp only [validScenario, Bool.and_eq_true] at hParts
    exact hParts.2
  have hRunValid : (semanticSequenceRun checked.value.total checked.value.requestDays
      checked.value.actions
      { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).1 = true := by
    calc
      _ = semanticSequenceWalk checked.value.total checked.value.requestDays 0 [] [] []
          checked.value.actions := semanticSequenceRun_matches_walk
            checked.value.total checked.value.requestDays checked.value.actions 0 [] [] []
      _ = true := by simpa [semanticSequenceValid] using hSemantic
  rw [hPosition] at hRunValid
  exact semanticSequenceRun_prefix_valid_of_append checked.value.total
    checked.value.requestDays before (action :: rest)
    { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] } hRunValid

theorem checkedScenario_static_consistency (checked : CheckedScenario) :
    createMapConsistent (createKeyPairs checked.value.actions) = true ∧
      fixtureKeysConsistent checked.value.actions = true := by
  have h1 := checked.valid
  simp only [validScenario, Bool.and_eq_true] at h1
  have hPrefix10 := h1.1
  have hPrefix9 := hPrefix10.1
  have hPrefix8 := hPrefix9.1
  exact ⟨hPrefix8.2, hPrefix9.2⟩

theorem checkedScenario_positive_parameters (checked : CheckedScenario) :
    0 < checked.value.total ∧ 0 < checked.value.requestDays := by
  have hParts := checked.valid
  simp only [validScenario, Bool.and_eq_true, decide_eq_true_eq] at hParts
  have p10 := hParts.1
  have p9 := p10.1
  have p8 := p9.1
  have p7 := p8.1
  have p6 := p7.1
  have p5 := p6.1
  have p4 := p5.1
  have p3 := p4.1
  have p2 := p3.1
  exact ⟨p2.1, p3.2⟩

theorem checkedScenario_approval_actor_supported (checked : CheckedScenario)
    (actorId requestId : Nat)
    (hApproval : Action.approve actorId requestId ∈ checked.value.actions) :
    actorId = 10 ∨ actorId = 11 := by
  have hParts := checked.valid
  simp only [validScenario, Bool.and_eq_true] at hParts
  have p10 := hParts.1
  have p9 := p10.1
  have p8 := p9.1
  have hSupportedActions := p8.1.2
  have hSupported := (List.all_eq_true.mp hSupportedActions) _ hApproval
  simp only [actionSupported, Bool.and_eq_true] at hSupported
  have hActor := hSupported.1
  by_cases hTen : actorId = 10
  · exact Or.inl hTen
  · have hEleven : (actorId == 11) = true := by
      simpa [hTen] using hActor
    exact Or.inr (beq_iff_eq.mp hEleven)

theorem checkedScenario_create_action_supported (checked : CheckedScenario)
    (requestId employeeId actorId : Nat) (key : String)
    (hCreate : Action.createRequest requestId employeeId actorId key ∈ checked.value.actions) :
    (requestId = 1 ∨ requestId = 2) ∧ employeeId = 1 ∧ actorId = 1 := by
  have hParts := checked.valid
  simp only [validScenario, Bool.and_eq_true] at hParts
  have p10 := hParts.1
  have p9 := p10.1
  have p8 := p9.1
  have hSupportedActions := p8.1.2
  have hSupported := (List.all_eq_true.mp hSupportedActions) _ hCreate
  simp only [actionSupported, Bool.and_eq_true] at hSupported
  have hIdBool : requestIdSupported requestId = true := hSupported.1.1.1
  have hEmployeeBool : (employeeId == 1) = true := hSupported.1.1.2
  have hActorBool : (actorId == 1) = true := hSupported.1.2
  have hId : requestId = 1 ∨ requestId = 2 := by
    unfold requestIdSupported at hIdBool
    by_cases hOne : requestId = 1
    · exact Or.inl hOne
    · have hTwoBool : (requestId == 2) = true := by
        simpa [hOne] using hIdBool
      exact Or.inr (beq_iff_eq.mp hTwoBool)
  exact ⟨hId, beq_iff_eq.mp hEmployeeBool, beq_iff_eq.mp hActorBool⟩

def checkScenario (scenario : Scenario) : Except String CheckedScenario :=
  if h : validScenario scenario = true then
    .ok ⟨scenario, h⟩
  else
    .error s!"scenario `{scenario.name}` is outside the verified Rails/Quint subset"

theorem checkScenario_rejects_total_above_max (scenario : Scenario)
    (hTotal : scenario.total > maxScenarioNat) :
    checkScenario scenario =
      .error s!"scenario `{scenario.name}` is outside the verified Rails/Quint subset" := by
  unfold checkScenario
  have hInvalid : validScenario scenario ≠ true := by
    intro hValid
    simp only [validScenario, Bool.and_eq_true, decide_eq_true_eq] at hValid
    omega
  simp [hInvalid]

theorem checkScenario_rejects_requestDays_above_max (scenario : Scenario)
    (hDays : scenario.requestDays > maxScenarioNat) :
    checkScenario scenario =
      .error s!"scenario `{scenario.name}` is outside the verified Rails/Quint subset" := by
  unfold checkScenario
  have hInvalid : validScenario scenario ≠ true := by
    intro hValid
    simp only [validScenario, Bool.and_eq_true, decide_eq_true_eq] at hValid
    omega
  simp [hInvalid]

theorem checkedScenario_bounded_parameters (checked : CheckedScenario) :
    checked.value.total ≤ maxScenarioNat ∧
      checked.value.requestDays ≤ maxScenarioNat := by
  have hParts := checked.valid
  simp only [validScenario, Bool.and_eq_true, decide_eq_true_eq] at hParts
  omega

def exactKeys (json : Json) (expected : List String) : Bool :=
  match json.getObj? with
  | .error _ => false
  | .ok object =>
      let actual := object.toList.map Prod.fst
      actual.all expected.contains && expected.all actual.contains

def scenarioNamesUnique : List Scenario → Bool
  | [] => true
  | scenario :: rest =>
      !(rest.any fun candidate => candidate.name == scenario.name) &&
        scenarioNamesUnique rest

def actionFields (kind : String) : List String :=
  match kind with
  | "approve" => ["type", "actor_id", "request_id"]
  | "create_request" => ["type", "request_id", "employee_id", "actor_id", "idempotency_key"]
  | "expect_status" | "expect_used" => ["type", "value"]
  | _ => []

def parseAction (json : Json) : Except String Action :=
  match json.getObjValAs? String "type" with
  | .error error => .error error
  | .ok kind =>
      let fields := actionFields kind
      if !fields.isEmpty && exactKeys json fields then
        match kind with
        | "approve" => do
            return .approve (← json.getObjValAs? Nat "actor_id")
              (← json.getObjValAs? Nat "request_id")
        | "create_request" => do
            return .createRequest (← json.getObjValAs? Nat "request_id")
              (← json.getObjValAs? Nat "employee_id") (← json.getObjValAs? Nat "actor_id")
              (← json.getObjValAs? String "idempotency_key")
        | "expect_status" => do
            return .expectStatus (← json.getObjValAs? Nat "value")
        | "expect_used" => do
            return .expectUsed (← json.getObjValAs? Nat "value")
        | _ => .error s!"unsupported action `{kind}`"
      else
        .error s!"invalid or unsupported action object `{kind}`"

theorem parseAction_rejects_unknown_kind (json : Json) (kind : String)
    (hType : json.getObjValAs? String "type" = .ok kind)
    (hUnknown : kind ≠ "approve" ∧ kind ≠ "create_request" ∧
      kind ≠ "expect_status" ∧ kind ≠ "expect_used") :
    parseAction json = .error s!"invalid or unsupported action object `{kind}`" := by
  simp [parseAction, actionFields, hType, hUnknown.1, hUnknown.2.1,
    hUnknown.2.2.1, hUnknown.2.2.2, exactKeys]

theorem parseAction_rejects_invalid_field_set (json : Json) (kind : String)
    (hType : json.getObjValAs? String "type" = .ok kind)
    (hInvalid : ¬ (! (actionFields kind).isEmpty && exactKeys json (actionFields kind))) :
    parseAction json = .error s!"invalid or unsupported action object `{kind}`" := by
  simp [parseAction, hType, hInvalid]

def parseScenario (json : Json) : Except String Scenario :=
  if !exactKeys json ["name", "total", "request_days", "actions"] then
    .error "invalid scenario object fields"
  else do
    let actionsJson ← json.getObjValAs? (Array Json) "actions"
    let actions ← actionsJson.toList.mapM parseAction
    return {
      name := (← json.getObjValAs? String "name")
      total := (← json.getObjValAs? Nat "total")
      requestDays := (← json.getObjValAs? Nat "request_days")
      actions := actions
    }

theorem parseScenario_rejects_invalid_field_set (json : Json)
    (hInvalid : exactKeys json ["name", "total", "request_days", "actions"] = false) :
    parseScenario json = .error "invalid scenario object fields" := by
  simp [parseScenario, hInvalid]

def decodeDocument (json : Json) : Except String (List CheckedScenario) :=
  if !exactKeys json ["format", "scenarios"] then
    .error "invalid scenario document fields"
  else do
    let format ← json.getObjValAs? String "format"
    unless format == "rails-quint-scenarios/v1" do
      throw s!"unsupported scenario document format `{format}`"
    let scenariosJson ← json.getObjValAs? (Array Json) "scenarios"
    if scenariosJson.isEmpty then throw "scenario document has no examples"
    let scenarios ← scenariosJson.toList.mapM fun scenarioJson => do
      let scenario ← parseScenario scenarioJson
      checkScenario scenario
    unless scenarioNamesUnique (scenarios.map CheckedScenario.value) do
      throw "scenario document contains duplicate example titles"
    return scenarios

theorem decodeDocument_rejects_invalid_field_set (json : Json)
    (hInvalid : exactKeys json ["format", "scenarios"] = false) :
    decodeDocument json = .error "invalid scenario document fields" := by
  simp [decodeDocument, hInvalid]

structure Observation where
  status : Nat
  used : Nat
  deriving Repr, BEq, DecidableEq, ToJson

theorem Observation.ext {left right : Observation}
    (hStatus : left.status = right.status) (hUsed : left.used = right.used) :
    left = right := by
  cases left
  cases right
  simp_all

structure ScenarioResult where
  name : String
  observations : List Observation
  deriving Repr, ToJson

def statusNumber : Rails.ApplicationWorld.StatusCode → Nat
  | .ok => 200
  | .created => 201
  | .unprocessable => 422
  | .forbidden => 403
  | .conflict => 409
  | .notFound => 404

theorem statusNumber_matches_applicationStatusNumber
    (status : Rails.ApplicationWorld.StatusCode) :
    statusNumber status = Rails.QuintCorrespondence.applicationStatusNumber status := by
  cases status <;> rfl

def finiteDepartment : DepartmentId := ⟨"eng"⟩
def finiteOwner : LeaveParty := ⟨1, .member finiteDepartment⟩
def finiteManager : LeaveParty := ⟨10, .manager finiteDepartment⟩
def finitePeer : LeaveParty := ⟨11, .member finiteDepartment⟩

def actorForId : Nat → LeaveParty
  | 1 => finiteOwner
  | 10 => finiteManager
  | _ => finitePeer

def approvalConfig (actorId total : Nat) : Rails.ApprovalWorld.Config := {
  owner := Rails.QuintCorrespondence.finiteOwner
  actor := Rails.QuintCorrespondence.actorForId actorId
  totalDays := total
  requestDays := 1
  tenureMonths := 12
  policy := ⟨5, 6, false⟩
}

def creationConfig (actorId total requestDays used : Nat) : Rails.RequestCreation.Config := {
  owner := finiteOwner
  actor := actorForId actorId
  totalDays := total
  usedDays := used
  requestDays := requestDays
  tenureMonths := 12
  policy := ⟨5, 6, false⟩
}

def scenarioRequestRow (requestId requestDays : Nat) (key : String) : RequestRow :=
  { id := requestId, requestedDays := requestDays, idempotencyKey := key }

/-- Dynamic row invariant relating accepted idempotency pairs in the semantic
    walk to Rails rows. Every Rails row is either a synthetic fixture or a
    semantically accepted create, and every accepted pair has its matching
    persisted row. -/
def semanticCreateStateCorresponds (scenario : Scenario)
    (acceptedPairs : List (Nat × String)) (state : Rails.ApplicationWorld.State) : Prop :=
  (∀ row, row ∈ state.requests →
    (∃ pair, pair ∈ acceptedPairs ∧ row.id = pair.1 ∧
      row.requestedDays = scenario.requestDays ∧ row.idempotencyKey = pair.2) ∨
    (∃ fixtureId, fixtureId ∈ fixtureRequestIds scenario.actions ∧
      row.id = fixtureId ∧ row.requestedDays = scenario.requestDays ∧
      row.idempotencyKey = s!"fixture-{fixtureId}")) ∧
  (∀ pair, pair ∈ acceptedPairs →
    ∃ row, row ∈ state.requests ∧ row.id = pair.1 ∧
      row.requestedDays = scenario.requestDays ∧ row.idempotencyKey = pair.2)

/-- Semantic balance-rejected IDs are absent from Rails rows and remain
    over-balance as approvals can only preserve or increase usage. -/
def semanticRejectedStateCorresponds (scenario : Scenario)
    (rejected : List Nat) (state : Rails.ApplicationWorld.State) : Prop :=
  (∀ requestId, requestId ∈ rejected → requestId ∉ state.requests.map RequestRow.id) ∧
  (∀ requestId, requestId ∈ rejected →
    scenario.total < state.usedDays + scenario.requestDays)

/-- The semantic walk and Rails approval states agree on usage and on
    membership of every approved request ID. List order is deliberately ignored. -/
def semanticApprovalStateCorresponds (semanticUsed : Nat)
    (semanticApproved : List Nat) (state : Rails.ApplicationWorld.State) : Prop :=
  semanticUsed = state.usedDays ∧
  ∀ requestId, requestId ∈ semanticApproved ↔ requestId ∈ state.approvedRequestIds

/-- Full correspondence between the finite semantic evaluator state and the
    Rails application world at a source-action prefix. The prefix classification
    records whether each mentioned request ID was accepted or rejected by the
    semantic create model. -/
def semanticRunStateCorresponds (checked : CheckedScenario) (processed : List Action)
    (semantic : SemanticSequenceState) (state : Rails.ApplicationWorld.State) : Prop :=
  semanticApprovalStateCorresponds semantic.usedDays semantic.approvedIds state ∧
  semanticCreateStateCorresponds checked.value semantic.createdPairs state ∧
  (∀ pair, pair ∈ semantic.createdPairs → pair ∈ createKeyPairs checked.value.actions) ∧
  semanticRejectedStateCorresponds checked.value semantic.rejectedIds state ∧
  (∀ requestId, requestId ∈ createdRequestIds processed →
    (∃ pair, pair ∈ semantic.createdPairs ∧ pair.1 = requestId) ∨
      requestId ∈ semantic.rejectedIds) ∧
  state.usedDays ≤ checked.value.total

theorem applicationApprove_usedDays_monotone
    (config : Rails.ApprovalWorld.Config) (requestId : Nat)
    (state : Rails.ApplicationWorld.State) :
    state.usedDays ≤
      (Rails.ApplicationWorld.approve config requestId state).1.usedDays := by
  unfold Rails.ApplicationWorld.approve
  split
  · exact Nat.le_refl _
  · rename_i row hRow
    change state.usedDays ≤
      (Rails.ApprovalWorld.approve
        { config with requestDays := row.requestedDays } requestId
        ⟨state.usedDays, state.approvedRequestIds⟩).1.usedDays
    exact Rails.ApprovalWorld.approve_usedDays_monotone
      { config with requestDays := row.requestedDays }
      ⟨state.usedDays, state.approvedRequestIds⟩ requestId

theorem approve_preserves_semanticRejectedStateCorresponds
    (scenario : Scenario) (rejected : List Nat)
    (state : Rails.ApplicationWorld.State)
    (hRejected : semanticRejectedStateCorresponds scenario rejected state)
    (actorId requestId : Nat) :
    semanticRejectedStateCorresponds scenario rejected
      (Rails.ApplicationWorld.approve
        (approvalConfig actorId scenario.total) requestId state).1 := by
  have hRows : (Rails.ApplicationWorld.approve
      (approvalConfig actorId scenario.total) requestId state).1.requests = state.requests := by
    unfold Rails.ApplicationWorld.approve
    cases hFind : state.requests.find? (fun row => row.id == requestId) with
    | none => rfl
    | some row => rfl
  have hUsed := applicationApprove_usedDays_monotone
    (approvalConfig actorId scenario.total) requestId state
  rcases hRejected with ⟨hAbsent, hStillOver⟩
  constructor
  · intro rejectedId hMember
    rw [hRows]
    exact hAbsent rejectedId hMember
  · intro rejectedId hMember
    have hOldOver := hStillOver rejectedId hMember
    omega

/-- The semantic validator and Rails' fixed-policy request endpoint take the
    same accepted-create or rejected-create branch for a fresh idempotency
    pair. The application result records an inserted row exactly when the
    semantic walk adds the pair to its created set. -/
theorem semanticFreshCreate_matches_rails
    (total requestDays used requestId : Nat) (key : String)
    (created : List (Nat × String)) (rejected : List Nat)
    (state : Rails.ApplicationWorld.State)
    (hWithin : state.usedDays ≤ total)
    (hPositive : 0 < requestDays)
    (hUsed : used = state.usedDays)
    (hSemanticFresh : created.contains (requestId, key) = false)
    (hNoKey : Rails.RequestCreation.findByKey key state.requests = none)
    (hFreshId : requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    let fits := used + requestDays ≤ total
    semanticCreateStep total requestDays used requestId key created rejected =
      (if fits then ((requestId, key) :: created, rejected)
       else (created, requestId :: rejected)) ∧
    (Rails.ApplicationWorld.create
      (creationConfig 1 total requestDays state.usedDays) requestId key state).1.requests =
      (if fits then state.requests ++ [scenarioRequestRow requestId requestDays key]
       else state.requests) ∧
    (Rails.ApplicationWorld.create
      (creationConfig 1 total requestDays state.usedDays) requestId key state).2 =
      (if fits then .created else .unprocessable) := by
  subst used
  have hPolicy := fixed_policy_decision_matches_balance_guard total state.usedDays
    requestDays hWithin hPositive
  have hNotSemanticCreated : (requestId, key) ∉ created := by
    simpa [List.contains_iff_mem] using hSemanticFresh
  have hAuthorized : authorizeLeave (actorForId 1) .request finiteOwner = true := by
    decide
  by_cases hFits : state.usedDays + requestDays ≤ total
  · have hDecision : evaluateLeaveRequest total state.usedDays requestDays 12
        ⟨5, 6, false⟩ = .approved (total - (state.usedDays + requestDays)) := by
      rw [hPolicy]
      simp [hFits]
    have hNotOver : ¬ state.usedDays + requestDays > total := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [semanticCreateStep, hNotSemanticCreated, hFits]
    · simp [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
        Rails.RequestCreation.create, creationConfig, scenarioRequestRow,
        hNoKey, hFreshId, hDecision, hAuthorized, hNotOver]
    · simp [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
        Rails.RequestCreation.create, creationConfig, hNoKey, hFreshId, hDecision,
        hAuthorized, hNotOver]
  · have hNotFits : ¬ state.usedDays + requestDays ≤ total := hFits
    have hOver : state.usedDays + requestDays > total := by omega
    have hDecision : evaluateLeaveRequest total state.usedDays requestDays 12
        ⟨5, 6, false⟩ = .rejected "insufficient_balance" := by
      rw [hPolicy]
      simp [hNotFits]
    refine ⟨?_, ?_, ?_⟩
    · simp [semanticCreateStep, hNotSemanticCreated, hNotFits]
    · simp [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
        Rails.RequestCreation.create, creationConfig, scenarioRequestRow,
        hNoKey, hFreshId, hDecision, hAuthorized, hOver]
    · simp [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
        Rails.RequestCreation.create, creationConfig, hNoKey, hFreshId, hDecision,
        hAuthorized, hOver]

/-- Replaying an already represented semantic create is a database no-op when
    Rails finds the same key and payload. -/
theorem semanticReplayCreate_matches_rails
    (total requestDays used requestId : Nat) (key : String)
    (created : List (Nat × String)) (rejected : List Nat)
    (state : Rails.ApplicationWorld.State) (row : RequestRow)
    (hSemanticCreated : created.contains (requestId, key) = true)
    (hFound : Rails.RequestCreation.findByKey key state.requests = some row)
    (hId : row.id = requestId) (hDays : row.requestedDays = requestDays) :
    semanticCreateStep total requestDays used requestId key created rejected =
      (created, rejected) ∧
    (Rails.ApplicationWorld.create
      (creationConfig 1 total requestDays state.usedDays) requestId key state).1.requests =
      state.requests ∧
    (Rails.ApplicationWorld.create
      (creationConfig 1 total requestDays state.usedDays) requestId key state).2 = .ok := by
  have hAuthorized : authorizeLeave (actorForId 1) .request finiteOwner = true := by
    decide
  have hSemanticMember : (requestId, key) ∈ created := by
    simpa [List.contains_iff_mem] using hSemanticCreated
  simp [semanticCreateStep, hSemanticMember, Rails.ApplicationWorld.create,
    Rails.ApplicationWorld.createConfig, Rails.RequestCreation.create, creationConfig,
    hAuthorized, hFound, hId, hDays]

theorem semanticFreshCreate_preserves_semanticRejectedStateCorresponds
    (scenario : Scenario) (acceptedPairs : List (Nat × String)) (rejected : List Nat)
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (hRejected : semanticRejectedStateCorresponds scenario rejected state)
    (hWithin : state.usedDays ≤ scenario.total)
    (hPositive : 0 < scenario.requestDays)
    (hSemanticFresh : acceptedPairs.contains (requestId, key) = false)
    (hNoKey : Rails.RequestCreation.findByKey key state.requests = none)
    (hFreshId : requestId ∉ state.requests.map RequestRow.id) :
    semanticRejectedStateCorresponds scenario
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
        acceptedPairs rejected).2
      (Rails.ApplicationWorld.create
        (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
        requestId key state).1 := by
  rcases hRejected with ⟨hAbsent, hStillOver⟩
  have hBranches := semanticFreshCreate_matches_rails scenario.total scenario.requestDays
    state.usedDays requestId key acceptedPairs rejected state hWithin hPositive rfl
    hSemanticFresh hNoKey hFreshId
  rcases hBranches with ⟨hSemanticStep, hRequests, _hStatus⟩
  by_cases hFits : state.usedDays + scenario.requestDays ≤ scenario.total
  · have hSemanticRejected :
        (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
          acceptedPairs rejected).2 = rejected := by
      simpa [hFits] using congrArg Prod.snd hSemanticStep
    have hRows :
        (Rails.ApplicationWorld.create
          (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
          requestId key state).1.requests =
          state.requests ++ [scenarioRequestRow requestId scenario.requestDays key] := by
      simpa [hFits] using hRequests
    have hRequestIdNotRejected : requestId ∉ rejected := by
      intro hMem
      have hOver := hStillOver requestId hMem
      omega
    have hUsed := Rails.ApplicationWorld.create_preserves_used_days
      (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
      requestId key state
    unfold semanticRejectedStateCorresponds
    rw [hSemanticRejected, hRows]
    simp only [List.map_append, List.map_singleton, scenarioRequestRow]
    constructor
    · intro candidate hCandidate
      intro hIdMem
      have hIdMem' : candidate ∈ state.requests.map RequestRow.id ++ [requestId] := by
        simpa using hIdMem
      rcases List.mem_append.mp hIdMem' with hOld | hNew
      · exact hAbsent candidate hCandidate hOld
      · have hEq := List.mem_singleton.mp hNew
        subst candidate
        exact hRequestIdNotRejected hCandidate
    · intro candidate hCandidate
      rw [hUsed]
      exact hStillOver candidate hCandidate
  · have hNotFits : ¬ state.usedDays + scenario.requestDays ≤ scenario.total := hFits
    have hSemanticRejected :
        (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
          acceptedPairs rejected).2 = requestId :: rejected := by
      have hOver : state.usedDays + scenario.requestDays > scenario.total := by omega
      simpa [hNotFits] using congrArg Prod.snd hSemanticStep
    have hRows :
        (Rails.ApplicationWorld.create
          (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
          requestId key state).1.requests = state.requests := by
      simpa [hNotFits] using hRequests
    have hUsed := Rails.ApplicationWorld.create_preserves_used_days
      (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
      requestId key state
    unfold semanticRejectedStateCorresponds
    rw [hSemanticRejected, hRows]
    constructor
    · intro candidate hCandidate
      intro hIdMem
      rcases List.mem_cons.mp hCandidate with hNew | hOld
      · subst candidate
        exact hFreshId hIdMem
      · exact hAbsent candidate hOld hIdMem
    · intro candidate hCandidate
      rcases List.mem_cons.mp hCandidate with hNew | hOld
      · subst candidate
        have hOver : state.usedDays + scenario.requestDays > scenario.total := by omega
        exact hOver
      · rw [hUsed]
        exact hStillOver candidate hOld

theorem semanticReplayCreate_preserves_semanticRejectedStateCorresponds
    (scenario : Scenario) (acceptedPairs : List (Nat × String)) (rejected : List Nat)
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (row : RequestRow)
    (hRejected : semanticRejectedStateCorresponds scenario rejected state)
    (hSemanticCreated : acceptedPairs.contains (requestId, key) = true)
    (hFound : Rails.RequestCreation.findByKey key state.requests = some row)
    (hId : row.id = requestId) (hDays : row.requestedDays = scenario.requestDays) :
    semanticRejectedStateCorresponds scenario
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays
        requestId key acceptedPairs rejected).2
      (Rails.ApplicationWorld.create
        (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
        requestId key state).1 := by
  rcases hRejected with ⟨hAbsent, hStillOver⟩
  have hBranches := semanticReplayCreate_matches_rails scenario.total scenario.requestDays
    state.usedDays requestId key acceptedPairs rejected state row
    hSemanticCreated hFound hId hDays
  rcases hBranches with ⟨hSemanticStep, hRows, _hStatus⟩
  have hSemanticRejected :
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
        acceptedPairs rejected).2 = rejected := by
    simpa using congrArg Prod.snd hSemanticStep
  have hUsed := Rails.ApplicationWorld.create_preserves_used_days
    (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
    requestId key state
  unfold semanticRejectedStateCorresponds
  rw [hSemanticRejected, hRows]
  constructor
  · exact hAbsent
  · intro rejectedId hMember
    rw [hUsed]
    exact hStillOver rejectedId hMember


def initialState (scenario : Scenario) : Rails.ApplicationWorld.State :=
  let fixtures := fixtureRequestIds scenario.actions
  {
    usedDays := 0
    approvedRequestIds := []
    requests := fixtures.map fun requestId => {
      id := requestId
      requestedDays := scenario.requestDays
      idempotencyKey := s!"fixture-{requestId}"
    }
  }

theorem initialState_semanticRejectedStateCorresponds (scenario : Scenario) :
    semanticRejectedStateCorresponds scenario [] (initialState scenario) := by
  constructor <;> intro requestId hMember <;> simp at hMember

theorem fixtureRows_find_request (fixtureIds : List Nat) (requestId requestDays : Nat)
    (hFixture : requestId ∈ fixtureIds) :
    ∃ row,
      (fixtureIds.map (fun fixtureId =>
        scenarioRequestRow fixtureId requestDays s!"fixture-{fixtureId}")).find?
          (fun candidate => candidate.id == requestId) = some row ∧
      row.id = requestId ∧ row.requestedDays = requestDays := by
  induction fixtureIds with
  | nil => simp at hFixture
  | cons fixtureId rest ih =>
      by_cases hFirst : fixtureId = requestId
      · subst fixtureId
        refine ⟨scenarioRequestRow requestId requestDays s!"fixture-{requestId}",
          ?_, rfl, rfl⟩
        simp [scenarioRequestRow]
      · have hRest : requestId ∈ rest := by
          rcases List.mem_cons.mp hFixture with hEq | hTail
          · exact False.elim (hFirst hEq.symm)
          · exact hTail
        obtain ⟨row, hFind, hId, hDays⟩ := ih hRest
        refine ⟨row, ?_, hId, hDays⟩
        simpa [scenarioRequestRow, hFirst] using hFind

theorem initialState_find_fixture_request (scenario : Scenario) (requestId : Nat)
    (hFixture : requestId ∈ fixtureRequestIds scenario.actions) :
    ∃ row, (initialState scenario).requests.find?
        (fun candidate => candidate.id == requestId) = some row ∧
      row.id = requestId ∧ row.requestedDays = scenario.requestDays := by
  simpa [initialState, scenarioRequestRow] using fixtureRows_find_request
    (fixtureRequestIds scenario.actions) requestId scenario.requestDays hFixture

theorem semanticFreshCreate_preserves_row_correspondence
    (scenario : Scenario) (acceptedPairs : List (Nat × String))
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (hCorresponds : semanticCreateStateCorresponds scenario acceptedPairs state)
    (hWithin : state.usedDays ≤ scenario.total)
    (hPositive : 0 < scenario.requestDays)
    (hSemanticFresh : acceptedPairs.contains (requestId, key) = false)
    (hNoKey : Rails.RequestCreation.findByKey key state.requests = none)
    (hFreshId : requestId ∉ state.requests.map Rails.RequestCreation.RequestRow.id) :
    semanticCreateStateCorresponds scenario
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
        acceptedPairs []).1
      (Rails.ApplicationWorld.create
        (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
        requestId key state).1 := by
  have hBranches := semanticFreshCreate_matches_rails scenario.total scenario.requestDays
    state.usedDays requestId key acceptedPairs [] state hWithin hPositive rfl
    hSemanticFresh hNoKey hFreshId
  rcases hBranches with ⟨hSemanticStep, hRequests, _hStatus⟩
  by_cases hFits : state.usedDays + scenario.requestDays ≤ scenario.total
  · have hSemantic :
        (semanticCreateStep scenario.total scenario.requestDays state.usedDays
          requestId key acceptedPairs []).1 = (requestId, key) :: acceptedPairs := by
      simpa [hFits] using congrArg Prod.fst hSemanticStep
    have hRows :
        (Rails.ApplicationWorld.create
          (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
          requestId key state).1.requests =
          state.requests ++ [scenarioRequestRow requestId scenario.requestDays key] := by
      simpa [hFits] using hRequests
    rcases hCorresponds with ⟨hOldRows, hOldPairs⟩
    unfold semanticCreateStateCorresponds
    rw [hSemantic, hRows]
    constructor
    · intro row hRow
      rcases List.mem_append.mp hRow with hOld | hInserted
      · rcases hOldRows row hOld with hAccepted | hFixture
        · rcases hAccepted with ⟨pair, hPair, hId, hDays, hKey⟩
          exact Or.inl ⟨pair, List.mem_cons_of_mem _ hPair, hId, hDays, hKey⟩
        · exact Or.inr hFixture
      · have hEq := List.mem_singleton.mp hInserted
        subst row
        exact Or.inl ⟨(requestId, key), by simp, rfl, rfl, rfl⟩
    · intro pair hPair
      rcases List.mem_cons.mp hPair with hNew | hOld
      · cases hNew
        refine ⟨scenarioRequestRow requestId scenario.requestDays key, ?_, rfl, rfl, rfl⟩
        simp
      · obtain ⟨row, hRow, hId, hDays, hKey⟩ := hOldPairs pair hOld
        exact ⟨row, List.mem_append_left _ hRow, hId, hDays, hKey⟩
  · have hSemantic :
        (semanticCreateStep scenario.total scenario.requestDays state.usedDays
          requestId key acceptedPairs []).1 = acceptedPairs := by
      have hNotFits : ¬ state.usedDays + scenario.requestDays ≤ scenario.total := hFits
      simpa [hNotFits] using congrArg Prod.fst hSemanticStep
    have hRows :
        (Rails.ApplicationWorld.create
          (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
          requestId key state).1.requests = state.requests := by
      have hNotFits : ¬ state.usedDays + scenario.requestDays ≤ scenario.total := hFits
      simpa [hNotFits] using hRequests
    simpa [semanticCreateStateCorresponds, hSemantic, hRows] using hCorresponds

theorem semanticReplayCreate_preserves_row_correspondence
    (scenario : Scenario) (acceptedPairs : List (Nat × String))
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (row : RequestRow)
    (hCorresponds : semanticCreateStateCorresponds scenario acceptedPairs state)
    (hSemanticCreated : acceptedPairs.contains (requestId, key) = true)
    (hFound : Rails.RequestCreation.findByKey key state.requests = some row)
    (hId : row.id = requestId) (hDays : row.requestedDays = scenario.requestDays) :
    semanticCreateStateCorresponds scenario
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
        acceptedPairs []).1
      (Rails.ApplicationWorld.create
        (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
        requestId key state).1 := by
  have hBranches := semanticReplayCreate_matches_rails scenario.total scenario.requestDays
    state.usedDays requestId key acceptedPairs [] state row hSemanticCreated hFound hId hDays
  rcases hBranches with ⟨hSemanticStep, hRows, _hStatus⟩
  have hSemantic :
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays
        requestId key acceptedPairs []).1 = acceptedPairs := by
    simpa using congrArg Prod.fst hSemanticStep
  simpa [semanticCreateStateCorresponds, hSemantic, hRows] using hCorresponds

/-- Every request row in an admitted scenario is either an explicit create
    from that scenario or one of its synthetic approval fixtures. This is the
    provenance invariant needed to discharge create-step correspondence. -/
def scenarioRowSupported (scenario : Scenario) (row : RequestRow) : Prop :=
  (∃ requestId key,
    (requestId, key) ∈ createKeyPairs scenario.actions ∧
      row.id = requestId ∧ row.requestedDays = scenario.requestDays ∧
      row.idempotencyKey = key) ∨
  (∃ requestId,
    requestId ∈ fixtureRequestIds scenario.actions ∧
      row.id = requestId ∧ row.requestedDays = scenario.requestDays ∧
      row.idempotencyKey = s!"fixture-{requestId}")

def scenarioRowsSupported (scenario : Scenario) (state : Rails.ApplicationWorld.State) : Prop :=
  ∀ row, row ∈ state.requests → scenarioRowSupported scenario row

/-- The initial state establishes request-row provenance for every scenario. -/
theorem initialState_rows_supported (scenario : Scenario) :
    scenarioRowsSupported scenario (initialState scenario) := by
  intro row hrow
  change row ∈ (fixtureRequestIds scenario.actions).map (fun requestId =>
    { id := requestId, requestedDays := scenario.requestDays,
      idempotencyKey := s!"fixture-{requestId}" }) at hrow
  rcases List.mem_map.mp hrow with ⟨requestId, hFixture, hRow⟩
  subst row
  exact Or.inr ⟨requestId, hFixture, rfl, rfl, rfl⟩

theorem initialState_semanticCreateStateCorresponds (scenario : Scenario) :
    semanticCreateStateCorresponds scenario [] (initialState scenario) := by
  constructor
  · intro row hRow
    change row ∈ (fixtureRequestIds scenario.actions).map (fun requestId =>
      { id := requestId, requestedDays := scenario.requestDays,
        idempotencyKey := s!"fixture-{requestId}" }) at hRow
    rcases List.mem_map.mp hRow with ⟨fixtureId, hFixture, hRowEq⟩
    subst row
    exact Or.inr ⟨fixtureId, hFixture, rfl, rfl, rfl⟩
  · intro pair hPair
    simp at hPair

theorem checkedScenario_initial_semanticRunStateCorresponds (checked : CheckedScenario) :
    semanticRunStateCorresponds checked []
      { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }
      (initialState checked.value) := by
  unfold semanticRunStateCorresponds
  constructor
  · constructor
    · simp [initialState]
    · intro requestId
      simp [initialState]
  constructor
  · exact initialState_semanticCreateStateCorresponds checked.value
  constructor
  · intro pair hPair
    simp at hPair
  constructor
  · exact initialState_semanticRejectedStateCorresponds checked.value
  constructor
  · intro requestId hRequestId
    simp [createdRequestIds] at hRequestId
  · simp [initialState]

/-- Approval leaves the row/accepted-pair correspondence unchanged. -/
theorem approve_preserves_semanticCreateStateCorresponds
    (scenario : Scenario) (acceptedPairs : List (Nat × String))
    (state : Rails.ApplicationWorld.State)
    (hCorresponds : semanticCreateStateCorresponds scenario acceptedPairs state)
    (actorId requestId : Nat) :
    semanticCreateStateCorresponds scenario acceptedPairs
      (Rails.ApplicationWorld.approve
        (approvalConfig actorId scenario.total) requestId state).1 := by
  have hRows : (Rails.ApplicationWorld.approve
      (approvalConfig actorId scenario.total) requestId state).1.requests = state.requests := by
    unfold Rails.ApplicationWorld.approve
    cases hFind : state.requests.find? (fun row => row.id == requestId) with
    | none => rfl
    | some row => rfl
  rcases hCorresponds with ⟨hSupported, hPresent⟩
  constructor
  · intro row hRow
    rw [hRows] at hRow
    exact hSupported row hRow
  · intro pair hPair
    obtain ⟨row, hRow, hId, hDays, hKey⟩ := hPresent pair hPair
    exact ⟨row, by simpa [hRows] using hRow, hId, hDays, hKey⟩

/-- Approval changes usage/approval fields but preserves the provenance of all
    request rows, including the missing-row branch. -/
theorem approve_preserves_row_support (scenario : Scenario)
    (state : Rails.ApplicationWorld.State) (actorId requestId : Nat)
    (hSupported : scenarioRowsSupported scenario state) :
    scenarioRowsSupported scenario
      (Rails.ApplicationWorld.approve
        (approvalConfig actorId scenario.total) requestId state).1 := by
  have hRows : (Rails.ApplicationWorld.approve
      (approvalConfig actorId scenario.total) requestId state).1.requests =
      state.requests := by
    unfold Rails.ApplicationWorld.approve
    cases hFind : state.requests.find? (fun row => row.id == requestId) with
    | none => rfl
    | some row => rfl
  intro row hrow
  rw [hRows] at hrow
  exact hSupported row hrow

/-- Create preserves provenance for existing rows and gives its inserted row
    provenance from the corresponding action in the validated scenario. -/
theorem create_preserves_row_support (scenario : Scenario)
    (state : Rails.ApplicationWorld.State) (requestId actorId : Nat) (key : String)
    (hSupported : scenarioRowsSupported scenario state)
    (hPair : (requestId, key) ∈ createKeyPairs scenario.actions) :
    scenarioRowsSupported scenario
      (Rails.ApplicationWorld.create
        (creationConfig actorId scenario.total scenario.requestDays state.usedDays)
        requestId key state).1 := by
  let config := creationConfig actorId scenario.total scenario.requestDays state.usedDays
  have hInserted : scenarioRowSupported scenario
      { id := requestId, requestedDays := config.requestDays, idempotencyKey := key } := by
    exact Or.inl ⟨requestId, key, hPair, rfl, rfl, rfl⟩
  have hCreated := RequestCreation.create_preserves_row_property config requestId key
    ⟨state.requests⟩ (scenarioRowSupported scenario)
    (by
      intro row hrow
      exact hSupported row hrow)
    hInserted
  intro row hrow
  have hRow : row ∈ (RequestCreation.create config requestId key
      ⟨state.requests⟩).1.rows := by
    simpa [Rails.ApplicationWorld.create, Rails.ApplicationWorld.createConfig,
      creationConfig, config] using hrow
  exact hCreated row hRow

theorem scenario_create_step_precondition (scenario : Scenario)
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (hRows : scenarioRowsSupported scenario state)
    (hPair : (requestId, key) ∈ createKeyPairs scenario.actions)
    (hCreateMap : createMapConsistent (createKeyPairs scenario.actions) = true)
    (hFixtureKeys : fixtureKeysConsistent scenario.actions = true) :
    match RequestCreation.findByKey key state.requests with
    | some row => row.id = requestId ∧ row.requestedDays = scenario.requestDays
    | none => requestId ∉ state.requests.map RequestRow.id := by
  cases hFound : RequestCreation.findByKey key state.requests with
  | some row =>
      have hMem : row ∈ state.requests := RequestCreation.findByKey_result_mem hFound
      rcases hRows row hMem with hCreated | hFixture
      · rcases hCreated with ⟨createdId, createdKey, hCreatedPair, hRowId,
          hDays, hRowKey⟩
        have hPairSound := createMapConsistent_pair_sound hCreateMap hPair hCreatedPair
        have hFoundKey := RequestCreation.findByKey_result_has_key hFound
        have hCreatedKeyEq : createdKey = key := hRowKey.symm.trans hFoundKey
        have hKeyBeq : (key == createdKey) = true :=
          beq_iff_eq.mpr hCreatedKeyEq.symm
        have hIdBeq : (requestId == createdId) = true := by
          simpa [hKeyBeq] using hPairSound
        have hIdEq : requestId = createdId := beq_iff_eq.mp hIdBeq
        exact ⟨hRowId.trans hIdEq.symm, hDays⟩
      · rcases hFixture with ⟨fixtureId, hFixtureId, hRowId, _hDays, hRowKey⟩
        have hFoundKey := RequestCreation.findByKey_result_has_key hFound
        have hKeyEq : key = s!"fixture-{fixtureId}" := hFoundKey.symm.trans hRowKey
        have hDisjoint := fixtureKeysConsistent_disjoint scenario.actions
          hFixtureKeys hFixtureId hPair
        exact False.elim (hDisjoint hKeyEq)
  | none =>
      intro hIdMem
      rcases List.mem_map.mp hIdMem with ⟨row, hRowMem, hRowIdMem⟩
      rcases hRows row hRowMem with hCreated | hFixture
      · rcases hCreated with ⟨createdId, createdKey, hCreatedPair, hRowId,
          _hDays, hRowKey⟩
        have hPairSound := createMapConsistent_pair_sound hCreateMap hPair hCreatedPair
        have hCreatedIdEq : requestId = createdId := hRowIdMem.symm.trans hRowId
        have hIdBeq : (requestId == createdId) = true := beq_iff_eq.mpr hCreatedIdEq
        have hKeyBeq : (key == createdKey) = true := by
          simpa [hIdBeq] using hPairSound
        have hKeyEq : key = createdKey := beq_iff_eq.mp hKeyBeq
        have hRowKeyEq : row.idempotencyKey = key := hRowKey.trans hKeyEq.symm
        obtain ⟨found, hFindSome⟩ :=
          RequestCreation.findByKey_some_of_mem_key hRowMem hRowKeyEq
        rw [hFound] at hFindSome
        cases hFindSome
      · rcases hFixture with ⟨fixtureId, hFixtureId, hRowId, _hDays, _hKey⟩
        have hFixtureDisjoint :=
          fixtureRequestIds_disjoint_createdRequestIds scenario.actions hFixtureId
        have hFixtureIdEq : fixtureId = requestId := hRowId.symm.trans hRowIdMem
        have hCreatedRequestId := createKeyPair_mem_createdRequestIds scenario.actions hPair
        have hCreatedFixtureId : fixtureId ∈ createdRequestIds scenario.actions := by
          simpa [hFixtureIdEq] using hCreatedRequestId
        exact hFixtureDisjoint hCreatedFixtureId

theorem semanticCreateStateCorresponds_row_support
    (scenario : Scenario) (acceptedPairs : List (Nat × String))
    (state : Rails.ApplicationWorld.State)
    (hCorresponds : semanticCreateStateCorresponds scenario acceptedPairs state)
    (hAcceptedContained : ∀ pair, pair ∈ acceptedPairs →
      pair ∈ createKeyPairs scenario.actions) :
    scenarioRowsSupported scenario state := by
  intro row hRow
  rcases hCorresponds.1 row hRow with hAccepted | hFixture
  · rcases hAccepted with ⟨pair, hPair, hId, hDays, hKey⟩
    exact Or.inl ⟨pair.1, pair.2, hAcceptedContained pair hPair, hId, hDays, hKey⟩
  · exact Or.inr hFixture

/-- Given global create/fixture validation and the dynamic semantic-row
    invariant, a key not yet accepted by the walk cannot resolve to an
    existing Rails row. Any key collision would identify the same semantic
    pair or violate fixture-key separation. -/
theorem semanticCreateStateCorresponds_fresh_precondition
    (scenario : Scenario) (acceptedPairs : List (Nat × String))
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (hCorresponds : semanticCreateStateCorresponds scenario acceptedPairs state)
    (hAcceptedContained : ∀ pair, pair ∈ acceptedPairs →
      pair ∈ createKeyPairs scenario.actions)
    (hPair : (requestId, key) ∈ createKeyPairs scenario.actions)
    (hCreateMap : createMapConsistent (createKeyPairs scenario.actions) = true)
    (hFixtureKeys : fixtureKeysConsistent scenario.actions = true)
    (hSemanticFresh : acceptedPairs.contains (requestId, key) = false) :
    match Rails.RequestCreation.findByKey key state.requests with
    | some _ => False
    | none => requestId ∉ state.requests.map RequestRow.id := by
  have hNotSemantic : (requestId, key) ∉ acceptedPairs := by
    simpa [List.contains_iff_mem] using hSemanticFresh
  have hRows := semanticCreateStateCorresponds_row_support scenario acceptedPairs state
    hCorresponds hAcceptedContained
  cases hFound : Rails.RequestCreation.findByKey key state.requests with
  | none =>
      have hPrecondition := scenario_create_step_precondition scenario state requestId key
        hRows hPair hCreateMap hFixtureKeys
      simpa [hFound] using hPrecondition
  | some row =>
      have hFoundKey := Rails.RequestCreation.findByKey_result_has_key hFound
      have hRowMem := Rails.RequestCreation.findByKey_result_mem hFound
      rcases hCorresponds.1 row hRowMem with hAccepted | hFixture
      · rcases hAccepted with ⟨pair, hPairAccepted, hRowId, _hDays, hRowKey⟩
        have hKeyEq : pair.2 = key := hRowKey.symm.trans hFoundKey
        have hPrecondition := scenario_create_step_precondition scenario state
          requestId key hRows hPair hCreateMap hFixtureKeys
        simp [hFound] at hPrecondition
        rcases hPrecondition with ⟨hRowIdTarget, _hDaysTarget⟩
        have hIdEq : pair.1 = requestId := hRowId.symm.trans hRowIdTarget
        have hSamePair : pair = (requestId, key) := by
          cases pair with
          | mk pairId pairKey =>
              simp only [Prod.mk.injEq]
              exact ⟨by simpa using hIdEq, by simpa using hKeyEq⟩
        rw [hSamePair] at hPairAccepted
        exact hNotSemantic hPairAccepted
      · rcases hFixture with ⟨fixtureId, hFixtureId, hRowId, _hDays, hFixtureKey⟩
        have hFixtureDisjoint := fixtureKeysConsistent_disjoint scenario.actions
          hFixtureKeys hFixtureId hPair
        have hKeyEq : key = s!"fixture-{fixtureId}" := hFoundKey.symm.trans hFixtureKey
        exact False.elim (hFixtureDisjoint (by simp [hKeyEq]))

theorem semanticFreshCreate_preserves_correspondence_of_valid_prefix
    (scenario : Scenario) (acceptedPairs : List (Nat × String))
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (hCorresponds : semanticCreateStateCorresponds scenario acceptedPairs state)
    (hAcceptedContained : ∀ pair, pair ∈ acceptedPairs →
      pair ∈ createKeyPairs scenario.actions)
    (hPair : (requestId, key) ∈ createKeyPairs scenario.actions)
    (hCreateMap : createMapConsistent (createKeyPairs scenario.actions) = true)
    (hFixtureKeys : fixtureKeysConsistent scenario.actions = true)
    (hWithin : state.usedDays ≤ scenario.total)
    (hPositive : 0 < scenario.requestDays)
    (hSemanticFresh : acceptedPairs.contains (requestId, key) = false) :
    semanticCreateStateCorresponds scenario
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
        acceptedPairs []).1
      (Rails.ApplicationWorld.create
        (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
        requestId key state).1 := by
  have hPrecondition := semanticCreateStateCorresponds_fresh_precondition scenario
    acceptedPairs state requestId key hCorresponds hAcceptedContained hPair
    hCreateMap hFixtureKeys hSemanticFresh
  cases hFound : Rails.RequestCreation.findByKey key state.requests with
  | none =>
      have hFreshId : requestId ∉ state.requests.map RequestRow.id := by
        simpa [hFound] using hPrecondition
      exact semanticFreshCreate_preserves_row_correspondence scenario acceptedPairs state
        requestId key hCorresponds hWithin hPositive hSemanticFresh hFound hFreshId
  | some row =>
      simp [hFound] at hPrecondition

theorem semanticReplayCreate_preserves_correspondence_of_valid_prefix
    (scenario : Scenario) (acceptedPairs : List (Nat × String))
    (state : Rails.ApplicationWorld.State) (requestId : Nat) (key : String)
    (hCorresponds : semanticCreateStateCorresponds scenario acceptedPairs state)
    (hAcceptedContained : ∀ pair, pair ∈ acceptedPairs →
      pair ∈ createKeyPairs scenario.actions)
    (hPair : (requestId, key) ∈ createKeyPairs scenario.actions)
    (hCreateMap : createMapConsistent (createKeyPairs scenario.actions) = true)
    (hFixtureKeys : fixtureKeysConsistent scenario.actions = true)
    (hSemanticCreated : acceptedPairs.contains (requestId, key) = true) :
    semanticCreateStateCorresponds scenario
      (semanticCreateStep scenario.total scenario.requestDays state.usedDays requestId key
        acceptedPairs []).1
      (Rails.ApplicationWorld.create
        (creationConfig 1 scenario.total scenario.requestDays state.usedDays)
        requestId key state).1 := by
  have hSemanticMember : (requestId, key) ∈ acceptedPairs := by
    simpa [List.contains_iff_mem] using hSemanticCreated
  obtain ⟨existing, hExisting, hExistingId, hExistingDays, hExistingKey⟩ :=
    hCorresponds.2 (requestId, key) hSemanticMember
  obtain ⟨row, hFound⟩ := Rails.RequestCreation.findByKey_some_of_mem_key
    hExisting hExistingKey
  have hRows := semanticCreateStateCorresponds_row_support scenario acceptedPairs state
    hCorresponds hAcceptedContained
  have hPrecondition := scenario_create_step_precondition scenario state requestId key
    hRows hPair hCreateMap hFixtureKeys
  have hIdAndDays : row.id = requestId ∧ row.requestedDays = scenario.requestDays := by
    simpa [hFound] using hPrecondition
  exact semanticReplayCreate_preserves_row_correspondence scenario acceptedPairs state
    requestId key row hCorresponds hSemanticCreated hFound hIdAndDays.1 hIdAndDays.2

/-- Repeated approvals of one approval-only request must seed one fixture row,
    matching the set-valued `requestRows` representation emitted to Quint. -/
theorem repeated_fixture_approval_seeds_one_row :
    (initialState {
      name := "repeated fixture approval"
      total := 4
      requestDays := 1
      actions := [.approve 10 1, .approve 10 1, .expectStatus 200]
    }).requests = [{
      id := 1
      requestedDays := 1
      idempotencyKey := "fixture-1"
    }] := by
  decide

def runOperationCount : List Action → Nat
  | [] => 0
  | .approve .. :: rest | .createRequest .. :: rest => runOperationCount rest + 1
  | .expectStatus .. :: rest | .expectUsed .. :: rest => runOperationCount rest

def executeActions (scenario : Scenario) :
    List Action → Rails.ApplicationWorld.State → List Observation →
      Except String (Rails.ApplicationWorld.State × List Observation)
  | [], state, observations => .ok (state, observations)
  | .approve actorId requestId :: rest, state, observations => do
      let (next, status) := Rails.ApplicationWorld.approve
        (approvalConfig actorId scenario.total) requestId state
      let observation := { status := statusNumber status, used := next.usedDays }
      executeActions scenario rest next (observations ++ [observation])
  | .createRequest requestId _ actorId key :: rest, state, observations => do
      let (next, status) := Rails.ApplicationWorld.create
        (creationConfig actorId scenario.total scenario.requestDays state.usedDays)
        requestId key state
      let observation := { status := statusNumber status, used := next.usedDays }
      executeActions scenario rest next (observations ++ [observation])
  | .expectStatus expected :: rest, state, observations => do
      let some last := observations.getLast? | throw "expect_status has no preceding operation"
      unless last.status == expected do
        throw s!"scenario `{scenario.name}` expected status {expected}, got {last.status}"
      executeActions scenario rest state observations
  | .expectUsed expected :: rest, state, observations => do
      let some last := observations.getLast? | throw "expect_used has no preceding operation"
      unless last.used == expected do
        throw s!"scenario `{scenario.name}` expected used {expected}, got {last.used}"
      executeActions scenario rest state observations

/-- The Rails action executor composes over concatenated action lists. This
    lets the prefix simulation theorem extend a successful Rails prefix by one
    operation without changing the observation history. -/
theorem executeActions_append (scenario : Scenario) (before after : List Action) :
    ∀ state observations,
      executeActions scenario (before ++ after) state observations = (do
        let (nextState, nextObservations) ← executeActions scenario before state observations
        executeActions scenario after nextState nextObservations) := by
  induction before with
  | nil => intro state observations; rfl
  | cons action rest ih =>
      intro state observations
      cases action with
      | approve actorId requestId =>
          simp only [List.cons_append, executeActions]
          simp [ih]
      | createRequest requestId employeeId actorId key =>
          simp only [List.cons_append, executeActions]
          simp [ih]
      | expectStatus expected =>
          cases hLast : observations.getLast? with
          | none => simp only [List.cons_append, executeActions, hLast]; rfl
          | some last =>
              by_cases hCheck : last.status = expected
              · simp [List.cons_append, executeActions, hLast, hCheck, ih]
              · simp [List.cons_append, executeActions, hLast, hCheck, ih]
      | expectUsed expected =>
          cases hLast : observations.getLast? with
          | none => simp only [List.cons_append, executeActions, hLast]; rfl
          | some last =>
              by_cases hCheck : last.used = expected
              · simp [List.cons_append, executeActions, hLast, hCheck, ih]
              · simp [List.cons_append, executeActions, hLast, hCheck, ih]

@[simp] theorem executeActions_single_approve (scenario : Scenario)
    (actorId requestId : Nat) (state : Rails.ApplicationWorld.State)
    (observations : List Observation) :
    let result := Rails.ApplicationWorld.approve
      (approvalConfig actorId scenario.total) requestId state
    let observation : Observation :=
      { status := statusNumber result.2, used := result.1.usedDays }
    executeActions scenario [.approve actorId requestId] state observations =
      .ok (result.1, observations ++ [observation]) := by
  rfl

@[simp] theorem executeActions_single_create (scenario : Scenario)
    (requestId employeeId actorId : Nat) (key : String)
    (state : Rails.ApplicationWorld.State) (observations : List Observation) :
    let result := Rails.ApplicationWorld.create
      (creationConfig actorId scenario.total scenario.requestDays state.usedDays)
      requestId key state
    let observation : Observation :=
      { status := statusNumber result.2, used := result.1.usedDays }
    executeActions scenario [.createRequest requestId employeeId actorId key] state observations =
      .ok (result.1, observations ++ [observation]) := by
  rfl

/-- Successful scenario execution preserves every request row from its input
    state. Creates may append, while approval and expectation actions retain the
    request relation unchanged. -/
theorem executeActions_preserves_input_rows (scenario : Scenario) :
    ∀ actions (sourceRows : List RequestRow),
      ∀ state observations finalState finalObservations,
        (∀ row, row ∈ sourceRows → row ∈ state.requests) →
        executeActions scenario actions state observations =
          .ok (finalState, finalObservations) →
        ∀ row, row ∈ sourceRows → row ∈ finalState.requests := by
  intro actions
  induction actions with
  | nil =>
      intro sourceRows state observations finalState finalObservations hRows hExec
      simp only [executeActions] at hExec
      cases hExec
      exact hRows
  | cons action rest ih =>
      intro sourceRows state observations finalState finalObservations hRows hExec
      cases action with
      | approve actorId requestId =>
          let result := Rails.ApplicationWorld.approve
            (approvalConfig actorId scenario.total) requestId state
          have hRowsNext : ∀ row, row ∈ sourceRows → row ∈ result.1.requests := by
            intro row hSource
            have hCurrent := hRows row hSource
            cases hFound : state.requests.find? (fun candidate => candidate.id == requestId) with
            | none => simpa [result, Rails.ApplicationWorld.approve, hFound] using hCurrent
            | some found => simpa [result, Rails.ApplicationWorld.approve, hFound] using hCurrent
          have hExecTail : executeActions scenario rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          exact ih sourceRows result.1
            (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hRowsNext hExecTail
      | createRequest requestId employeeId actorId key =>
          let config := creationConfig actorId scenario.total scenario.requestDays state.usedDays
          let result := Rails.ApplicationWorld.create config requestId key state
          have hRowsNext : ∀ row, row ∈ sourceRows → row ∈ result.1.requests := by
            intro row hSource
            exact Rails.ApplicationWorld.create_preserves_existing_request_rows config
              requestId key state row (hRows row hSource)
          have hExecTail : executeActions scenario rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          exact ih sourceRows result.1
            (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hRowsNext hExecTail
      | expectStatus expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.status = expected
              · have hCheckBool : (last.status == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                exact ih sourceRows state observations finalState finalObservations hRows
                  hExecTail
              · have hCheckBool : (last.status == expected) = false := by
                  cases hBool : (last.status == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec
      | expectUsed expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.used = expected
              · have hCheckBool : (last.used == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                exact ih sourceRows state observations finalState finalObservations hRows
                  hExecTail
              · have hCheckBool : (last.used == expected) = false := by
                  cases hBool : (last.used == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec

/-- Every synthetic fixture request remains available after any successfully
    executed prefix, including prefixes with fresh creates. -/
theorem checkedScenario_prefix_preserves_fixture_rows
    (checked : CheckedScenario) (preActions : List Action)
    (_hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations)) :
    ∀ fixtureId, fixtureId ∈ fixtureRequestIds checked.value.actions →
      ∃ row, row ∈ state.requests ∧ row.id = fixtureId ∧
        row.requestedDays = checked.value.requestDays := by
  have hPersists := executeActions_preserves_input_rows checked.value preActions
    (initialState checked.value).requests (initialState checked.value) [] state observations
    (by intro row hRow; exact hRow) hPrefix
  intro fixtureId hFixture
  let row := scenarioRequestRow fixtureId checked.value.requestDays s!"fixture-{fixtureId}"
  have hInitial : row ∈ (initialState checked.value).requests := by
    change row ∈ (fixtureRequestIds checked.value.actions).map (fun requestId =>
      { id := requestId, requestedDays := checked.value.requestDays,
        idempotencyKey := s!"fixture-{requestId}" })
    exact List.mem_map.mpr ⟨fixtureId, hFixture, by simp [row, scenarioRequestRow]⟩
  have hCurrent := hPersists row hInitial
  exact ⟨row, hCurrent, rfl, rfl⟩

theorem find_requestRow_with_id_and_days (rows : List RequestRow) (requestId requestDays : Nat)
    (hPresent : ∃ row, row ∈ rows ∧ row.id = requestId)
    (hDays : ∀ row, row ∈ rows → row.requestedDays = requestDays) :
    ∃ row, rows.find? (fun candidate => candidate.id == requestId) = some row ∧
      row.id = requestId ∧ row.requestedDays = requestDays := by
  induction rows with
  | nil => rcases hPresent with ⟨row, hRow, _⟩; simp at hRow
  | cons head tail ih =>
      by_cases hHead : head.id == requestId
      · refine ⟨head, by simp [hHead], beq_iff_eq.mp hHead, ?_⟩
        exact hDays head (by simp)
      · obtain ⟨candidate, hMember, hId⟩ := hPresent
        simp only [List.mem_cons] at hMember
        rcases hMember with hEq | hTail
        · subst candidate
          have hMatch : head.id == requestId := by simp [hId]
          exact False.elim (hHead hMatch)
        · have hTailDays : ∀ row, row ∈ tail → row.requestedDays = requestDays := by
            intro row hRow
            exact hDays row (List.mem_cons_of_mem _ hRow)
          obtain ⟨row, hFind, hRowId, hRowDays⟩ := ih ⟨candidate, hTail, hId⟩ hTailDays
          exact ⟨row, by simp [hHead, hFind], hRowId, hRowDays⟩

theorem executeActions_observationCount (scenario : Scenario) :
    ∀ actions state observations finalState finalObservations,
      executeActions scenario actions state observations =
        .ok (finalState, finalObservations) →
      finalObservations.length = observations.length + runOperationCount actions := by
  intro actions
  induction actions with
  | nil =>
      intro state observations finalState finalObservations hExec
      simp only [executeActions] at hExec
      cases hExec
      simp [runOperationCount]
  | cons action rest ih =>
      intro state observations finalState finalObservations hExec
      cases action with
      | approve actorId requestId =>
          let result := Rails.ApplicationWorld.approve
            (approvalConfig actorId scenario.total) requestId state
          have hTail : executeActions scenario rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          have hCount := ih result.1
            (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hTail
          simp [runOperationCount] at hCount ⊢
          omega
      | createRequest requestId employeeId actorId key =>
          let result := Rails.ApplicationWorld.create
            (creationConfig actorId scenario.total scenario.requestDays state.usedDays)
            requestId key state
          have hTail : executeActions scenario rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          have hCount := ih result.1
            (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hTail
          simp [runOperationCount] at hCount ⊢
          omega
      | expectStatus expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.status = expected
              · have hCheckBool : (last.status == expected) = true := beq_iff_eq.mpr hCheck
                have hTail : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                have hCount := ih state observations finalState finalObservations hTail
                simpa [runOperationCount] using hCount
              · have hCheckBool : (last.status == expected) = false := by
                  cases hBool : (last.status == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp_all
                cases hExec
      | expectUsed expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.used = expected
              · have hCheckBool : (last.used == expected) = true := beq_iff_eq.mpr hCheck
                have hTail : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                have hCount := ih state observations finalState finalObservations hTail
                simpa [runOperationCount] using hCount
              · have hCheckBool : (last.used == expected) = false := by
                  cases hBool : (last.used == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp_all
                cases hExec

/-- Successful execution of any suffix containing only scenario actions keeps
    every request row within the scenario's explicit-create/fixture provenance.
    This is the state invariant used by the create correspondence proof. -/
theorem executeActions_preserves_row_support (scenario : Scenario) :
    ∀ actions, (∀ action, action ∈ actions → action ∈ scenario.actions) →
      ∀ state observations finalState finalObservations,
        scenarioRowsSupported scenario state →
        executeActions scenario actions state observations =
          .ok (finalState, finalObservations) →
        scenarioRowsSupported scenario finalState := by
  intro actions
  induction actions with
  | nil =>
      intro hContained state observations finalState finalObservations hSupported hExec
      simp [executeActions] at hExec
      rcases hExec with ⟨rfl, rfl⟩
      exact hSupported
  | cons action rest ih =>
      intro hContained state observations finalState finalObservations hSupported hExec
      cases action with
      | approve actorId requestId =>
          let result := Rails.ApplicationWorld.approve
            (approvalConfig actorId scenario.total) requestId state
          have hNext : scenarioRowsSupported scenario result.1 := by
            exact approve_preserves_row_support scenario state actorId requestId hSupported
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          have hExec' : executeActions scenario rest result.1 (observations ++
              [{ status := statusNumber result.2, used := result.1.usedDays }]) =
              .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          exact ih hTailContained result.1 (observations ++
            [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hNext hExec'
      | createRequest requestId employeeId actorId key =>
          let result := Rails.ApplicationWorld.create
            (creationConfig actorId scenario.total scenario.requestDays state.usedDays)
            requestId key state
          have hCurrent : Action.createRequest requestId employeeId actorId key ∈
              scenario.actions := hContained _ (by simp)
          have hPair : (requestId, key) ∈ createKeyPairs scenario.actions := by
            unfold createKeyPairs
            exact List.mem_filterMap.mpr ⟨
              Action.createRequest requestId employeeId actorId key, hCurrent, rfl⟩
          have hNext : scenarioRowsSupported scenario result.1 := by
            exact create_preserves_row_support scenario state requestId actorId key
              hSupported hPair
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          have hExec' : executeActions scenario rest result.1 (observations ++
              [{ status := statusNumber result.2, used := result.1.usedDays }]) =
              .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          exact ih hTailContained result.1 (observations ++
            [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hNext hExec'
      | expectStatus expected =>
          simp only [executeActions] at hExec
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              rw [hLast] at hExec
              by_cases hCheck : last.status = expected
              · have hExec' : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheck] using hExec
                exact ih hTailContained state observations finalState finalObservations
                  hSupported hExec'
              · have hCheckBool : (last.status == expected) = false := by
                  cases hBool : (last.status == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hCheckBool] at hExec
                cases hExec
      | expectUsed expected =>
          simp only [executeActions] at hExec
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              rw [hLast] at hExec
              by_cases hCheck : last.used = expected
              · have hExec' : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheck] using hExec
                exact ih hTailContained state observations finalState finalObservations
                  hSupported hExec'
              · have hCheckBool : (last.used == expected) = false := by
                  cases hBool : (last.used == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hCheckBool] at hExec
                cases hExec

theorem checkedScenario_prefix_fixture_findable
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (fixtureId : Nat) (hFixture : fixtureId ∈ fixtureRequestIds checked.value.actions) :
    ∃ row, state.requests.find? (fun candidate => candidate.id == fixtureId) = some row ∧
      row.id = fixtureId ∧ row.requestedDays = checked.value.requestDays := by
  obtain ⟨persisted, hPersisted, hPersistedId, _hPersistedDays⟩ :=
    checkedScenario_prefix_preserves_fixture_rows checked preActions hContained state
      observations hPrefix fixtureId hFixture
  have hRowsSupported := executeActions_preserves_row_support checked.value preActions
    hContained (initialState checked.value) [] state observations
    (initialState_rows_supported checked.value) hPrefix
  have hDays : ∀ row, row ∈ state.requests → row.requestedDays = checked.value.requestDays := by
    intro row hRow
    rcases hRowsSupported row hRow with hCreated | hFixtureRow
    · rcases hCreated with ⟨_, _, _, _, hRequestDays, _⟩
      exact hRequestDays
    · rcases hFixtureRow with ⟨_, _, _, hRequestDays, _⟩
      exact hRequestDays
  exact find_requestRow_with_id_and_days state.requests fixtureId checked.value.requestDays
    ⟨persisted, hPersisted, hPersistedId⟩ hDays

/-- Chronology plus create-state correspondence classifies every approval
    target after a successful prefix: it has a findable row, or its prior
    create is classified as rejected. -/
theorem checkedScenario_approval_findable_from_prefix
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (acceptedPairs : List (Nat × String))
    (hCorresponds : semanticCreateStateCorresponds checked.value acceptedPairs state)
    (rejected : List Nat) (actorId requestId : Nat) (rest : List Action)
    (hApproval : Action.approve actorId requestId ∈ checked.value.actions)
    (hChronology : chronologyValid (createdRequestIds checked.value.actions)
      (createdRequestIds preActions) true (.approve actorId requestId :: rest) = true)
    (hSeenClass : ∀ seenId, seenId ∈ createdRequestIds preActions →
      (∃ pair, pair ∈ acceptedPairs ∧ pair.1 = seenId) ∨ seenId ∈ rejected) :
    (∃ row, state.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
      row.id = requestId ∧ row.requestedDays = checked.value.requestDays) ∨
      requestId ∈ rejected := by
  rcases chronologyValid_approval_has_prior_create_or_fixture checked.value.actions
      (createdRequestIds preActions) actorId requestId rest hChronology hApproval with
    hSeen | hFixture
  · rcases hSeenClass requestId hSeen with hAccepted | hRejected
    · obtain ⟨pair, hPair, hPairId⟩ := hAccepted
      obtain ⟨row, hRow, hRowId, hDays, _hKey⟩ := hCorresponds.2 pair hPair
      exact Or.inl <| find_requestRow_with_id_and_days state.requests requestId
        checked.value.requestDays ⟨row, hRow, hRowId.trans hPairId⟩
        (by
          intro candidate hCandidate
          have hRows := executeActions_preserves_row_support checked.value preActions
            hContained (initialState checked.value) [] state observations
            (initialState_rows_supported checked.value) hPrefix
          rcases hRows candidate hCandidate with hCreated | hFixtureRow
          · rcases hCreated with ⟨_, _, _, _, hRequestDays, _⟩
            exact hRequestDays
          · rcases hFixtureRow with ⟨_, _, _, hRequestDays, _⟩
            exact hRequestDays)
    · exact Or.inr hRejected
  · exact Or.inl <| checkedScenario_prefix_fixture_findable checked preActions hContained state
      observations hPrefix requestId hFixture

/-- If a prior create is known not to be rejected, the row-or-rejection
    alternative above yields the concrete request row needed by approval. -/
theorem checkedScenario_approval_findable_from_prefix_of_not_rejected
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (acceptedPairs : List (Nat × String))
    (hCorresponds : semanticCreateStateCorresponds checked.value acceptedPairs state)
    (rejected : List Nat) (actorId requestId : Nat) (rest : List Action)
    (hApproval : Action.approve actorId requestId ∈ checked.value.actions)
    (hChronology : chronologyValid (createdRequestIds checked.value.actions)
      (createdRequestIds preActions) true (.approve actorId requestId :: rest) = true)
    (hSeenClass : ∀ seenId, seenId ∈ createdRequestIds preActions →
      (∃ pair, pair ∈ acceptedPairs ∧ pair.1 = seenId) ∨ seenId ∈ rejected)
    (hNotRejected : requestId ∉ rejected) :
    ∃ row, state.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
      row.id = requestId ∧ row.requestedDays = checked.value.requestDays := by
  rcases checkedScenario_approval_findable_from_prefix checked preActions hContained state
      observations hPrefix acceptedPairs hCorresponds rejected actorId requestId rest
      hApproval hChronology hSeenClass with hFound | hRejected
  · exact hFound
  · exact False.elim (hNotRejected hRejected)

theorem executeActions_preserves_balance (scenario : Scenario) :
    ∀ actions, (∀ action, action ∈ actions → action ∈ scenario.actions) →
      ∀ state observations finalState finalObservations,
        state.usedDays ≤ scenario.total →
        executeActions scenario actions state observations =
          .ok (finalState, finalObservations) →
        finalState.usedDays ≤ scenario.total := by
  intro actions
  induction actions with
  | nil =>
      intro hContained state observations finalState finalObservations hWithin hExec
      simp [executeActions] at hExec
      rcases hExec with ⟨rfl, rfl⟩
      exact hWithin
  | cons action rest ih =>
      intro hContained state observations finalState finalObservations hWithin hExec
      cases action with
      | approve actorId requestId =>
          let result := Rails.ApplicationWorld.approve
            (approvalConfig actorId scenario.total) requestId state
          have hNext : result.1.usedDays ≤ scenario.total := by
            exact Rails.ApplicationWorld.approve_preserves_balance
              (approvalConfig actorId scenario.total)
              requestId state hWithin rfl
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          have hExec' : executeActions scenario rest result.1 (observations ++
              [{ status := statusNumber result.2, used := result.1.usedDays }]) =
              .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          exact ih hTailContained result.1 (observations ++
            [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hNext hExec'
      | createRequest requestId _ actorId key =>
          let config := creationConfig actorId scenario.total scenario.requestDays state.usedDays
          let result := Rails.ApplicationWorld.create config requestId key state
          have hNext : result.1.usedDays ≤ scenario.total := by
            exact Rails.ApplicationWorld.create_preserves_balance config requestId key state hWithin
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          have hExec' : executeActions scenario rest result.1 (observations ++
              [{ status := statusNumber result.2, used := result.1.usedDays }]) =
              .ok (finalState, finalObservations) := by
            simpa only [executeActions, config, result] using hExec
          exact ih hTailContained result.1 (observations ++
            [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hNext hExec'
      | expectStatus expected =>
          simp only [executeActions] at hExec
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              rw [hLast] at hExec
              by_cases hCheck : last.status = expected
              · have hExec' : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheck] using hExec
                exact ih hTailContained state observations finalState finalObservations
                  hWithin hExec'
              · have hCheckBool : (last.status == expected) = false := by
                  cases hBool : (last.status == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hCheckBool] at hExec
                cases hExec
      | expectUsed expected =>
          simp only [executeActions] at hExec
          have hTailContained : ∀ action, action ∈ rest → action ∈ scenario.actions := by
            intro tailAction hTail
            exact hContained tailAction (List.mem_cons_of_mem _ hTail)
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              rw [hLast] at hExec
              by_cases hCheck : last.used = expected
              · have hExec' : executeActions scenario rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheck] using hExec
                exact ih hTailContained state observations finalState finalObservations
                  hWithin hExec'
              · have hCheckBool : (last.used == expected) = false := by
                  cases hBool : (last.used == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hCheckBool] at hExec
                cases hExec

/-- A successful Rails execution prefix maintains a semantic accepted-create
    set whose key/id rows agree exactly with persisted rows. This closes the
    local create correspondence lemmas under arbitrary interleavings of
    creates, approvals, and observation assertions. -/
theorem executeActions_preserves_semanticCreateStateCorresponds
    (checked : CheckedScenario) :
    ∀ actions, (∀ action, action ∈ actions → action ∈ checked.value.actions) →
      ∀ acceptedPairs state observations finalState finalObservations,
        semanticCreateStateCorresponds checked.value acceptedPairs state →
        (∀ pair, pair ∈ acceptedPairs → pair ∈ createKeyPairs checked.value.actions) →
        state.usedDays ≤ checked.value.total →
        executeActions checked.value actions state observations =
          .ok (finalState, finalObservations) →
        ∃ finalPairs, semanticCreateStateCorresponds checked.value finalPairs finalState ∧
          (∀ pair, pair ∈ finalPairs → pair ∈ createKeyPairs checked.value.actions) := by
  intro actions
  induction actions with
  | nil =>
      intro hContained acceptedPairs state observations finalState finalObservations
        hCorresponds hAcceptedContained hWithin hExec
      simp only [executeActions] at hExec
      cases hExec
      exact ⟨acceptedPairs, hCorresponds, hAcceptedContained⟩
  | cons action rest ih =>
      intro hContained acceptedPairs state observations finalState finalObservations
        hCorresponds hAcceptedContained hWithin hExec
      have hTailContained : ∀ nextAction, nextAction ∈ rest →
          nextAction ∈ checked.value.actions := by
        intro nextAction hNext
        exact hContained nextAction (List.mem_cons_of_mem _ hNext)
      cases action with
      | approve actorId requestId =>
          let result := Rails.ApplicationWorld.approve
            (approvalConfig actorId checked.value.total) requestId state
          have hExecTail : executeActions checked.value rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          have hNextCorresponds :
              semanticCreateStateCorresponds checked.value acceptedPairs result.1 := by
            exact approve_preserves_semanticCreateStateCorresponds checked.value acceptedPairs
              state hCorresponds actorId requestId
          have hNextWithin : result.1.usedDays ≤ checked.value.total := by
            exact Rails.ApplicationWorld.approve_preserves_balance
              (approvalConfig actorId checked.value.total) requestId state hWithin rfl
          obtain ⟨finalPairs, hFinalCorresponds, hFinalContained⟩ :=
            ih hTailContained acceptedPairs result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
              finalState finalObservations hNextCorresponds hAcceptedContained hNextWithin
              hExecTail
          exact ⟨finalPairs, hFinalCorresponds, hFinalContained⟩
      | createRequest requestId employeeId actorId key =>
          have hCurrent : Action.createRequest requestId employeeId actorId key ∈
              checked.value.actions := hContained _ (by simp)
          have hSupported := checkedScenario_create_action_supported checked
            requestId employeeId actorId key hCurrent
          rcases hSupported with ⟨_hRequestId, _hEmployeeId, hActorId⟩
          subst actorId
          have hPair : (requestId, key) ∈ createKeyPairs checked.value.actions := by
            unfold createKeyPairs
            exact List.mem_filterMap.mpr ⟨
              Action.createRequest requestId employeeId 1 key, hCurrent, rfl⟩
          obtain ⟨hCreateMap, hFixtureKeys⟩ := checkedScenario_static_consistency checked
          let result := Rails.ApplicationWorld.create
            (creationConfig 1 checked.value.total checked.value.requestDays state.usedDays)
            requestId key state
          have hExecTail : executeActions checked.value rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          have hNextWithin : result.1.usedDays ≤ checked.value.total := by
            exact Rails.ApplicationWorld.create_preserves_balance
              (creationConfig 1 checked.value.total checked.value.requestDays state.usedDays)
              requestId key state hWithin
          have hNextCorresponds :
              ∃ nextPairs, semanticCreateStateCorresponds checked.value nextPairs result.1 ∧
                (∀ pair, pair ∈ nextPairs → pair ∈ createKeyPairs checked.value.actions) := by
            cases hCreated : acceptedPairs.contains (requestId, key) with
            | false =>
                have hNotMember : (requestId, key) ∉ acceptedPairs := by
                  simpa [List.contains_iff_mem] using hCreated
                have hStep := semanticFreshCreate_preserves_correspondence_of_valid_prefix
                  checked.value acceptedPairs state requestId key hCorresponds
                  hAcceptedContained hPair hCreateMap hFixtureKeys hWithin
                  (checkedScenario_positive_parameters checked).2 hCreated
                refine ⟨(semanticCreateStep checked.value.total checked.value.requestDays
                    state.usedDays requestId key acceptedPairs []).1, hStep, ?_⟩
                intro pair hMem
                -- The create step either keeps the old accepted set or prepends
                -- the current pair; both cases remain within the checked map.
                by_cases hFits : state.usedDays + checked.value.requestDays ≤ checked.value.total
                · change pair ∈ (semanticCreateStep checked.value.total checked.value.requestDays
                    state.usedDays requestId key acceptedPairs []).1 at hMem
                  have hNotOver : ¬ state.usedDays + checked.value.requestDays >
                      checked.value.total := by omega
                  have hPairStep :
                      (semanticCreateStep checked.value.total checked.value.requestDays
                        state.usedDays requestId key acceptedPairs []).1 =
                        (requestId, key) :: acceptedPairs := by
                    simp [semanticCreateStep, hNotMember, hNotOver]
                  rw [hPairStep] at hMem
                  rcases List.mem_cons.mp hMem with hHead | hTail
                  · have hEq : (requestId, key) = pair := hHead.symm
                    cases pair with
                    | mk pairId pairKey =>
                        simp only [Prod.mk.injEq] at hEq
                        rcases hEq with ⟨rfl, rfl⟩
                        exact hPair
                  · exact hAcceptedContained pair hTail
                · have hNotFits : ¬ state.usedDays + checked.value.requestDays ≤ checked.value.total := hFits
                  have hOver : state.usedDays + checked.value.requestDays > checked.value.total := by omega
                  have hNotMember : (requestId, key) ∉ acceptedPairs := by
                    simpa [List.contains_iff_mem] using hCreated
                  change pair ∈ (semanticCreateStep checked.value.total checked.value.requestDays
                    state.usedDays requestId key acceptedPairs []).1 at hMem
                  have hPairStep :
                      (semanticCreateStep checked.value.total checked.value.requestDays
                        state.usedDays requestId key acceptedPairs []).1 = acceptedPairs := by
                    simp [semanticCreateStep, hNotMember, hOver]
                  rw [hPairStep] at hMem
                  exact hAcceptedContained pair hMem
            | true =>
                have hMember : (requestId, key) ∈ acceptedPairs := by
                  simpa [List.contains_iff_mem] using hCreated
                have hStep := semanticReplayCreate_preserves_correspondence_of_valid_prefix
                  checked.value acceptedPairs state requestId key hCorresponds
                  hAcceptedContained hPair hCreateMap hFixtureKeys hCreated
                refine ⟨acceptedPairs, ?_, hAcceptedContained⟩
                simpa [semanticCreateStep, hMember, result] using hStep
          rcases hNextCorresponds with ⟨nextPairs, hNextCorresponds, hNextContained⟩
          obtain ⟨finalPairs, hFinalCorresponds, hFinalContained⟩ :=
            ih hTailContained nextPairs result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
              finalState finalObservations hNextCorresponds hNextContained hNextWithin hExecTail
          exact ⟨finalPairs, hFinalCorresponds, hFinalContained⟩
      | expectStatus expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.status = expected
              · have hCheckBool : (last.status == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions checked.value rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                exact ih hTailContained acceptedPairs state observations finalState
                  finalObservations hCorresponds hAcceptedContained hWithin hExecTail
              · have hCheckBool : (last.status == expected) = false := by
                  cases hBool : (last.status == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec

      | expectUsed expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.used = expected
              · have hCheckBool : (last.used == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions checked.value rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                exact ih hTailContained acceptedPairs state observations finalState
                  finalObservations hCorresponds hAcceptedContained hWithin hExecTail
              · have hCheckBool : (last.used == expected) = false := by
                  cases hBool : (last.used == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec

/-- Joint prefix simulation for accepted and rejected semantic creates. The
    validator's accepted-pair and rejected-ID accumulators can be maintained
    together with the Rails row state through every successful action prefix. -/
theorem executeActions_preserves_semanticCreateAndRejectedStateCorresponds
    (checked : CheckedScenario) :
    ∀ actions, (∀ action, action ∈ actions → action ∈ checked.value.actions) →
      ∀ acceptedPairs rejected (seenIds : List Nat) state observations finalState finalObservations,
        semanticCreateStateCorresponds checked.value acceptedPairs state →
        (∀ pair, pair ∈ acceptedPairs → pair ∈ createKeyPairs checked.value.actions) →
        semanticRejectedStateCorresponds checked.value rejected state →
        (∀ requestId, requestId ∈ seenIds →
          (∃ pair, pair ∈ acceptedPairs ∧ pair.1 = requestId) ∨ requestId ∈ rejected) →
        state.usedDays ≤ checked.value.total →
        executeActions checked.value actions state observations =
          .ok (finalState, finalObservations) →
        ∃ finalPairs finalRejected,
          semanticCreateStateCorresponds checked.value finalPairs finalState ∧
          (∀ pair, pair ∈ finalPairs → pair ∈ createKeyPairs checked.value.actions) ∧
          semanticRejectedStateCorresponds checked.value finalRejected finalState ∧
          (∀ requestId, requestId ∈ seenIds ∨ requestId ∈ createdRequestIds actions →
            (∃ pair, pair ∈ finalPairs ∧ pair.1 = requestId) ∨ requestId ∈ finalRejected) := by
  intro actions
  induction actions with
  | nil =>
      intro hContained acceptedPairs rejected seenIds state observations finalState finalObservations
        hCorresponds hAcceptedContained hRejected hSeenClass hWithin hExec
      simp only [executeActions] at hExec
      cases hExec
      exact ⟨acceptedPairs, rejected, hCorresponds, hAcceptedContained, hRejected, by
        intro requestId hRequestId
        rcases hRequestId with hSeen | hNone
        · exact hSeenClass requestId hSeen
        · simp [createdRequestIds] at hNone⟩
  | cons action rest ih =>
      intro hContained acceptedPairs rejected seenIds state observations finalState finalObservations
        hCorresponds hAcceptedContained hRejected hSeenClass hWithin hExec
      have hTailContained : ∀ nextAction, nextAction ∈ rest →
          nextAction ∈ checked.value.actions := by
        intro nextAction hNext
        exact hContained nextAction (List.mem_cons_of_mem _ hNext)
      cases action with
      | approve actorId requestId =>
          let result := Rails.ApplicationWorld.approve
            (approvalConfig actorId checked.value.total) requestId state
          have hExecTail : executeActions checked.value rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          have hNextCorresponds :
              semanticCreateStateCorresponds checked.value acceptedPairs result.1 :=
            approve_preserves_semanticCreateStateCorresponds checked.value acceptedPairs
              state hCorresponds actorId requestId
          have hNextRejected :
              semanticRejectedStateCorresponds checked.value rejected result.1 :=
            approve_preserves_semanticRejectedStateCorresponds checked.value rejected
              state hRejected actorId requestId
          have hNextWithin : result.1.usedDays ≤ checked.value.total := by
            exact Rails.ApplicationWorld.approve_preserves_balance
              (approvalConfig actorId checked.value.total) requestId state hWithin rfl
          obtain ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained, hFinalRejected,
              hFinalHistory⟩ :=
            ih hTailContained acceptedPairs rejected seenIds result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
              finalState finalObservations hNextCorresponds hAcceptedContained hNextRejected
              hSeenClass hNextWithin hExecTail
          exact ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained, hFinalRejected, by
            intro nextId hNextId
            apply hFinalHistory nextId
            rcases hNextId with hSeen | hCreated
            · exact Or.inl hSeen
            · exact Or.inr (by simpa [createdRequestIds] using hCreated)⟩
      | createRequest requestId employeeId actorId key =>
          have hCurrent : Action.createRequest requestId employeeId actorId key ∈
              checked.value.actions := hContained _ (by simp)
          have hSupported := checkedScenario_create_action_supported checked
            requestId employeeId actorId key hCurrent
          rcases hSupported with ⟨_hRequestId, _hEmployeeId, hActorId⟩
          subst actorId
          have hPair : (requestId, key) ∈ createKeyPairs checked.value.actions := by
            unfold createKeyPairs
            exact List.mem_filterMap.mpr ⟨
              Action.createRequest requestId employeeId 1 key, hCurrent, rfl⟩
          obtain ⟨hCreateMap, hFixtureKeys⟩ := checkedScenario_static_consistency checked
          let result := Rails.ApplicationWorld.create
            (creationConfig 1 checked.value.total checked.value.requestDays state.usedDays)
            requestId key state
          have hExecTail : executeActions checked.value rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          have hNextWithin : result.1.usedDays ≤ checked.value.total := by
            exact Rails.ApplicationWorld.create_preserves_balance
              (creationConfig 1 checked.value.total checked.value.requestDays state.usedDays)
              requestId key state hWithin
          have hNextPairs :
              ∃ nextPairs,
                nextPairs = (semanticCreateStep checked.value.total checked.value.requestDays
                  state.usedDays requestId key acceptedPairs rejected).1 ∧
                semanticCreateStateCorresponds checked.value nextPairs result.1 ∧
                (∀ pair, pair ∈ nextPairs → pair ∈ createKeyPairs checked.value.actions) := by
            cases hCreated : acceptedPairs.contains (requestId, key) with
            | false =>
                have hStep := semanticFreshCreate_preserves_correspondence_of_valid_prefix
                  checked.value acceptedPairs state requestId key hCorresponds
                  hAcceptedContained hPair hCreateMap hFixtureKeys hWithin
                  (checkedScenario_positive_parameters checked).2 hCreated
                have hNotMember : (requestId, key) ∉ acceptedPairs := by
                  simpa [List.contains_iff_mem] using hCreated
                have hStepAligned : semanticCreateStateCorresponds checked.value
                    (semanticCreateStep checked.value.total checked.value.requestDays
                      state.usedDays requestId key acceptedPairs rejected).1 result.1 := by
                  by_cases hFits : state.usedDays + checked.value.requestDays ≤ checked.value.total
                  · have hNotOver : ¬ state.usedDays + checked.value.requestDays >
                        checked.value.total := by omega
                    simpa [semanticCreateStep, hNotMember, hNotOver, result] using hStep
                  · have hOver : state.usedDays + checked.value.requestDays >
                        checked.value.total := by omega
                    simpa [semanticCreateStep, hNotMember, hOver, result] using hStep
                refine ⟨(semanticCreateStep checked.value.total checked.value.requestDays
                    state.usedDays requestId key acceptedPairs rejected).1, rfl, hStepAligned, ?_⟩
                intro pair hMem
                by_cases hFits : state.usedDays + checked.value.requestDays ≤ checked.value.total
                · change pair ∈ (semanticCreateStep checked.value.total checked.value.requestDays
                    state.usedDays requestId key acceptedPairs rejected).1 at hMem
                  have hNotOver : ¬ state.usedDays + checked.value.requestDays >
                      checked.value.total := by omega
                  have hNotMember : (requestId, key) ∉ acceptedPairs := by
                    simpa [List.contains_iff_mem] using hCreated
                  have hPairStep :
                      (semanticCreateStep checked.value.total checked.value.requestDays
                        state.usedDays requestId key acceptedPairs rejected).1 =
                        (requestId, key) :: acceptedPairs := by
                    simp [semanticCreateStep, hNotMember, hNotOver]
                  rw [hPairStep] at hMem
                  rcases List.mem_cons.mp hMem with hHead | hTail
                  · have hEq : (requestId, key) = pair := hHead.symm
                    cases pair with
                    | mk pairId pairKey =>
                        simp only [Prod.mk.injEq] at hEq
                        rcases hEq with ⟨rfl, rfl⟩
                        exact hPair
                  · exact hAcceptedContained pair hTail
                · have hOver : state.usedDays + checked.value.requestDays >
                      checked.value.total := by omega
                  have hNotMember : (requestId, key) ∉ acceptedPairs := by
                    simpa [List.contains_iff_mem] using hCreated
                  change pair ∈ (semanticCreateStep checked.value.total checked.value.requestDays
                    state.usedDays requestId key acceptedPairs rejected).1 at hMem
                  have hPairStep :
                      (semanticCreateStep checked.value.total checked.value.requestDays
                        state.usedDays requestId key acceptedPairs rejected).1 = acceptedPairs := by
                    simp [semanticCreateStep, hNotMember, hOver]
                  rw [hPairStep] at hMem
                  exact hAcceptedContained pair hMem
            | true =>
                have hMember : (requestId, key) ∈ acceptedPairs := by
                  simpa [List.contains_iff_mem] using hCreated
                have hStep := semanticReplayCreate_preserves_correspondence_of_valid_prefix
                  checked.value acceptedPairs state requestId key hCorresponds
                  hAcceptedContained hPair hCreateMap hFixtureKeys hCreated
                refine ⟨acceptedPairs, ?_, ?_, hAcceptedContained⟩
                · simp [semanticCreateStep, hMember]
                simpa [semanticCreateStep, hMember, result] using hStep
          have hNextRejected :
              ∃ nextRejected,
                nextRejected = (semanticCreateStep checked.value.total checked.value.requestDays
                  state.usedDays requestId key acceptedPairs rejected).2 ∧
                semanticRejectedStateCorresponds checked.value nextRejected result.1 := by
            cases hCreated : acceptedPairs.contains (requestId, key) with
            | false =>
                have hFreshInfo := semanticCreateStateCorresponds_fresh_precondition
                  checked.value acceptedPairs state requestId key hCorresponds
                  hAcceptedContained hPair hCreateMap hFixtureKeys hCreated
                cases hFound : Rails.RequestCreation.findByKey key state.requests with
                | none =>
                    have hFreshId : requestId ∉ state.requests.map RequestRow.id := by
                      simpa [hFound] using hFreshInfo
                    refine ⟨(semanticCreateStep checked.value.total checked.value.requestDays
                        state.usedDays requestId key acceptedPairs rejected).2, rfl, ?_⟩
                    simpa [result] using
                      (semanticFreshCreate_preserves_semanticRejectedStateCorresponds
                        checked.value acceptedPairs rejected state requestId key hRejected
                        hWithin (checkedScenario_positive_parameters checked).2 hCreated
                        hFound hFreshId)
                | some row =>
                    simp [hFound] at hFreshInfo
            | true =>
                have hMember : (requestId, key) ∈ acceptedPairs := by
                  simpa [List.contains_iff_mem] using hCreated
                obtain ⟨existing, hExisting, hExistingId, hExistingDays, hExistingKey⟩ :=
                  hCorresponds.2 (requestId, key) hMember
                obtain ⟨row, hFound⟩ :=
                  Rails.RequestCreation.findByKey_some_of_mem_key hExisting hExistingKey
                have hRows := semanticCreateStateCorresponds_row_support checked.value
                  acceptedPairs state hCorresponds hAcceptedContained
                have hPrecondition := scenario_create_step_precondition checked.value state
                  requestId key hRows hPair hCreateMap hFixtureKeys
                have hPayload : row.id = requestId ∧
                    row.requestedDays = checked.value.requestDays := by
                  simpa [hFound] using hPrecondition
                refine ⟨rejected, ?_, ?_⟩
                · simp [semanticCreateStep, hMember]
                simpa [semanticCreateStep, hMember, result] using
                  (semanticReplayCreate_preserves_semanticRejectedStateCorresponds
                    checked.value acceptedPairs rejected state requestId key row hRejected
                    hCreated hFound hPayload.1 hPayload.2)
          rcases hNextPairs with ⟨nextPairs, hNextPairsEq, hNextCorresponds, hNextContained⟩
          rcases hNextRejected with ⟨nextRejected, hNextRejectedEq, hNextRejected⟩
          have hStepClass := semanticCreateStep_classifies_request checked.value.total
            checked.value.requestDays state.usedDays requestId key acceptedPairs rejected
          have hResultClass :
              (∃ pair, pair ∈ nextPairs ∧ pair.1 = requestId) ∨
                requestId ∈ nextRejected := by
            rw [hNextPairsEq, hNextRejectedEq]
            exact hStepClass
          have hNextSeenClass : ∀ id, id ∈ requestId :: seenIds →
              (∃ pair, pair ∈ nextPairs ∧ pair.1 = id) ∨ id ∈ nextRejected := by
            intro id hId
            rcases List.mem_cons.mp hId with hHead | hSeen
            · subst id
              exact hResultClass
            · rcases hSeenClass id hSeen with hAccepted | hRejected
              · rcases hAccepted with ⟨pair, hPair, hPairId⟩
                left
                exact ⟨pair, by
                  rw [hNextPairsEq]
                  exact semanticCreateStep_preserves_pair checked.value.total
                    checked.value.requestDays state.usedDays requestId key acceptedPairs
                    rejected pair hPair, hPairId⟩
              · right
                rw [hNextRejectedEq]
                exact semanticCreateStep_preserves_rejected_id checked.value.total
                  checked.value.requestDays state.usedDays requestId id key acceptedPairs
                  rejected hRejected
          obtain ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained, hFinalRejected,
              hFinalHistory⟩ :=
            ih hTailContained nextPairs nextRejected (requestId :: seenIds) result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
              finalState finalObservations hNextCorresponds hNextContained hNextRejected
              hNextSeenClass hNextWithin hExecTail
          exact ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained, hFinalRejected, by
            intro id hId
            rcases hId with hSeen | hCreated
            · apply hFinalHistory id
              exact Or.inl (List.mem_cons_of_mem _ hSeen)
            · have hCreated' : id = requestId ∨ id ∈ createdRequestIds rest := by
                simpa [createdRequestIds] using hCreated
              rcases hCreated' with hHead | hTail
              · subst id
                apply hFinalHistory requestId
                exact Or.inl (by simp)
              · apply hFinalHistory id
                exact Or.inr hTail⟩
      | expectStatus expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.status = expected
              · have hCheckBool : (last.status == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions checked.value rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                obtain ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained,
                    hFinalRejected, hFinalHistory⟩ :=
                  ih hTailContained acceptedPairs rejected seenIds state observations finalState
                    finalObservations hCorresponds hAcceptedContained hRejected hSeenClass
                    hWithin hExecTail
                exact ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained, hFinalRejected, by
                  intro id hId
                  apply hFinalHistory id
                  rcases hId with hSeen | hCreated
                  · exact Or.inl hSeen
                  · exact Or.inr (by simpa [createdRequestIds] using hCreated)⟩
              · have hCheckBool : (last.status == expected) = false := by
                  cases hBool : (last.status == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec
      | expectUsed expected =>
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.used = expected
              · have hCheckBool : (last.used == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions checked.value rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                obtain ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained,
                    hFinalRejected, hFinalHistory⟩ :=
                  ih hTailContained acceptedPairs rejected seenIds state observations finalState
                    finalObservations hCorresponds hAcceptedContained hRejected hSeenClass
                    hWithin hExecTail
                exact ⟨finalPairs, finalRejected, hFinalPairs, hFinalContained, hFinalRejected, by
                  intro id hId
                  apply hFinalHistory id
                  rcases hId with hSeen | hCreated
                  · exact Or.inl hSeen
                  · exact Or.inr (by simpa [createdRequestIds] using hCreated)⟩
              · have hCheckBool : (last.used == expected) = false := by
                  cases hBool : (last.used == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec

/-- From canonical fixture initialization, every successfully executed prefix
    of a checked scenario maintains both accepted-row and rejected-row
    correspondence. -/
theorem checkedScenario_prefix_semanticCreateAndRejectedStateCorresponds
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations)) :
    ∃ acceptedPairs rejected,
      semanticCreateStateCorresponds checked.value acceptedPairs state ∧
      (∀ pair, pair ∈ acceptedPairs → pair ∈ createKeyPairs checked.value.actions) ∧
      semanticRejectedStateCorresponds checked.value rejected state ∧
      (∀ requestId, requestId ∈ createdRequestIds preActions →
        (∃ pair, pair ∈ acceptedPairs ∧ pair.1 = requestId) ∨ requestId ∈ rejected) := by
  have hInitialAccepted := initialState_semanticCreateStateCorresponds checked.value
  have hInitialRejected := initialState_semanticRejectedStateCorresponds checked.value
  have hInitialWithin : (initialState checked.value).usedDays ≤ checked.value.total := by
    simp [initialState]
  obtain ⟨acceptedPairs, rejected, hCorresponds, hAcceptedContained, hRejected,
      hSeenClass⟩ := executeActions_preserves_semanticCreateAndRejectedStateCorresponds checked
    preActions hContained [] [] [] (initialState checked.value) [] state observations
    hInitialAccepted (by simp) hInitialRejected (by simp) hInitialWithin hPrefix
  exact ⟨acceptedPairs, rejected, hCorresponds, hAcceptedContained, hRejected, by
    intro requestId hRequestId
    apply hSeenClass requestId
    exact Or.inr hRequestId⟩

/-- Combining chronology with the successful-prefix create simulation yields
    a concrete dichotomy for each approval: its row exists, or its earlier
    create is recorded as a balance rejection. -/
theorem checkedScenario_approval_row_or_rejected_after_prefix
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (actorId requestId : Nat) (rest : List Action)
    (hApproval : Action.approve actorId requestId ∈ checked.value.actions)
    (hChronology : chronologyValid (createdRequestIds checked.value.actions)
      (createdRequestIds preActions) true (.approve actorId requestId :: rest) = true) :
    ∃ rejected, semanticRejectedStateCorresponds checked.value rejected state ∧
      ((∃ row, state.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
        row.id = requestId ∧ row.requestedDays = checked.value.requestDays) ∨
        requestId ∈ rejected) := by
  obtain ⟨acceptedPairs, rejected, hCorresponds, _hAcceptedContained, hRejected,
      hSeenClass⟩ := checkedScenario_prefix_semanticCreateAndRejectedStateCorresponds
    checked preActions hContained state observations hPrefix
  have hOutcome := checkedScenario_approval_findable_from_prefix checked preActions
    hContained state observations hPrefix acceptedPairs hCorresponds rejected actorId
    requestId rest hApproval hChronology hSeenClass
  exact ⟨rejected, hRejected, hOutcome⟩

/-- The source-level chronology proof for a checked scenario supplies the
    approval-position premise automatically when the action list is split at
    that approval. -/
theorem checkedScenario_approval_row_or_rejected_at_position
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (actorId requestId : Nat) (rest : List Action)
    (hPosition : checked.value.actions = preActions ++ (.approve actorId requestId :: rest)) :
    ∃ rejected, semanticRejectedStateCorresponds checked.value rejected state ∧
      ((∃ row, state.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
        row.id = requestId ∧ row.requestedDays = checked.value.requestDays) ∨
        requestId ∈ rejected) := by
  have hFuture : createdRequestIds checked.value.actions =
      createdRequestIds (preActions ++ (.approve actorId requestId :: rest)) :=
    congrArg createdRequestIds hPosition
  have hChronology := checkedScenario_chronologyValid checked
  rw [hPosition] at hChronology
  have hSuffix := chronologyValid_suffix_at_approval
    (createdRequestIds (preActions ++ (.approve actorId requestId :: rest)))
    [] false preActions actorId requestId rest hChronology
  have hSeen : ∀ id, id ∈ chronologySeenAfter preActions [] ↔
      id ∈ createdRequestIds preActions := by
    intro id
    simpa using chronologySeenAfter_mem preActions [] id
  have hChronologyPrefix := chronologyValid_congr_seen
    (createdRequestIds (preActions ++ (.approve actorId requestId :: rest)))
    (chronologySeenAfter preActions [])
    (createdRequestIds preActions) true (.approve actorId requestId :: rest) hSeen
  rw [hChronologyPrefix] at hSuffix
  rw [← hFuture] at hSuffix
  have hApproval : Action.approve actorId requestId ∈ checked.value.actions := by
    rw [hPosition]
    simp
  exact checkedScenario_approval_row_or_rejected_after_prefix checked preActions hContained
    state observations hPrefix actorId requestId rest hApproval hSuffix

/-- If the semantic walk also accepts the suffix beginning at this approval,
    its rejected-ID guard rules out the rejected alternative and guarantees a
    concrete Rails row for the request. -/
theorem checkedScenario_approval_row_present_at_position_of_semantic_suffix
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (acceptedPairs : List (Nat × String)) (rejected : List Nat)
    (hCorresponds : semanticCreateStateCorresponds checked.value acceptedPairs state)
    (hSeenClass : ∀ seenId, seenId ∈ createdRequestIds preActions →
      (∃ pair, pair ∈ acceptedPairs ∧ pair.1 = seenId) ∨ seenId ∈ rejected)
    (semanticUsed : Nat) (semanticApproved : List Nat)
    (actorId requestId : Nat) (rest : List Action)
    (hSemanticSuffix : semanticSequenceWalk checked.value.total checked.value.requestDays
      semanticUsed semanticApproved acceptedPairs rejected
      (.approve actorId requestId :: rest) = true)
    (hPosition : checked.value.actions = preActions ++ (.approve actorId requestId :: rest)) :
    ∃ row, state.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
      row.id = requestId ∧ row.requestedDays = checked.value.requestDays := by
  have hFuture : createdRequestIds checked.value.actions =
      createdRequestIds (preActions ++ (.approve actorId requestId :: rest)) :=
    congrArg createdRequestIds hPosition
  have hChronology := checkedScenario_chronologyValid checked
  rw [hPosition] at hChronology
  have hSuffix := chronologyValid_suffix_at_approval
    (createdRequestIds (preActions ++ (.approve actorId requestId :: rest)))
    [] false preActions actorId requestId rest hChronology
  have hSeen : ∀ id, id ∈ chronologySeenAfter preActions [] ↔
      id ∈ createdRequestIds preActions := by
    intro id
    simpa using chronologySeenAfter_mem preActions [] id
  have hChronologyPrefix := chronologyValid_congr_seen
    (createdRequestIds (preActions ++ (.approve actorId requestId :: rest)))
    (chronologySeenAfter preActions [])
    (createdRequestIds preActions) true (.approve actorId requestId :: rest) hSeen
  rw [hChronologyPrefix] at hSuffix
  rw [← hFuture] at hSuffix
  have hApproval : Action.approve actorId requestId ∈ checked.value.actions := by
    rw [hPosition]
    simp
  have hOutcome := checkedScenario_approval_findable_from_prefix checked preActions
    hContained state observations hPrefix acceptedPairs hCorresponds rejected actorId
    requestId rest hApproval hSuffix hSeenClass
  have hNotRejectedBool := semanticSequenceWalk_approval_not_rejected
    checked.value.total checked.value.requestDays semanticUsed semanticApproved
    acceptedPairs rejected actorId requestId rest hSemanticSuffix
  have hNotRejected : requestId ∉ rejected := by
    simpa [List.contains_iff_mem] using hNotRejectedBool
  rcases hOutcome with hRow | hRejected
  · exact hRow
  · exact False.elim (hNotRejected hRejected)

/-- The previous approval-row result can consume semantic suffix validity
    derived directly from `CheckedScenario.valid`, with its start state taken
    from the semantic execution of the preceding actions. -/
theorem checkedScenario_approval_row_present_at_position_of_checked_semantics
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (hCreateCorresponds : semanticCreateStateCorresponds checked.value
      (semanticSequenceRun checked.value.total checked.value.requestDays preActions
        { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).2.createdPairs
      state)
    (hSeenClass : ∀ seenId, seenId ∈ createdRequestIds preActions →
      (∃ pair, pair ∈ (semanticSequenceRun checked.value.total checked.value.requestDays
        preActions { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).2.createdPairs ∧
          pair.1 = seenId) ∨
        seenId ∈ (semanticSequenceRun checked.value.total checked.value.requestDays preActions
          { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).2.rejectedIds)
    (actorId requestId : Nat) (rest : List Action)
    (hPosition : checked.value.actions = preActions ++ (.approve actorId requestId :: rest)) :
    ∃ row, state.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
      row.id = requestId ∧ row.requestedDays = checked.value.requestDays := by
  let initial : SemanticSequenceState := {
    usedDays := 0
    approvedIds := []
    createdPairs := []
    rejectedIds := []
  }
  let semanticState := semanticSequenceRun checked.value.total checked.value.requestDays
    preActions initial |>.2
  have hSuffixRun := checkedScenario_semantic_suffix_valid_at_position checked preActions
    (.approve actorId requestId) rest hPosition
  have hSuffixWalk : semanticSequenceWalk checked.value.total checked.value.requestDays
      semanticState.usedDays semanticState.approvedIds semanticState.createdPairs
      semanticState.rejectedIds (.approve actorId requestId :: rest) = true := by
    calc
      _ = (semanticSequenceRun checked.value.total checked.value.requestDays
          (.approve actorId requestId :: rest) semanticState).1 :=
            (semanticSequenceRun_matches_walk checked.value.total checked.value.requestDays
              (.approve actorId requestId :: rest) semanticState.usedDays
              semanticState.approvedIds semanticState.createdPairs semanticState.rejectedIds).symm
      _ = true := by simpa [semanticState, initial] using hSuffixRun
  exact checkedScenario_approval_row_present_at_position_of_semantic_suffix checked
    preActions hContained state observations hPrefix
    semanticState.createdPairs semanticState.rejectedIds hCreateCorresponds hSeenClass
    semanticState.usedDays semanticState.approvedIds actorId requestId rest hSuffixWalk hPosition

/-- Starting from the canonical fixture state, every successfully executed
    prefix of a checked scenario has a semantic accepted-create set that is
    exactly represented by its Rails request rows (apart from fixture rows). -/
theorem checkedScenario_prefix_semanticCreateStateCorresponds
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations)) :
    ∃ acceptedPairs,
      semanticCreateStateCorresponds checked.value acceptedPairs state ∧
      (∀ pair, pair ∈ acceptedPairs → pair ∈ createKeyPairs checked.value.actions) := by
  have hInitialCorresponds := initialState_semanticCreateStateCorresponds checked.value
  have hInitialWithin : (initialState checked.value).usedDays ≤ checked.value.total := by
    simp [initialState]
  exact executeActions_preserves_semanticCreateStateCorresponds checked preActions hContained
    [] (initialState checked.value) [] state observations hInitialCorresponds
    (by simp) hInitialWithin hPrefix



theorem checkedScenario_create_precondition_after_prefix
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (requestId : Nat) (key : String)
    (hCreatePair : (requestId, key) ∈ createKeyPairs checked.value.actions) :
    match RequestCreation.findByKey key state.requests with
    | some row => row.id = requestId ∧ row.requestedDays = checked.value.requestDays
    | none => requestId ∉ state.requests.map RequestRow.id := by
  have hRows := executeActions_preserves_row_support checked.value preActions hContained
    (initialState checked.value) [] state observations
    (initialState_rows_supported checked.value) hPrefix
  obtain ⟨hCreateMap, hFixtureKeys⟩ := checkedScenario_static_consistency checked
  exact scenario_create_step_precondition checked.value state requestId key
    hRows hCreatePair hCreateMap hFixtureKeys

theorem checkedScenario_create_matches_quint_after_prefix
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (requestId : Nat) (key : String)
    (hCreatePair : (requestId, key) ∈ createKeyPairs checked.value.actions) :
    Rails.QuintCorrespondence.applicationCreateProjection
        (Rails.ApplicationWorld.create
          { owner := Rails.QuintCorrespondence.finiteOwner
            actor := Rails.QuintCorrespondence.finiteOwner
            totalDays := checked.value.total
            usedDays := 0
            requestDays := checked.value.requestDays
            tenureMonths := 12
            policy := ⟨5, 6, false⟩ }
          requestId key state) =
      Rails.QuintCorrespondence.quintCreateTransition Rails.QuintCorrespondence.finiteOwner
        Rails.QuintCorrespondence.finiteOwner checked.value.total state.usedDays
        checked.value.requestDays requestId key state := by
  have hConsistent := checkedScenario_create_precondition_after_prefix checked
    preActions hContained state observations hPrefix requestId key hCreatePair
  have hWithin : state.usedDays ≤ checked.value.total := by
    have hInitial : (initialState checked.value).usedDays ≤ checked.value.total := by
      simp [initialState]
    exact executeActions_preserves_balance checked.value preActions hContained
      (initialState checked.value) [] state observations hInitial hPrefix
  have hPositive := (checkedScenario_positive_parameters checked).2
  exact Rails.QuintCorrespondence.fixed_policy_application_create_matches_quint
    Rails.QuintCorrespondence.finiteOwner Rails.QuintCorrespondence.finiteOwner
    checked.value.total state.usedDays checked.value.requestDays requestId key state hWithin
    hPositive rfl (by decide) hConsistent

theorem checkedScenario_approval_matches_quint_after_prefix
    (checked : CheckedScenario) (preActions : List Action)
    (hContained : ∀ action, action ∈ preActions → action ∈ checked.value.actions)
    (state : Rails.ApplicationWorld.State) (observations : List Observation)
    (hPrefix : executeActions checked.value preActions (initialState checked.value) [] =
      .ok (state, observations))
    (actorId requestId : Nat)
    (hApproval : Action.approve actorId requestId ∈ checked.value.actions) :
    Rails.QuintCorrespondence.applicationStepProjection
        (Rails.ApplicationWorld.approve
          (approvalConfig actorId checked.value.total)
          requestId state) =
      Rails.QuintCorrespondence.quintApplicationApprovalStep actorId
        checked.value.total requestId state := by
  have hRows := executeActions_preserves_row_support checked.value preActions hContained
    (initialState checked.value) [] state observations
    (initialState_rows_supported checked.value) hPrefix
  have hWithin : state.usedDays ≤ checked.value.total := by
    have hInitial : (initialState checked.value).usedDays ≤ checked.value.total := by
      simp [initialState]
    exact executeActions_preserves_balance checked.value preActions hContained
      (initialState checked.value) [] state observations hInitial hPrefix
  have hRequestedPositive := (checkedScenario_positive_parameters checked).2
  have hPositive : ∀ row, row ∈ state.requests → 0 < row.requestedDays := by
    intro row hRow
    rcases hRows row hRow with hCreated | hFixture
    · rcases hCreated with ⟨_, _, _, _, hDays, _⟩
      rw [hDays]
      exact hRequestedPositive
    · rcases hFixture with ⟨_, _, _, hDays, _⟩
      rw [hDays]
      exact hRequestedPositive
  have hActor := checkedScenario_approval_actor_supported checked actorId requestId hApproval
  have hApprovalStep :=
    Rails.QuintCorrespondence.fixed_policy_application_approval_transition_matches_quint
      actorId checked.value.total requestId state hActor hWithin hPositive
  exact hApprovalStep

/-- On an existing supported row, Rails' approval transition implements the
    semantic walk's approval-state update. The relation compares approved IDs
    by membership because one model prepends and the other appends. -/
theorem applicationApproval_preserves_semanticApprovalStateCorresponds
    (scenario : Scenario) (semanticUsed : Nat) (semanticApproved : List Nat)
    (actorId requestId : Nat) (state : Rails.ApplicationWorld.State)
    (row : RequestRow)
    (hState : semanticApprovalStateCorresponds semanticUsed semanticApproved state)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : state.usedDays ≤ scenario.total)
    (hPositive : ∀ candidate, candidate ∈ state.requests → 0 < candidate.requestedDays)
    (hFound : state.requests.find? (fun candidate => candidate.id == requestId) = some row)
    (hRowDays : row.requestedDays = scenario.requestDays) :
    semanticApprovalStateCorresponds
      (semanticApprovalStateStep scenario.total scenario.requestDays semanticUsed
        actorId requestId semanticApproved).1
      (semanticApprovalStateStep scenario.total scenario.requestDays semanticUsed
        actorId requestId semanticApproved).2
      (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
        requestId state).1 := by
  have hProjection :=
    Rails.QuintCorrespondence.fixed_policy_application_approval_transition_matches_quint
      actorId scenario.total requestId state hActor hWithin hPositive
  have hApplicationState :
      (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
        requestId state).1 =
      (Rails.QuintCorrespondence.quintApplicationApprovalStep actorId
        scenario.total requestId state).1 := by
    have hFirst := congrArg Prod.fst hProjection
    simpa [Rails.QuintCorrespondence.applicationStepProjection, approvalConfig] using hFirst
  rw [hApplicationState]
  rcases hActor with hManager | hPeer
  · subst actorId
    by_cases hAlreadyApproved : requestId ∈ semanticApproved
    · have hAlreadyApprovedRails : requestId ∈ state.approvedRequestIds :=
        (hState.2 requestId).mp hAlreadyApproved
      constructor
      · simp [semanticApprovalStateStep, hAlreadyApproved]
        simpa [Rails.QuintCorrespondence.quintApplicationApprovalStep, hFound,
          Rails.QuintCorrespondence.quintApprovalTransition,
          Rails.QuintCorrespondence.quintApprovalAuthorized, hAlreadyApprovedRails] using hState.1
      · intro candidate
        simp [semanticApprovalStateStep, hAlreadyApproved,
          Rails.QuintCorrespondence.quintApplicationApprovalStep, hFound,
          Rails.QuintCorrespondence.quintApprovalTransition,
          Rails.QuintCorrespondence.quintApprovalAuthorized,
          hAlreadyApprovedRails]
        exact hState.2 candidate
    · have hNotAlreadyApprovedRails : requestId ∉ state.approvedRequestIds := by
        intro hMem
        exact hAlreadyApproved ((hState.2 requestId).mpr hMem)
      by_cases hFits : semanticUsed + scenario.requestDays ≤ scenario.total
      · have hFitsRails : state.usedDays + row.requestedDays ≤ scenario.total := by
          have hUsed : semanticUsed = state.usedDays := hState.1
          calc
            state.usedDays + row.requestedDays = semanticUsed + scenario.requestDays := by
              rw [hUsed, hRowDays]
            _ ≤ scenario.total := hFits
        constructor
        · simp [semanticApprovalStateStep, hAlreadyApproved, hFits]
          change semanticUsed + scenario.requestDays =
            (Rails.QuintCorrespondence.quintApplicationApprovalStep 10 scenario.total
              requestId state).1.usedDays
          simp [Rails.QuintCorrespondence.quintApplicationApprovalStep, hFound,
            Rails.QuintCorrespondence.quintApprovalTransition,
            Rails.QuintCorrespondence.quintApprovalAuthorized,
            hNotAlreadyApprovedRails, hFitsRails]
          calc
            semanticUsed + scenario.requestDays = state.usedDays + scenario.requestDays := by
              exact congrArg (fun used => used + scenario.requestDays) hState.1
            _ = state.usedDays + row.requestedDays := by rw [← hRowDays]
        · intro candidate
          simp [semanticApprovalStateStep, hAlreadyApproved, hFits,
          Rails.QuintCorrespondence.quintApplicationApprovalStep, hFound,
          Rails.QuintCorrespondence.quintApprovalTransition,
          Rails.QuintCorrespondence.quintApprovalAuthorized,
          hNotAlreadyApprovedRails, hFitsRails]
          constructor
          · intro h
            rcases h with hHead | hTail
            · exact Or.inr hHead
            · exact Or.inl ((hState.2 candidate).mp hTail)
          · intro h
            rcases h with hRails | hLast
            · exact Or.inr ((hState.2 candidate).mpr hRails)
            · subst candidate
              exact Or.inl rfl
      · have hNotFitsRails : ¬ state.usedDays + row.requestedDays ≤ scenario.total := by
          have hUsed : semanticUsed = state.usedDays := hState.1
          intro hRails
          apply hFits
          calc
            semanticUsed + scenario.requestDays = state.usedDays + row.requestedDays := by
              calc
                semanticUsed + scenario.requestDays = state.usedDays + scenario.requestDays :=
                  congrArg (fun used => used + scenario.requestDays) hUsed
                _ = state.usedDays + row.requestedDays := by rw [← hRowDays]
            _ ≤ scenario.total := hRails
        constructor
        · simp [semanticApprovalStateStep, hAlreadyApproved, hFits,
            Rails.QuintCorrespondence.quintApplicationApprovalStep, hFound,
            Rails.QuintCorrespondence.quintApprovalTransition,
            Rails.QuintCorrespondence.quintApprovalAuthorized,
            hNotAlreadyApprovedRails, hNotFitsRails]
          exact hState.1
        · intro candidate
          simp [semanticApprovalStateStep, hAlreadyApproved, hFits,
          Rails.QuintCorrespondence.quintApplicationApprovalStep, hFound,
          Rails.QuintCorrespondence.quintApprovalTransition,
          Rails.QuintCorrespondence.quintApprovalAuthorized,
          hNotAlreadyApprovedRails, hNotFitsRails]
          exact hState.2 candidate
  · subst actorId
    simp [semanticApprovalStateCorresponds, semanticApprovalStateStep,
      Rails.QuintCorrespondence.quintApplicationApprovalStep, hFound,
      Rails.QuintCorrespondence.quintApprovalTransition,
      Rails.QuintCorrespondence.quintApprovalAuthorized, hState.1, hState.2]

/-- A row-backed approval preserves the full semantic-run/Rails relation when
    its ID has not been rejected by a previous create. -/
theorem approve_preserves_semanticRunStateCorresponds
    (checked : CheckedScenario) (processed : List Action)
    (semantic : SemanticSequenceState) (state : Rails.ApplicationWorld.State)
    (hCorresponds : semanticRunStateCorresponds checked processed semantic state)
    (actorId requestId : Nat) (row : RequestRow)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hFound : state.requests.find? (fun candidate => candidate.id == requestId) = some row)
    (hRowDays : row.requestedDays = checked.value.requestDays) :
    semanticRunStateCorresponds checked (processed ++ [.approve actorId requestId])
      { semantic with
        usedDays := (semanticApprovalStateStep checked.value.total checked.value.requestDays
          semantic.usedDays actorId requestId semantic.approvedIds).1
        approvedIds := (semanticApprovalStateStep checked.value.total checked.value.requestDays
          semantic.usedDays actorId requestId semantic.approvedIds).2 }
      (Rails.ApplicationWorld.approve (approvalConfig actorId checked.value.total)
        requestId state).1 := by
  rcases hCorresponds with ⟨hApproval, hCreate, hPairSubset, hRejected, hSeen, hWithin⟩
  have hPositive : ∀ candidate, candidate ∈ state.requests →
      0 < candidate.requestedDays := by
    intro candidate hCandidate
    rcases hCreate.1 candidate hCandidate with hCreated | hFixture
    · rcases hCreated with ⟨_, _, _, hDays, _⟩
      rw [hDays]
      exact (checkedScenario_positive_parameters checked).2
    · rcases hFixture with ⟨_, _, _, hDays, _⟩
      rw [hDays]
      exact (checkedScenario_positive_parameters checked).2
  have hNextApproval := applicationApproval_preserves_semanticApprovalStateCorresponds
    checked.value semantic.usedDays semantic.approvedIds actorId requestId state row
    hApproval hActor hWithin hPositive hFound hRowDays
  have hNextCreate := approve_preserves_semanticCreateStateCorresponds checked.value
    semantic.createdPairs state hCreate actorId requestId
  have hNextRejected := approve_preserves_semanticRejectedStateCorresponds checked.value
    semantic.rejectedIds state hRejected actorId requestId
  have hBound := Rails.ApplicationWorld.approve_preserves_balance
    (approvalConfig actorId checked.value.total) requestId state hWithin rfl
  unfold semanticRunStateCorresponds
  constructor
  · simpa using hNextApproval
  constructor
  · exact hNextCreate
  constructor
  · exact hPairSubset
  constructor
  · exact hNextRejected
  constructor
  · simpa [createdRequestIds] using hSeen
  · exact hBound

/-- A checked create preserves the full semantic-run/Rails relation, including
    key/row provenance and the accepted-versus-rejected classification for the
    request ID. -/
theorem create_preserves_semanticRunStateCorresponds
    (checked : CheckedScenario) (processed : List Action)
    (semantic : SemanticSequenceState) (state : Rails.ApplicationWorld.State)
    (hCorresponds : semanticRunStateCorresponds checked processed semantic state)
    (requestId employeeId actorId : Nat) (key : String)
    (hAction : Action.createRequest requestId employeeId actorId key ∈ checked.value.actions) :
    semanticRunStateCorresponds checked
      (processed ++ [.createRequest requestId employeeId actorId key])
      { semantic with
        createdPairs := (semanticCreateStep checked.value.total checked.value.requestDays
          semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds).1
        rejectedIds := (semanticCreateStep checked.value.total checked.value.requestDays
          semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds).2 }
      (Rails.ApplicationWorld.create
        (creationConfig actorId checked.value.total checked.value.requestDays state.usedDays)
        requestId key state).1 := by
  rcases hCorresponds with ⟨hApproval, hCreate, hPairSubset, hRejected, hSeen, hWithin⟩
  have hSupported := checkedScenario_create_action_supported checked
    requestId employeeId actorId key hAction
  rcases hSupported with ⟨_hRequest, _hEmployee, hActor⟩
  subst actorId
  have hPair : (requestId, key) ∈ createKeyPairs checked.value.actions := by
    unfold createKeyPairs
    exact List.mem_filterMap.mpr ⟨
      Action.createRequest requestId employeeId 1 key, hAction, rfl⟩
  obtain ⟨hCreateMap, hFixtureKeys⟩ := checkedScenario_static_consistency checked
  have hUsed : semantic.usedDays = state.usedDays := hApproval.1
  have hWithinRails : state.usedDays ≤ checked.value.total := by
    exact hWithin
  have hFresh := semanticCreateStateCorresponds_fresh_precondition checked.value
    semantic.createdPairs state requestId key hCreate hPairSubset hPair hCreateMap
    hFixtureKeys
  let config := creationConfig 1 checked.value.total checked.value.requestDays state.usedDays
  let result := Rails.ApplicationWorld.create config requestId key state
  have hPositive := (checkedScenario_positive_parameters checked).2
  have hStepEq : semanticCreateStep checked.value.total checked.value.requestDays
      semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds =
      semanticCreateStep checked.value.total checked.value.requestDays
        state.usedDays requestId key semantic.createdPairs semantic.rejectedIds := by
    rw [hUsed]
  have hCreateStepNoRejected :
      (semanticCreateStep checked.value.total checked.value.requestDays state.usedDays
        requestId key semantic.createdPairs semantic.rejectedIds).1 =
      (semanticCreateStep checked.value.total checked.value.requestDays state.usedDays
        requestId key semantic.createdPairs []).1 := by
    by_cases hReplay : (requestId, key) ∈ semantic.createdPairs
    · simp [semanticCreateStep, hReplay]
    · by_cases hOver : state.usedDays + checked.value.requestDays > checked.value.total
      · simp [semanticCreateStep, hReplay, hOver]
      · simp [semanticCreateStep, hReplay, hOver]
  have hNextCreate : semanticCreateStateCorresponds checked.value
      (semanticCreateStep checked.value.total checked.value.requestDays
        semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds).1 result.1 := by
    cases hSemantic : semantic.createdPairs.contains (requestId, key) with
    | false =>
        have hStep := semanticFreshCreate_preserves_correspondence_of_valid_prefix
          checked.value semantic.createdPairs state requestId key hCreate hPairSubset hPair
          hCreateMap hFixtureKeys hWithinRails hPositive hSemantic
        simpa [result, config, hStepEq, hCreateStepNoRejected] using hStep
    | true =>
        have hStep := semanticReplayCreate_preserves_correspondence_of_valid_prefix
          checked.value semantic.createdPairs state requestId key hCreate hPairSubset hPair
          hCreateMap hFixtureKeys hSemantic
        simpa [result, config, hStepEq, hCreateStepNoRejected] using hStep
  have hNextRejected : semanticRejectedStateCorresponds checked.value
      (semanticCreateStep checked.value.total checked.value.requestDays
        semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds).2 result.1 := by
    cases hSemantic : semantic.createdPairs.contains (requestId, key) with
    | false =>
        have hPrecondition := hFresh hSemantic
        cases hFind : Rails.RequestCreation.findByKey key state.requests with
        | none =>
            have hFreshId : requestId ∉ state.requests.map RequestRow.id := by
              simpa [hFind] using hPrecondition
            have hStep := semanticFreshCreate_preserves_semanticRejectedStateCorresponds
              checked.value semantic.createdPairs semantic.rejectedIds state requestId key
              hRejected hWithinRails hPositive hSemantic hFind hFreshId
            simpa [result, config, hStepEq] using hStep
        | some row =>
            simp [hFind] at hPrecondition
    | true =>
        obtain ⟨existing, hExisting, _hId, _hDays, hKey⟩ := hCreate.2
          (requestId, key) (by simpa [List.contains_iff_mem] using hSemantic)
        obtain ⟨row, hFind⟩ := Rails.RequestCreation.findByKey_some_of_mem_key
          hExisting hKey
        have hPrecondition := scenario_create_step_precondition checked.value state
          requestId key (semanticCreateStateCorresponds_row_support checked.value
            semantic.createdPairs state hCreate hPairSubset)
          hPair hCreateMap hFixtureKeys
        have hPayload : row.id = requestId ∧
            row.requestedDays = checked.value.requestDays := by
          simpa [hFind] using hPrecondition
        have hStep := semanticReplayCreate_preserves_semanticRejectedStateCorresponds
          checked.value semantic.createdPairs semantic.rejectedIds state requestId key row
          hRejected hSemantic hFind hPayload.1 hPayload.2
        simpa [result, config, hStepEq] using hStep
  have hNextPairsContained : ∀ pair, pair ∈
      (semanticCreateStep checked.value.total checked.value.requestDays semantic.usedDays
        requestId key semantic.createdPairs semantic.rejectedIds).1 →
      pair ∈ createKeyPairs checked.value.actions := by
    intro pair hMember
    by_cases hReplay : (requestId, key) ∈ semantic.createdPairs
    · have hOld : pair ∈ semantic.createdPairs := by
        simpa [semanticCreateStep, hReplay] using hMember
      exact hPairSubset pair hOld
    · by_cases hOver : semantic.usedDays + checked.value.requestDays > checked.value.total
      · have hOld : pair ∈ semantic.createdPairs := by
          simpa [semanticCreateStep, List.contains_iff_mem, hReplay, hOver] using hMember
        exact hPairSubset pair hOld
      · have hCase : pair = (requestId, key) ∨ pair ∈ semantic.createdPairs := by
          simpa [semanticCreateStep, List.contains_iff_mem, hReplay, hOver] using hMember
        rcases hCase with hEq | hOld
        · rw [hEq]
          exact hPair
        · exact hPairSubset pair hOld
  have hNextSeen : ∀ seenId, seenId ∈
      createdRequestIds (processed ++ [.createRequest requestId employeeId 1 key]) →
      (∃ pair, pair ∈ (semanticCreateStep checked.value.total checked.value.requestDays
        semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds).1 ∧
        pair.1 = seenId) ∨
      seenId ∈ (semanticCreateStep checked.value.total checked.value.requestDays
        semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds).2 := by
    intro seenId hSeenNext
    have hSeenSplit : seenId ∈ createdRequestIds processed ∨ seenId = requestId := by
      simpa [createdRequestIds, List.filterMap_append] using hSeenNext
    rcases hSeenSplit with hOld | hNew
    · rcases hSeen seenId hOld with hAccepted | hWasRejected
      · obtain ⟨pair, hPairMem, hPairId⟩ := hAccepted
        exact Or.inl ⟨pair,
          semanticCreateStep_preserves_pair checked.value.total checked.value.requestDays
            semantic.usedDays requestId key semantic.createdPairs semantic.rejectedIds
            pair hPairMem,
          hPairId⟩
      · exact Or.inr <| semanticCreateStep_preserves_rejected_id checked.value.total
          checked.value.requestDays semantic.usedDays requestId seenId key
          semantic.createdPairs semantic.rejectedIds hWasRejected
    · subst seenId
      exact semanticCreateStep_classifies_request checked.value.total
        checked.value.requestDays semantic.usedDays requestId key
        semantic.createdPairs semantic.rejectedIds
  have hNextApproval : semanticApprovalStateCorresponds semantic.usedDays
      semantic.approvedIds result.1 := by
    rcases hApproval with ⟨hSemanticUsed, hApproved⟩
    constructor
    · calc
        semantic.usedDays = state.usedDays := hSemanticUsed
        _ = result.1.usedDays := by
          symm
          exact Rails.ApplicationWorld.create_preserves_used_days config requestId key state
    · intro candidate
      simpa [result, config, Rails.ApplicationWorld.create] using hApproved candidate
  have hBound := Rails.ApplicationWorld.create_preserves_balance config requestId key state hWithinRails
  unfold semanticRunStateCorresponds
  constructor
  · simpa [result, config] using hNextApproval
  constructor
  · simpa [result, config, hStepEq] using hNextCreate
  constructor
  · exact hNextPairsContained
  constructor
  · simpa [result, config, hStepEq] using hNextRejected
  constructor
  · exact hNextSeen
  · exact hBound

/-- A successful execution of any checked prefix maintains the complete
    semantic-run relation, including usage, approvals, accepted rows, rejected
    IDs, and the checked balance bound. This closes the interleaved
    create/approval case by induction over the remaining actions. -/
theorem checkedScenario_executeActions_semanticRun_correspondence
    (checked : CheckedScenario) :
    ∀ (processed remaining : List Action),
      (∀ action, action ∈ processed → action ∈ checked.value.actions) →
      (∀ action, action ∈ remaining → action ∈ checked.value.actions) →
      checked.value.actions = processed ++ remaining →
      ∀ state observations finalState finalObservations,
        executeActions checked.value processed (initialState checked.value) [] =
          .ok (state, observations) →
        semanticRunStateCorresponds checked processed
          (semanticSequenceRun checked.value.total checked.value.requestDays processed
            { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).2
          state →
        executeActions checked.value remaining state observations =
          .ok (finalState, finalObservations) →
        semanticRunStateCorresponds checked (processed ++ remaining)
          (semanticSequenceRun checked.value.total checked.value.requestDays
            (processed ++ remaining)
            { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).2
          finalState := by
  intro processed remaining
  induction remaining generalizing processed with
  | nil =>
      intro hProcessedContained _hRemainingContained hPosition state observations
        finalState finalObservations hPrefix hCorresponds hExecution
      simp only [List.append_nil] at hPosition ⊢
      simp only [executeActions] at hExecution
      cases hExecution
      exact hCorresponds
  | cons action rest ih =>
      intro hProcessedContained hRemainingContained hPosition state observations
        finalState finalObservations hPrefix hCorresponds hExecution
      have hActionContained : action ∈ checked.value.actions :=
        hRemainingContained action (by simp)
      have hTailContained : ∀ nextAction, nextAction ∈ rest →
          nextAction ∈ checked.value.actions := by
        intro nextAction hNext
        exact hRemainingContained nextAction (List.mem_cons_of_mem _ hNext)
      have hProcessedNextContained : ∀ nextAction,
          nextAction ∈ processed ++ [action] →
          nextAction ∈ checked.value.actions := by
        intro nextAction hNext
        rcases List.mem_append.mp hNext with hOld | hLast
        · exact hProcessedContained nextAction hOld
        · simp only [List.mem_singleton] at hLast
          subst nextAction
          exact hActionContained
      have hPositionNext : checked.value.actions = (processed ++ [action]) ++ rest := by
        simpa [List.append_assoc] using hPosition
      have hSemanticSuffixValid := checkedScenario_semantic_suffix_valid_at_position
        checked processed action rest hPosition
      let initialSemantic : SemanticSequenceState := {
        usedDays := 0
        approvedIds := []
        createdPairs := []
        rejectedIds := []
      }
      let semantic := semanticSequenceRun checked.value.total checked.value.requestDays
        processed initialSemantic |>.2
      have hSemanticProcessed :
          semanticSequenceRun checked.value.total checked.value.requestDays
            processed initialSemantic = (true, semantic) := by
        cases hRun : semanticSequenceRun checked.value.total checked.value.requestDays
            processed initialSemantic with
        | mk valid finalSemantic =>
            have hValid : valid = true := by
              simpa [hRun, initialSemantic] using
                checkedScenario_semantic_prefix_valid_at_position checked processed action rest hPosition
            subst valid
            simp [semantic, initialSemantic, hRun]
      have hOneSemanticValid :
          (semanticSequenceRun checked.value.total checked.value.requestDays [action]
            semantic).1 = true := by
        exact semanticSequenceRun_prefix_valid_of_append checked.value.total
          checked.value.requestDays [action] rest semantic hSemanticSuffixValid
      let nextSemantic := (semanticSequenceRun checked.value.total checked.value.requestDays
        [action] semantic).2
      have hOneSemantic : semanticSequenceRun checked.value.total checked.value.requestDays
          [action] semantic = (true, nextSemantic) := by
        cases hRun : semanticSequenceRun checked.value.total checked.value.requestDays
            [action] semantic with
        | mk valid finalSemantic =>
            have hValid : valid = true := by simpa [hRun] using hOneSemanticValid
            subst valid
            simp [nextSemantic, hRun]
      have hNextSemanticRun : semanticSequenceRun checked.value.total checked.value.requestDays
          (processed ++ [action]) initialSemantic = (true, nextSemantic) := by
        simp [semanticSequenceRun_append, hSemanticProcessed, hOneSemantic,
          initialSemantic]
      have hExecutionSplit : executeActions checked.value (action :: rest) state observations =
          (do
            let (nextState, nextObservations) ←
              executeActions checked.value [action] state observations
            executeActions checked.value rest nextState nextObservations) := by
        simpa using executeActions_append checked.value [action] rest state observations
      cases hOne : executeActions checked.value [action] state observations with
      | error error =>
          rw [hExecutionSplit, hOne] at hExecution
          cases hExecution
      | ok oneStep =>
          have hExecutionTail : executeActions checked.value rest oneStep.1 oneStep.2 =
              .ok (finalState, finalObservations) := by
            rw [hExecutionSplit, hOne] at hExecution
            exact hExecution
          have hPrefixNext : executeActions checked.value (processed ++ [action])
              (initialState checked.value) [] = .ok (oneStep.1, oneStep.2) := by
            rw [executeActions_append]
            simp only [hPrefix]
            exact hOne
          have hNextCorresponds : semanticRunStateCorresponds checked
              (processed ++ [action]) nextSemantic oneStep.1 := by
            cases action with
            | approve actorId requestId =>
                have hSuffixWalk : semanticSequenceWalk checked.value.total
                    checked.value.requestDays semantic.usedDays semantic.approvedIds
                    semantic.createdPairs semantic.rejectedIds
                    (.approve actorId requestId :: rest) = true := by
                  calc
                    _ = (semanticSequenceRun checked.value.total checked.value.requestDays
                        (.approve actorId requestId :: rest) semantic).1 :=
                          (semanticSequenceRun_matches_walk checked.value.total
                            checked.value.requestDays (.approve actorId requestId :: rest)
                            semantic.usedDays semantic.approvedIds semantic.createdPairs
                            semantic.rejectedIds).symm
                    _ = true := by
                      simpa [semantic, initialSemantic] using hSemanticSuffixValid
                have hNotRejectedBool := semanticSequenceWalk_approval_not_rejected
                  checked.value.total checked.value.requestDays semantic.usedDays
                  semantic.approvedIds semantic.createdPairs semantic.rejectedIds
                  actorId requestId rest hSuffixWalk
                have hNotRejected : requestId ∉ semantic.rejectedIds := by
                  simpa [List.contains_iff_mem] using hNotRejectedBool
                have hCurrentCorresponds : semanticRunStateCorresponds checked processed
                    semantic state := by
                  simpa [semantic, initialSemantic] using hCorresponds
                rcases hCorresponds with ⟨hApproval, hCreate, hPairSubset,
                  hRejected, hSeen, hWithin⟩
                obtain ⟨row, hFound, hRowId, hRowDays⟩ :=
                  checkedScenario_approval_row_present_at_position_of_checked_semantics
                    checked processed hProcessedContained state observations hPrefix hCreate
                    (by simpa [semantic, initialSemantic] using hSeen)
                    actorId requestId rest hPosition
                have hActor := checkedScenario_approval_actor_supported checked actorId
                  requestId hActionContained
                have hStep := approve_preserves_semanticRunStateCorresponds checked processed
                  semantic state hCurrentCorresponds actorId requestId row hActor hFound hRowDays
                have hNextSemanticEq : nextSemantic =
                    { semantic with
                      usedDays := (semanticApprovalStateStep checked.value.total
                        checked.value.requestDays semantic.usedDays actorId requestId
                        semantic.approvedIds).1
                      approvedIds := (semanticApprovalStateStep checked.value.total
                        checked.value.requestDays semantic.usedDays actorId requestId
                        semantic.approvedIds).2 } := by
                  by_cases hActor : actorId = 10 <;>
                    by_cases hApproved : requestId ∈ semantic.approvedIds <;>
                    by_cases hFits : semantic.usedDays + checked.value.requestDays ≤
                      checked.value.total <;>
                    simp [nextSemantic, semantic, initialSemantic, semanticSequenceRun,
                      hNotRejected, hActor, hApproved, hFits,
                      semanticApprovalStateStep]
                have hStateEq : oneStep.1 =
                    (Rails.ApplicationWorld.approve
                      (approvalConfig actorId checked.value.total) requestId state).1 := by
                  simp only [executeActions_single_approve] at hOne
                  exact (congrArg Prod.fst (Except.ok.inj hOne)).symm
                simpa [hNextSemanticEq, hStateEq] using hStep
            | createRequest requestId employeeId actorId key =>
                have hCurrentCorresponds : semanticRunStateCorresponds checked processed
                    semantic state := by
                  simpa [semantic, initialSemantic] using hCorresponds
                have hStep := create_preserves_semanticRunStateCorresponds checked processed
                  semantic state hCurrentCorresponds requestId employeeId actorId key hActionContained
                have hStateEq : oneStep.1 =
                    (Rails.ApplicationWorld.create
                      (creationConfig actorId checked.value.total checked.value.requestDays
                        state.usedDays) requestId key state).1 := by
                  simp only [executeActions_single_create] at hOne
                  exact (congrArg Prod.fst (Except.ok.inj hOne)).symm
                have hNextSemanticEq : nextSemantic =
                    { semantic with
                      createdPairs := (semanticCreateStep checked.value.total
                        checked.value.requestDays semantic.usedDays requestId key
                        semantic.createdPairs semantic.rejectedIds).1
                      rejectedIds := (semanticCreateStep checked.value.total
                        checked.value.requestDays semantic.usedDays requestId key
                        semantic.createdPairs semantic.rejectedIds).2 } := by
                  simp [nextSemantic, semantic, initialSemantic, semanticSequenceRun,
                    semanticCreateStep]
                simpa [hNextSemanticEq, hStateEq] using hStep
            | expectStatus expected =>
                have hOneState : oneStep = (state, observations) := by
                  cases hLast : observations.getLast? with
                  | none => simp [executeActions, hLast] at hOne
                  | some last =>
                      by_cases hCheck : (last.status == expected) = true
                      · simp [executeActions, hLast, hCheck] at hOne
                        exact hOne.symm
                      · simp [executeActions, hLast, hCheck] at hOne
                        cases hOne
                have hNextSemanticEq : nextSemantic = semantic := by
                  simp [nextSemantic, semanticSequenceRun]
                subst oneStep
                rw [hNextSemanticEq]
                rcases hCorresponds with ⟨hApproval, hCreate, hPairSubset,
                  hRejected, hSeen, hWithin⟩
                refine ⟨hApproval, hCreate, hPairSubset, hRejected, ?_, hWithin⟩
                intro seenId hSeenNext
                apply hSeen seenId
                simpa [createdRequestIds, List.filterMap_append] using hSeenNext
            | expectUsed expected =>
                have hOneState : oneStep = (state, observations) := by
                  cases hLast : observations.getLast? with
                  | none => simp [executeActions, hLast] at hOne
                  | some last =>
                      by_cases hCheck : (last.used == expected) = true
                      · simp [executeActions, hLast, hCheck] at hOne
                        exact hOne.symm
                      · simp [executeActions, hLast, hCheck] at hOne
                        cases hOne
                have hNextSemanticEq : nextSemantic = semantic := by
                  simp [nextSemantic, semanticSequenceRun]
                subst oneStep
                rw [hNextSemanticEq]
                rcases hCorresponds with ⟨hApproval, hCreate, hPairSubset,
                  hRejected, hSeen, hWithin⟩
                refine ⟨hApproval, hCreate, hPairSubset, hRejected, ?_, hWithin⟩
                intro seenId hSeenNext
                apply hSeen seenId
                simpa [createdRequestIds, List.filterMap_append] using hSeenNext
          have hNextSemanticState := congrArg Prod.snd hNextSemanticRun
          have hNextCorrespondsForIh : semanticRunStateCorresponds checked
              (processed ++ [action])
              (semanticSequenceRun checked.value.total checked.value.requestDays
                (processed ++ [action]) initialSemantic).2 oneStep.1 := by
            rw [hNextSemanticState]
            exact hNextCorresponds
          simpa [List.append_assoc] using
            ih (processed ++ [action]) hProcessedNextContained hTailContained
              hPositionNext oneStep.1 oneStep.2 finalState finalObservations
              hPrefixNext hNextCorrespondsForIh hExecutionTail

/-- Every successful execution of a checked scenario from its canonical
    fixture state agrees with the complete state returned by the semantic
    evaluator, including accepted/rejected request classification. -/
theorem checkedScenario_full_execution_semanticRun_correspondence
    (checked : CheckedScenario) (finalState : Rails.ApplicationWorld.State)
    (finalObservations : List Observation)
    (hExecution : executeActions checked.value checked.value.actions
      (initialState checked.value) [] = .ok (finalState, finalObservations)) :
    semanticRunStateCorresponds checked checked.value.actions
      (semanticSequenceRun checked.value.total checked.value.requestDays
        checked.value.actions
        { usedDays := 0, approvedIds := [], createdPairs := [], rejectedIds := [] }).2
      finalState := by
  have hInitial := checkedScenario_initial_semanticRunStateCorresponds checked
  have hSimulation := checkedScenario_executeActions_semanticRun_correspondence
    checked [] checked.value.actions
    (by intro action hAction; cases hAction)
    (by intro action hAction; exact hAction)
    (by simp)
    (initialState checked.value) [] finalState finalObservations rfl hInitial hExecution
  simpa using hSimulation

/-- Approval/expectation-only runs preserve semantic usage and approval-ID
    correspondence. Create/approval interleavings require the separate
    accepted-row and rejected-ID simulation below; this helper handles the
    fixture-only approval case. -/
def approvalOrExpectation : Action → Bool
  | .approve .. => true
  | .expectStatus .. => true
  | .expectUsed .. => true
  | .createRequest .. => false

theorem createdRequestIds_eq_nil_of_approvalOrExpectation
    (actions : List Action) (hOnly : actions.all approvalOrExpectation = true) :
    createdRequestIds actions = [] := by
  induction actions with
  | nil => rfl
  | cons action rest ih =>
      have hParts : approvalOrExpectation action = true ∧
          rest.all approvalOrExpectation = true := by
        simpa [List.all_cons] using hOnly
      cases action with
      | approve actorId requestId =>
          simpa [createdRequestIds] using ih hParts.2
      | createRequest requestId employeeId actorId key =>
          simp [approvalOrExpectation] at hParts
      | expectStatus status =>
          simpa [createdRequestIds] using ih hParts.2
      | expectUsed used =>
          simpa [createdRequestIds] using ih hParts.2

theorem approvalOnly_action_is_fixture (actions : List Action)
    (hOnly : actions.all approvalOrExpectation = true)
    (actorId requestId : Nat) (hApproval : Action.approve actorId requestId ∈ actions) :
    requestId ∈ fixtureRequestIds actions := by
  apply approval_request_without_create_is_fixture actions requestId
  · unfold approvalRequestIds
    exact List.mem_filterMap.mpr ⟨Action.approve actorId requestId, hApproval, rfl⟩
  · rw [createdRequestIds_eq_nil_of_approvalOrExpectation actions hOnly]
    simp

/-- Approval-only suffixes preserve the semantic validator's usage and
    approved-ID state in the Rails application model. Every approval row must
    already be present; this is the fixture-only base case for the general
    interleaved create/approval prefix simulation. -/
theorem executeActions_approvalOnly_preserves_semanticApprovalStateCorresponds
    (checked : CheckedScenario) :
    ∀ actions, (∀ action, action ∈ actions → action ∈ checked.value.actions) →
      actions.all approvalOrExpectation = true →
      ∀ semanticUsed semanticApproved state observations finalState finalObservations,
        semanticApprovalStateCorresponds semanticUsed semanticApproved state →
        state.usedDays ≤ checked.value.total →
        (∀ row, row ∈ state.requests → 0 < row.requestedDays) →
        (∀ actorId requestId, Action.approve actorId requestId ∈ actions →
          ∃ row, state.requests.find? (fun candidate => candidate.id == requestId) = some row ∧
            row.id = requestId ∧
            row.requestedDays = checked.value.requestDays) →
        semanticSequenceWalk checked.value.total checked.value.requestDays
          semanticUsed semanticApproved [] [] actions = true →
        executeActions checked.value actions state observations =
          .ok (finalState, finalObservations) →
        ∃ finalUsed finalApproved,
          semanticApprovalStateCorresponds finalUsed finalApproved finalState := by
  intro actions
  induction actions with
  | nil =>
      intro _hContained _hOnly semanticUsed semanticApproved state observations
        finalState finalObservations hState _hWithin _hPositive _hRows _hWalk hExec
      simp only [executeActions] at hExec
      cases hExec
      exact ⟨semanticUsed, semanticApproved, hState⟩
  | cons action rest ih =>
      intro hContained hOnly semanticUsed semanticApproved state observations
        finalState finalObservations hState hWithin hPositive hRows hWalk hExec
      have hTailContained : ∀ nextAction, nextAction ∈ rest →
          nextAction ∈ checked.value.actions := by
        intro nextAction hNext
        exact hContained nextAction (List.mem_cons_of_mem _ hNext)
      have hOnlyParts : approvalOrExpectation action = true ∧
          rest.all approvalOrExpectation = true := by
        simpa [List.all_cons] using hOnly
      cases action with
      | approve actorId requestId =>
          have hCurrent : Action.approve actorId requestId ∈ checked.value.actions :=
            hContained _ (by simp)
          have hActor := checkedScenario_approval_actor_supported checked actorId requestId hCurrent
          obtain ⟨row, hFoundRow, hId, hDays⟩ := hRows actorId requestId (by simp)
          let result := Rails.ApplicationWorld.approve
            (approvalConfig actorId checked.value.total) requestId state
          have hExecTail : executeActions checked.value rest result.1
              (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }]) =
                .ok (finalState, finalObservations) := by
            simpa only [executeActions, result] using hExec
          have hNextState : semanticApprovalStateCorresponds
              (semanticApprovalStateStep checked.value.total checked.value.requestDays
                semanticUsed actorId requestId semanticApproved).1
              (semanticApprovalStateStep checked.value.total checked.value.requestDays
                semanticUsed actorId requestId semanticApproved).2 result.1 :=
            applicationApproval_preserves_semanticApprovalStateCorresponds checked.value
              semanticUsed semanticApproved actorId requestId state row hState hActor hWithin
              hPositive hFoundRow hDays
          have hNextWithin : result.1.usedDays ≤ checked.value.total := by
            exact Rails.ApplicationWorld.approve_preserves_balance
              (approvalConfig actorId checked.value.total) requestId state hWithin rfl
          have hRequests : result.1.requests = state.requests := by
            simp [result, Rails.ApplicationWorld.approve, hFoundRow]
          have hNextPositive : ∀ candidate, candidate ∈ result.1.requests →
              0 < candidate.requestedDays := by
            intro candidate hMember
            apply hPositive candidate
            simpa [hRequests] using hMember
          have hNextRows : ∀ nextActor nextId,
              Action.approve nextActor nextId ∈ rest →
              ∃ nextRow,
                result.1.requests.find? (fun candidate => candidate.id == nextId) = some nextRow ∧
                nextRow.id = nextId ∧ nextRow.requestedDays = checked.value.requestDays := by
            intro nextActor nextId hMember
            obtain ⟨nextRow, hNextRow, hNextId, hNextDays⟩ :=
              hRows nextActor nextId (List.mem_cons_of_mem _ hMember)
            exact ⟨nextRow, by simpa [hRequests] using hNextRow, hNextId, hNextDays⟩
          have hNextWalk := semanticSequenceWalk_approval_step
            checked.value.total checked.value.requestDays semanticUsed semanticApproved
            [] [] actorId requestId rest hWalk
          obtain ⟨finalUsed, finalApproved, hFinalState⟩ := ih hTailContained hOnlyParts.2
            (semanticApprovalStateStep checked.value.total checked.value.requestDays
              semanticUsed actorId requestId semanticApproved).1
            (semanticApprovalStateStep checked.value.total checked.value.requestDays
              semanticUsed actorId requestId semanticApproved).2
            result.1
            (observations ++ [{ status := statusNumber result.2, used := result.1.usedDays }])
            finalState finalObservations hNextState hNextWithin hNextPositive hNextRows
            hNextWalk hExecTail
          exact ⟨finalUsed, finalApproved, hFinalState⟩
      | createRequest requestId employeeId actorId key =>
          simp [approvalOrExpectation] at hOnlyParts
      | expectStatus expected =>
          have hWalkTail : semanticSequenceWalk checked.value.total checked.value.requestDays
              semanticUsed semanticApproved [] [] rest = true := by
            simpa [semanticSequenceWalk] using hWalk
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.status = expected
              · have hCheckBool : (last.status == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions checked.value rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                have hTailRows : ∀ nextActor nextId,
                    Action.approve nextActor nextId ∈ rest →
                    ∃ row,
                      state.requests.find? (fun candidate => candidate.id == nextId) = some row ∧
                        row.id = nextId ∧ row.requestedDays = checked.value.requestDays := by
                  intro nextActor nextId hMember
                  exact hRows nextActor nextId (List.mem_cons_of_mem _ hMember)
                exact ih hTailContained hOnlyParts.2 semanticUsed semanticApproved state
                  observations finalState finalObservations hState hWithin hPositive hTailRows
                  hWalkTail hExecTail
              · have hCheckBool : (last.status == expected) = false := by
                  cases hBool : (last.status == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec
      | expectUsed expected =>
          have hWalkTail : semanticSequenceWalk checked.value.total checked.value.requestDays
              semanticUsed semanticApproved [] [] rest = true := by
            simpa [semanticSequenceWalk] using hWalk
          simp only [executeActions] at hExec
          cases hLast : observations.getLast? with
          | none => simp [hLast] at hExec
          | some last =>
              by_cases hCheck : last.used = expected
              · have hCheckBool : (last.used == expected) = true := beq_iff_eq.mpr hCheck
                have hExecTail : executeActions checked.value rest state observations =
                    .ok (finalState, finalObservations) := by
                  simpa [hLast, hCheckBool] using hExec
                have hTailRows : ∀ nextActor nextId,
                    Action.approve nextActor nextId ∈ rest →
                    ∃ row,
                      state.requests.find? (fun candidate => candidate.id == nextId) = some row ∧
                        row.id = nextId ∧ row.requestedDays = checked.value.requestDays := by
                  intro nextActor nextId hMember
                  exact hRows nextActor nextId (List.mem_cons_of_mem _ hMember)
                exact ih hTailContained hOnlyParts.2 semanticUsed semanticApproved state
                  observations finalState finalObservations hState hWithin hPositive hTailRows
                  hWalkTail hExecTail
              · have hCheckBool : (last.used == expected) = false := by
                  cases hBool : (last.used == expected)
                  · rfl
                  · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                simp [hLast, hCheckBool] at hExec
                cases hExec

/-- For a checked scenario containing only approvals and expectations, fixture
    seeding supplies every approval row, so the approval-only simulation starts
    directly from the canonical Rails initial state. -/
theorem checkedScenario_approvalOnly_matches_semanticApprovalState
    (checked : CheckedScenario)
    (hOnly : checked.value.actions.all approvalOrExpectation = true)
    (finalState : Rails.ApplicationWorld.State) (finalObservations : List Observation)
    (hExec : executeActions checked.value checked.value.actions
      (initialState checked.value) [] = .ok (finalState, finalObservations)) :
    ∃ finalUsed finalApproved,
      semanticApprovalStateCorresponds finalUsed finalApproved finalState := by
  have hSemantic : semanticSequenceValid checked.value.total checked.value.requestDays
      checked.value.actions = true := by
    have hParts := checked.valid
    simp only [validScenario, Bool.and_eq_true] at hParts
    exact hParts.2
  have hInitialCorresponds : semanticApprovalStateCorresponds 0 []
      (initialState checked.value) := by
    simp [semanticApprovalStateCorresponds, initialState]
  have hInitialWithin : (initialState checked.value).usedDays ≤ checked.value.total := by
    simp [initialState]
  have hPositiveDays := (checkedScenario_positive_parameters checked).2
  have hInitialPositive : ∀ row, row ∈ (initialState checked.value).requests →
      0 < row.requestedDays := by
    intro row hRow
    change row ∈ (fixtureRequestIds checked.value.actions).map (fun fixtureId =>
      { id := fixtureId, requestedDays := checked.value.requestDays,
        idempotencyKey := s!"fixture-{fixtureId}" }) at hRow
    rcases List.mem_map.mp hRow with ⟨fixtureId, _hFixture, hRowEq⟩
    subst row
    exact hPositiveDays
  have hInitialRows : ∀ actorId requestId,
      Action.approve actorId requestId ∈ checked.value.actions →
      ∃ row, (initialState checked.value).requests.find?
        (fun candidate => candidate.id == requestId) = some row ∧
        row.id = requestId ∧ row.requestedDays = checked.value.requestDays := by
    intro actorId requestId hApproval
    have hFixture := approvalOnly_action_is_fixture checked.value.actions hOnly
      actorId requestId hApproval
    exact initialState_find_fixture_request checked.value requestId hFixture
  exact executeActions_approvalOnly_preserves_semanticApprovalStateCorresponds checked
    checked.value.actions (by intro action hAction; exact hAction) hOnly
    0 [] (initialState checked.value) [] finalState finalObservations
    hInitialCorresponds hInitialWithin hInitialPositive hInitialRows
    (by simpa [semanticSequenceValid] using hSemantic) hExec

def executeScenarioUnchecked (checked : CheckedScenario) : Except String ScenarioResult := do
  let scenario := checked.value
  let (_, observations) ← executeActions scenario scenario.actions (initialState scenario) []
  return { name := scenario.name, observations }

def executeScenario (scenario : Scenario) : Except String ScenarioResult := do
  let checked ← checkScenario scenario
  executeScenarioUnchecked checked

def executeDocument (scenarios : List CheckedScenario) : Except String (List ScenarioResult) :=
  scenarios.mapM executeScenarioUnchecked

structure RunLoweringState where
  run : String := "init"
  actionIndex : Nat := 0
  effects : List Rails.LeaveApproval.Effect := []
  world : Rails.ApplicationWorld.State := ⟨0, [], []⟩
  observations : List Observation := []
  checks : List String := []
  history : Rails.QuintCorrespondence.QuintHistory :=
    Rails.QuintCorrespondence.emptyQuintHistory

def quintRequestName (requestId : Nat) : String :=
  if requestId == 1 then "first" else "second"

def quintActorName (actorId : Nat) : String :=
  if actorId == 10 then "manager" else "peer"

theorem quintRequestName_matches_finite_request
    (request : Rails.QuintCorrespondence.QuintRequest) :
    quintRequestName (Rails.QuintCorrespondence.quintRequestId request) =
      match request with
      | .first => "first"
      | .second => "second" := by
  cases request <;> rfl

theorem quintActorName_matches_finite_actor (actorId : Nat)
    (hActor : actorId = 10 ∨ actorId = 11) :
    quintActorName actorId =
      if Examples.Authorization.authorizeLeave (actorForId actorId) .approve finiteOwner
      then "manager" else "peer" := by
  rcases hActor with h | h <;> subst actorId <;> decide

def quintString (value : String) : String := s!"\"{value}\""

/-- Render one operation in the run expression emitted by the finite scenario
    lowerer. Keeping the operation constructor separate from its rendering lets
    us prove that the textual run contains exactly the source operation order. -/
def renderRunOperation (action : Action) (run : String) : String :=
  match action with
  | .createRequest requestId _ _ key =>
      s!"({run}).then(extractedCreateRequest({quintRequestName requestId}, owner, {quintString key}))"
  | .approve actorId requestId =>
      s!"({run}).then(extractedApprove({quintActorName actorId}, {quintRequestName requestId}))"
  | .expectStatus _ | .expectUsed _ => run

def renderRunOperations : List Action → String → String
  | [], run => run
  | action :: rest, run => renderRunOperations rest (renderRunOperation action run)

def renderRunChecks : List Action → Nat → List String
  | [], _ => []
  | .createRequest .. :: rest, actionIndex => renderRunChecks rest (actionIndex + 1)
  | .approve .. :: rest, actionIndex => renderRunChecks rest (actionIndex + 1)
  | .expectStatus status :: rest, actionIndex =>
      s!"statusHistory.nth({actionIndex - 1}) == {status}" ::
        renderRunChecks rest actionIndex
  | .expectUsed used :: rest, actionIndex =>
      s!"usedHistory.nth({actionIndex - 1}) == {used}" ::
        renderRunChecks rest actionIndex

def lowerCreateObservation (scenario : Scenario) (requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State) : Observation :=
  let result := Rails.QuintCorrespondence.quintCreateTemplateAction
    scenario.total scenario.requestDays requestId key world
  { status := result.2, used := result.1.usedDays }

def lowerApprovalObservation (scenario : Scenario) (actorId requestId : Nat)
    (world : Rails.ApplicationWorld.State) : Observation :=
  let result := Rails.QuintCorrespondence.quintApprovalTemplateAction
    actorId scenario.total requestId world
  { status := result.2, used := result.1.usedDays }

def lowerApprovalTransition (scenario : Scenario) (actorId requestId : Nat)
    (world : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State :=
  (Rails.QuintCorrespondence.quintApprovalTemplateAction
    actorId scenario.total requestId world).1

theorem lowerApprovalTransition_matches_rails
    (scenario : Scenario) (actorId requestId : Nat) (world : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : world.usedDays ≤ scenario.total)
    (hPositive : ∀ row ∈ world.requests, 0 < row.requestedDays) :
    (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
      requestId world).1 = lowerApprovalTransition scenario actorId requestId world := by
  have hStep :=
    Rails.QuintCorrespondence.fixed_policy_application_approval_matches_template_action
      actorId scenario.total requestId world hActor hWithin hPositive
  have hWorldEq := congrArg Prod.fst hStep
  simpa [Rails.QuintCorrespondence.applicationStepProjection, approvalConfig,
    lowerApprovalTransition] using hWorldEq

theorem lowerApprovalObservation_matches_rails
    (scenario : Scenario) (actorId requestId : Nat) (world : Rails.ApplicationWorld.State)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : world.usedDays ≤ scenario.total)
    (hPositive : ∀ row ∈ world.requests, 0 < row.requestedDays) :
    lowerApprovalObservation scenario actorId requestId world =
      { status := statusNumber
          (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
            requestId world).2
        used := (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
          requestId world).1.usedDays } := by
  have hStep :=
    Rails.QuintCorrespondence.fixed_policy_application_approval_matches_template_action
      actorId scenario.total requestId world hActor hWithin hPositive
  have hObserved := congrArg
    (fun result : Rails.ApplicationWorld.State × Nat =>
      (result.1.usedDays, result.2)) hStep
  apply Observation.ext
  · have hStatus := congrArg Prod.snd hStep
    change (Rails.QuintCorrespondence.quintApprovalTemplateAction
        actorId scenario.total requestId world).2 =
      statusNumber
        (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
          requestId world).2
    rw [statusNumber_matches_applicationStatusNumber]
    exact hStatus.symm
  · have hUsed := congrArg Prod.fst hObserved
    change (Rails.QuintCorrespondence.quintApprovalTemplateAction
        actorId scenario.total requestId world).1.usedDays =
      (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
        requestId world).1.usedDays
    exact hUsed.symm

theorem lowerApprovalTransition_matches_application
    (scenario : Scenario) (actorId requestId : Nat)
    (world : Rails.ApplicationWorld.State) (row : Rails.RequestCreation.RequestRow)
    (hActor : actorId = 10 ∨ actorId = 11)
    (hWithin : world.usedDays ≤ scenario.total)
    (hPositive : ∀ candidate, candidate ∈ world.requests → 0 < candidate.requestedDays)
    (_hFind : world.requests.find? (fun candidate => candidate.id == requestId) = some row)
    (_hRequestDays : row.requestedDays = scenario.requestDays) :
    (Rails.ApplicationWorld.approve (approvalConfig actorId scenario.total)
      requestId world).1 = lowerApprovalTransition scenario actorId requestId world := by
  exact lowerApprovalTransition_matches_rails scenario actorId requestId world
    hActor hWithin hPositive

def lowerCreateTransition (scenario : Scenario) (requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State) : Rails.ApplicationWorld.State :=
  (Rails.QuintCorrespondence.quintCreateTemplateAction
    scenario.total scenario.requestDays requestId key world).1

theorem lowerCreateTransition_matches_rails
    (scenario : Scenario) (requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State)
    (hWithin : world.usedDays ≤ scenario.total)
    (hPositive : 0 < scenario.requestDays)
    (hConsistent :
      match Rails.RequestCreation.findByKey key world.requests with
      | some row => row.id = requestId ∧ row.requestedDays = scenario.requestDays
      | none => requestId ∉ world.requests.map Rails.RequestCreation.RequestRow.id) :
    (Rails.ApplicationWorld.create
      (creationConfig 1 scenario.total scenario.requestDays world.usedDays)
      requestId key world).1 = lowerCreateTransition scenario requestId key world := by
  have hStep := Rails.QuintCorrespondence.fixed_policy_application_create_matches_template_action
    scenario.total world.usedDays scenario.requestDays requestId key world hWithin
    hPositive rfl hConsistent
  have hWorldEq := congrArg Prod.fst hStep
  change (Rails.ApplicationWorld.create
      { owner := Rails.QuintCorrespondence.finiteOwner,
        actor := Rails.QuintCorrespondence.finiteOwner,
        totalDays := scenario.total, usedDays := world.usedDays,
        requestDays := scenario.requestDays, tenureMonths := 12,
        policy := ⟨5, 6, false⟩ }
      requestId key world).1 =
    (Rails.QuintCorrespondence.quintCreateTemplateAction
      scenario.total scenario.requestDays requestId key world).1
  exact hWorldEq

theorem lowerCreateObservation_matches_rails
    (scenario : Scenario) (requestId : Nat) (key : String)
    (world : Rails.ApplicationWorld.State)
    (hWithin : world.usedDays ≤ scenario.total)
    (hPositive : 0 < scenario.requestDays)
    (hConsistent :
      match Rails.RequestCreation.findByKey key world.requests with
      | some row => row.id = requestId ∧ row.requestedDays = scenario.requestDays
      | none => requestId ∉ world.requests.map Rails.RequestCreation.RequestRow.id) :
    lowerCreateObservation scenario requestId key world =
      { status := statusNumber
          (Rails.ApplicationWorld.create
            (creationConfig 1 scenario.total scenario.requestDays world.usedDays)
            requestId key world).2
        used := (Rails.ApplicationWorld.create
          (creationConfig 1 scenario.total scenario.requestDays world.usedDays)
          requestId key world).1.usedDays } := by
  have hObserved :=
    Rails.QuintCorrespondence.fixed_policy_application_create_observation_matches_quint
      finiteOwner finiteOwner scenario.total world.usedDays scenario.requestDays requestId key
      world hWithin hPositive rfl (by decide) hConsistent
  have hTemplate :=
    Rails.QuintCorrespondence.quintCreateTemplateAction_matches_quintCreateTransition
      scenario.total scenario.requestDays requestId key world hConsistent
  apply Observation.ext
  · have hStatus := congrArg Prod.snd hObserved
    change (Rails.QuintCorrespondence.quintCreateTemplateAction
        scenario.total scenario.requestDays requestId key world).2 =
      statusNumber
        (Rails.ApplicationWorld.create
          (creationConfig 1 scenario.total scenario.requestDays world.usedDays)
          requestId key world).2
    rw [hTemplate]
    rw [statusNumber_matches_applicationStatusNumber]
    exact hStatus.symm
  · have hUsed := congrArg Prod.fst hObserved
    change (Rails.QuintCorrespondence.quintCreateTemplateAction
        scenario.total scenario.requestDays requestId key world).1.usedDays =
      (Rails.ApplicationWorld.create
        (creationConfig 1 scenario.total scenario.requestDays world.usedDays)
        requestId key world).1.usedDays
    rw [hTemplate]
    exact hUsed.symm


def isRunOperation : Action → Bool
  | .approve .. | .createRequest .. => true
  | .expectStatus .. | .expectUsed .. => false

def appendEffects (state : RunLoweringState) (effects : List Rails.LeaveApproval.Effect) :
    RunLoweringState :=
  { state with effects := state.effects ++ effects }

def lowerCreateHistoryUpdate (scenario : Scenario) (requestId actorId : Nat) (key : String)
    (state : RunLoweringState) : Rails.QuintCorrespondence.QuintHistory :=
  let world := lowerCreateTransition scenario requestId key state.world
  let observation := lowerCreateObservation scenario requestId key state.world
  let effects := Rails.LeaveApproval.creationEffects true true
    (Rails.RequestCreation.findByKey key state.world.requests).isSome
    (state.world.usedDays + scenario.requestDays ≤ scenario.total)
  Rails.QuintCorrespondence.recordQuintCreate state.history actorId requestId
    scenario.requestDays (world, observation.status) (effects.map Rails.LeaveApproval.effectLabel)

def lowerApprovalHistoryUpdate (scenario : Scenario) (actorId requestId : Nat)
    (state : RunLoweringState) : Rails.QuintCorrespondence.QuintHistory :=
  let replay := requestId ∈ state.world.approvedRequestIds
  let config : Rails.LeaveApproval.Config := {
    owner := finiteOwner
    actor := actorForId actorId
    requestDays := scenario.requestDays
    totalDays := scenario.total
    tenureMonths := 12
    policy := ⟨5, 6, false⟩
  }
  let approvalState : Rails.LeaveApproval.State := {
    used := state.world.usedDays
    status := if replay then .approved actorId 0 state.world.usedDays else .pending
    approvedEventCount := if replay then 1 else 0
  }
  let world := lowerApprovalTransition scenario actorId requestId state.world
  let observation := lowerApprovalObservation scenario actorId requestId state.world
  let effects := Rails.LeaveApproval.approvalEffects config approvalState
  Rails.QuintCorrespondence.recordQuintApproval state.history actorId requestId
    scenario.requestDays (world, observation.status) (effects.map Rails.LeaveApproval.effectLabel)

private theorem lowerCreateHistoryUpdate_observation (scenario : Scenario)
    (requestId actorId : Nat) (key : String) (state : RunLoweringState) :
    (lowerCreateHistoryUpdate scenario requestId actorId key state).statusHistory =
        state.history.statusHistory ++ [
          (lowerCreateObservation scenario requestId key state.world).status] ∧
      (lowerCreateHistoryUpdate scenario requestId actorId key state).usedHistory =
        state.history.usedHistory ++ [
          (lowerCreateObservation scenario requestId key state.world).used] := by
  simp [lowerCreateHistoryUpdate, Rails.QuintCorrespondence.recordQuintCreate,
    lowerCreateObservation, lowerCreateTransition]

private theorem lowerApprovalHistoryUpdate_observation (scenario : Scenario)
    (actorId requestId : Nat) (state : RunLoweringState) :
    (lowerApprovalHistoryUpdate scenario actorId requestId state).statusHistory =
        state.history.statusHistory ++ [
          (lowerApprovalObservation scenario actorId requestId state.world).status] ∧
      (lowerApprovalHistoryUpdate scenario actorId requestId state).usedHistory =
        state.history.usedHistory ++ [
          (lowerApprovalObservation scenario actorId requestId state.world).used] := by
  simp [lowerApprovalHistoryUpdate, Rails.QuintCorrespondence.recordQuintApproval,
    lowerApprovalObservation, lowerApprovalTransition]

private def lowerRunActions (scenario : Scenario) : List Action →
    RunLoweringState → Except String RunLoweringState
  | [], state => .ok state
  | .createRequest requestId _ actorId key :: rest, state => do
      let request := quintRequestName requestId
      let run := s!"({state.run}).then(extractedCreateRequest({request}, owner, {quintString key}))"
      let replay := (Rails.RequestCreation.findByKey key state.world.requests).isSome
      let fits := state.world.usedDays + scenario.requestDays ≤ scenario.total
      let effects := Rails.LeaveApproval.creationEffects true true replay fits
      let nextWorld := lowerCreateTransition scenario requestId key state.world
      let observation := lowerCreateObservation scenario requestId key state.world
      let updated : RunLoweringState := { state with
        run := run
        actionIndex := state.actionIndex + 1
        world := nextWorld
        observations := state.observations ++ [observation]
        history := lowerCreateHistoryUpdate scenario requestId actorId key state }
      let next := appendEffects updated effects
      lowerRunActions scenario rest next
  | .approve actorId requestId :: rest, state =>
      if _hRow : state.world.requests.any (fun row => row.id == requestId) = true then do
        let actor := quintActorName actorId
        let request := quintRequestName requestId
        let run := s!"({state.run}).then(extractedApprove({actor}, {request}))"
        let replay := requestId ∈ state.world.approvedRequestIds
        let config : Rails.LeaveApproval.Config := {
          owner := finiteOwner
          actor := actorForId actorId
          requestDays := scenario.requestDays
          totalDays := scenario.total
          tenureMonths := 12
          policy := ⟨5, 6, false⟩
        }
        let approvalState : Rails.LeaveApproval.State := {
          used := state.world.usedDays
          status := if replay then .approved actorId 0 state.world.usedDays else .pending
          approvedEventCount := if replay then 1 else 0
        }
        let effects := Rails.LeaveApproval.approvalEffects config approvalState
        let nextWorld := lowerApprovalTransition scenario actorId requestId state.world
        let observation := lowerApprovalObservation scenario actorId requestId state.world
        let updated : RunLoweringState := { state with
          run := run
          actionIndex := state.actionIndex + 1
          world := nextWorld
          observations := state.observations ++ [observation]
          history := lowerApprovalHistoryUpdate scenario actorId requestId state }
        let next := appendEffects updated effects
        lowerRunActions scenario rest next
      else
        .error s!"approval request {requestId} is missing from the lowered application state"
  | .expectStatus status :: rest, state => do
      let check := s!"statusHistory.nth({state.actionIndex - 1}) == {status}"
      lowerRunActions scenario rest { state with checks := state.checks ++ [check] }
  | .expectUsed used :: rest, state => do
      let check := s!"usedHistory.nth({state.actionIndex - 1}) == {used}"
      lowerRunActions scenario rest { state with checks := state.checks ++ [check] }

/-- A successful lowerer run emits one Quint call for each source operation,
    in source order, and emits no call for observation-only assertions. This
    links the generated textual program to the typed scenario action list. -/
theorem lowerRunActions_run_matches_operations
    (scenario : Scenario) (actions : List Action) (state finalState : RunLoweringState)
    (hLower : lowerRunActions scenario actions state = .ok finalState) :
    finalState.run = renderRunOperations actions state.run := by
  induction actions generalizing state finalState with
  | nil =>
      simp only [lowerRunActions] at hLower
      cases hLower
      rfl
  | cons action rest ih =>
      cases action with
      | createRequest requestId employeeId actorId key =>
          simp only [lowerRunActions] at hLower
          let run := s!"({state.run}).then(extractedCreateRequest({quintRequestName requestId}, owner, {quintString key}))"
          let updated : RunLoweringState := { state with
            run := run
            actionIndex := state.actionIndex + 1
            world := lowerCreateTransition scenario requestId key state.world
            observations := state.observations ++
              [lowerCreateObservation scenario requestId key state.world]
            history := lowerCreateHistoryUpdate scenario requestId actorId key state }
          let next := appendEffects updated
            (Rails.LeaveApproval.creationEffects true true
              (Rails.RequestCreation.findByKey key state.world.requests).isSome
              (state.world.usedDays + scenario.requestDays ≤ scenario.total))
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure,
              quintRequestName, quintString, run, updated, next, appendEffects] using hLower
          have hRun := ih next finalState hTail
          rw [hRun]
          simp [renderRunOperations, renderRunOperation, run, updated, next,
            appendEffects, quintRequestName, quintString]
      | approve actorId requestId =>
          simp only [lowerRunActions] at hLower
          split at hLower
          · let actor := quintActorName actorId
            let request := quintRequestName requestId
            let run := s!"({state.run}).then(extractedApprove({actor}, {request}))"
            let config : Rails.LeaveApproval.Config := {
              owner := finiteOwner
              actor := actorForId actorId
              requestDays := scenario.requestDays
              totalDays := scenario.total
              tenureMonths := 12
              policy := ⟨5, 6, false⟩
            }
            let replay := requestId ∈ state.world.approvedRequestIds
            let approvalState : Rails.LeaveApproval.State := {
              used := state.world.usedDays
              status := if replay then .approved actorId 0 state.world.usedDays else .pending
              approvedEventCount := if replay then 1 else 0
            }
            let updated : RunLoweringState := { state with
              run := run
              actionIndex := state.actionIndex + 1
              world := lowerApprovalTransition scenario actorId requestId state.world
              observations := state.observations ++
                [lowerApprovalObservation scenario actorId requestId state.world]
              history := lowerApprovalHistoryUpdate scenario actorId requestId state }
            let next := appendEffects updated
              (Rails.LeaveApproval.approvalEffects config approvalState)
            have hTail : lowerRunActions scenario rest next = .ok finalState := by
              simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure,
                quintActorName, quintRequestName, actor, request, run, updated, next, appendEffects,
                config, replay, approvalState] using hLower
            have hRun := ih next finalState hTail
            rw [hRun]
            simp [renderRunOperations, renderRunOperation, actor, request, run, updated, next,
              appendEffects, quintActorName, quintRequestName]
          · simp at hLower
      | expectStatus status =>
          simp only [lowerRunActions] at hLower
          let check := s!"statusHistory.nth({state.actionIndex - 1}) == {status}"
          have hTail : lowerRunActions scenario rest
              { state with checks := state.checks ++ [check] } = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, check] using hLower
          have hRun := ih _ finalState hTail
          simpa [renderRunOperations, renderRunOperation] using hRun
      | expectUsed used =>
          simp only [lowerRunActions] at hLower
          let check := s!"usedHistory.nth({state.actionIndex - 1}) == {used}"
          have hTail : lowerRunActions scenario rest
              { state with checks := state.checks ++ [check] } = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, check] using hLower
          have hRun := ih _ finalState hTail
          simpa [renderRunOperations, renderRunOperation] using hRun

/-- The strings accumulated for `.expect(...)` correspond in order to every
    status/usage expectation in the source action list. Their history index is
    the current operation index minus one, matching the generated history. -/
theorem lowerRunActions_checks_match_expectations
    (scenario : Scenario) (actions : List Action) (state finalState : RunLoweringState)
    (hLower : lowerRunActions scenario actions state = .ok finalState) :
    finalState.checks = state.checks ++ renderRunChecks actions state.actionIndex := by
  induction actions generalizing state finalState with
  | nil =>
      simp only [lowerRunActions] at hLower
      cases hLower
      simp [renderRunChecks]
  | cons action rest ih =>
      cases action with
      | createRequest requestId employeeId actorId key =>
          simp only [lowerRunActions] at hLower
          let run := s!"({state.run}).then(extractedCreateRequest({quintRequestName requestId}, owner, {quintString key}))"
          let updated : RunLoweringState := { state with
            run := run
            actionIndex := state.actionIndex + 1
            world := lowerCreateTransition scenario requestId key state.world
            observations := state.observations ++
              [lowerCreateObservation scenario requestId key state.world]
            history := lowerCreateHistoryUpdate scenario requestId actorId key state }
          let next := appendEffects updated
            (Rails.LeaveApproval.creationEffects true true
              (Rails.RequestCreation.findByKey key state.world.requests).isSome
              (state.world.usedDays + scenario.requestDays ≤ scenario.total))
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure,
              quintRequestName, quintString, run, updated, next, appendEffects] using hLower
          have hChecks := ih next finalState hTail
          rw [hChecks]
          simp [renderRunChecks, next, updated, appendEffects]
      | approve actorId requestId =>
          simp only [lowerRunActions] at hLower
          split at hLower
          · let actor := quintActorName actorId
            let request := quintRequestName requestId
            let run := s!"({state.run}).then(extractedApprove({actor}, {request}))"
            let config : Rails.LeaveApproval.Config := {
              owner := finiteOwner
              actor := actorForId actorId
              requestDays := scenario.requestDays
              totalDays := scenario.total
              tenureMonths := 12
              policy := ⟨5, 6, false⟩
            }
            let replay := requestId ∈ state.world.approvedRequestIds
            let approvalState : Rails.LeaveApproval.State := {
              used := state.world.usedDays
              status := if replay then .approved actorId 0 state.world.usedDays else .pending
              approvedEventCount := if replay then 1 else 0
            }
            let updated : RunLoweringState := { state with
              run := run
              actionIndex := state.actionIndex + 1
              world := lowerApprovalTransition scenario actorId requestId state.world
              observations := state.observations ++
                [lowerApprovalObservation scenario actorId requestId state.world]
              history := lowerApprovalHistoryUpdate scenario actorId requestId state }
            let next := appendEffects updated
              (Rails.LeaveApproval.approvalEffects config approvalState)
            have hTail : lowerRunActions scenario rest next = .ok finalState := by
              simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure,
                quintActorName, quintRequestName, actor, request, run, updated, next,
                appendEffects, config, replay, approvalState] using hLower
            have hChecks := ih next finalState hTail
            rw [hChecks]
            simp [renderRunChecks, next, updated, appendEffects]
          · simp at hLower
      | expectStatus status =>
          simp only [lowerRunActions] at hLower
          let check := s!"statusHistory.nth({state.actionIndex - 1}) == {status}"
          have hTail : lowerRunActions scenario rest
              { state with checks := state.checks ++ [check] } = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, check] using hLower
          have hChecks := ih _ finalState hTail
          simpa [renderRunChecks, check, List.append_assoc] using hChecks
      | expectUsed used =>
          simp only [lowerRunActions] at hLower
          let check := s!"usedHistory.nth({state.actionIndex - 1}) == {used}"
          have hTail : lowerRunActions scenario rest
              { state with checks := state.checks ++ [check] } = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, check] using hLower
          have hChecks := ih _ finalState hTail
          simpa [renderRunChecks, check, List.append_assoc] using hChecks
/-- Every successful lowerer call that starts with an approval has that
    request row in its input world. This is the enabling condition required by
    the emitted Quint child actions. -/
theorem lowerRunActions_approval_row_present
    (scenario : Scenario) (actorId requestId : Nat) (rest : List Action)
    (state : RunLoweringState) (finalState : RunLoweringState)
    (hLower : lowerRunActions scenario
      (.approve actorId requestId :: rest) state = .ok finalState) :
    state.world.requests.any (fun row => row.id == requestId) = true := by
  have hStep := hLower
  simp only [lowerRunActions] at hStep
  split at hStep
  · assumption
  · simp at hStep

theorem lowerRunActions_rejects_approval_without_row
    (scenario : Scenario) (actorId requestId : Nat) (rest : List Action)
    (state : RunLoweringState)
    (hMissing : state.world.requests.any (fun row => row.id == requestId) = false) :
    lowerRunActions scenario (.approve actorId requestId :: rest) state =
      .error s!"approval request {requestId} is missing from the lowered application state" := by
  simp [lowerRunActions, hMissing]

theorem lowerRunActions_world_matches_executeActions
    (checked : CheckedScenario) (actions : List Action)
    (hContained : ∀ action, action ∈ actions → action ∈ checked.value.actions)
    (state : RunLoweringState) (rubyState : Rails.ApplicationWorld.State)
    (hWorld : state.world = rubyState)
    (hRows : scenarioRowsSupported checked.value rubyState)
    (hWithin : rubyState.usedDays ≤ checked.value.total)
    (observations : List Observation) (hObservations : state.observations = observations)
    (statusPrefix usedPrefix : List Nat)
    (hHistoryStatus : state.history.statusHistory =
      statusPrefix ++ observations.map Observation.status)
    (hHistoryUsed : state.history.usedHistory =
      usedPrefix ++ observations.map Observation.used)
    (finalState : RunLoweringState)
    (rubyFinal : Rails.ApplicationWorld.State) (rubyObservations : List Observation)
    (hLower : lowerRunActions checked.value actions state = .ok finalState)
    (hRuby : executeActions checked.value actions rubyState observations =
      .ok (rubyFinal, rubyObservations)) :
    finalState.world = rubyFinal ∧ finalState.observations = rubyObservations ∧
      finalState.history.statusHistory = statusPrefix ++ rubyObservations.map Observation.status ∧
      finalState.history.usedHistory = usedPrefix ++ rubyObservations.map Observation.used := by
  induction actions generalizing state rubyState observations statusPrefix usedPrefix
      finalState rubyFinal rubyObservations
      hWorld hRows hWithin hObservations with
  | nil =>
      simp only [lowerRunActions] at hLower
      cases hLower
      simp only [executeActions] at hRuby
      cases hRuby
      exact ⟨hWorld, hObservations, hHistoryStatus, hHistoryUsed⟩
  | cons action rest ih =>
      cases action with
      | createRequest requestId employeeId actorId key =>
          have hCurrent : Action.createRequest requestId employeeId actorId key ∈
              checked.value.actions := hContained _ (by simp)
          have hSupported := checkedScenario_create_action_supported checked
            requestId employeeId actorId key hCurrent
          rcases hSupported with ⟨_hId, _hEmployee, hActor⟩
          have hPair : (requestId, key) ∈ createKeyPairs checked.value.actions := by
            unfold createKeyPairs
            exact List.mem_filterMap.mpr ⟨
              Action.createRequest requestId employeeId actorId key, hCurrent, rfl⟩
          subst actorId
          have hStatic := checkedScenario_static_consistency checked
          have hConsistent := scenario_create_step_precondition checked.value rubyState
            requestId key hRows hPair hStatic.1 hStatic.2
          have hPositive := (checkedScenario_positive_parameters checked).2
          have hStep := lowerCreateTransition_matches_rails checked.value requestId key
            rubyState hWithin hPositive hConsistent
          let replay := (Rails.RequestCreation.findByKey key state.world.requests).isSome
          let fits := state.world.usedDays + checked.value.requestDays ≤ checked.value.total
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedCreateRequest({quintRequestName requestId}, owner, {quintString key}))"
            actionIndex := state.actionIndex + 1
            world := lowerCreateTransition checked.value requestId key state.world
            observations := state.observations ++
              [lowerCreateObservation checked.value requestId key state.world]
            history := lowerCreateHistoryUpdate checked.value requestId 1 key state }
          let next := appendEffects updated
            (Rails.LeaveApproval.creationEffects true true replay fits)
          let rubyResult := Rails.ApplicationWorld.create
            (creationConfig 1 checked.value.total checked.value.requestDays rubyState.usedDays)
            requestId key rubyState
          let rubyNext := rubyResult.1
          let status := rubyResult.2
          have hObservationStep := lowerCreateObservation_matches_rails checked.value
            requestId key rubyState hWithin hPositive hConsistent
          have hObservationEntry : lowerCreateObservation checked.value requestId key rubyState =
              { status := statusNumber status, used := rubyNext.usedDays } := by
            simpa [rubyNext, status, rubyResult] using hObservationStep
          have hObservationStatus := congrArg Observation.status hObservationEntry
          have hObservationUsed := congrArg Observation.used hObservationEntry
          have hCreateStatusValue :
              (lowerCreateObservation checked.value requestId key rubyState).status =
                statusNumber status := by
            simpa using hObservationStatus
          have hCreateUsedValue :
              (lowerCreateObservation checked.value requestId key rubyState).used =
                rubyNext.usedDays := by
            simpa using hObservationUsed
          have hLowerTail : lowerRunActions checked.value rest next = .ok finalState := by
            simpa only [lowerRunActions, replay, fits, updated, next, appendEffects,
              quintRequestName, quintString] using hLower
          have hRubyTail : executeActions checked.value rest rubyNext
              (observations ++ [{ status := statusNumber status, used := rubyNext.usedDays }]) =
              .ok (rubyFinal, rubyObservations) := by
            dsimp [rubyNext, status, rubyResult]
            simpa only [executeActions] using hRuby
          have hNextRows : scenarioRowsSupported checked.value rubyNext := by
            dsimp [rubyNext, rubyResult]
            exact create_preserves_row_support checked.value rubyState requestId 1 key hRows hPair
          have hNextWithin : rubyNext.usedDays ≤ checked.value.total := by
            dsimp [rubyNext, rubyResult]
            exact Rails.ApplicationWorld.create_preserves_balance
              (creationConfig 1 checked.value.total checked.value.requestDays rubyState.usedDays)
              requestId key rubyState hWithin
          have hNextWorld : next.world = rubyNext := by
            dsimp [next, appendEffects, updated, rubyNext, rubyResult]
            rw [hWorld]
            exact hStep.symm
          have hNextObservations : next.observations = observations ++
              [{ status := statusNumber status, used := rubyNext.usedDays }] := by
            dsimp [next, appendEffects, updated]
            rw [hObservations, hWorld]
            exact congrArg (fun observation => observations ++ [observation]) hObservationEntry
          have hCreateHistory := lowerCreateHistoryUpdate_observation
            checked.value requestId 1 key state
          have hNextHistoryStatus : next.history.statusHistory = statusPrefix ++
              (observations ++ [({ status := statusNumber status, used := rubyNext.usedDays } : Observation)]).map
                Observation.status := by
            simp only [next, appendEffects, updated, hCreateHistory.1, List.map_append]
            rw [hHistoryStatus, hWorld]
            simp [hCreateStatusValue, List.append_assoc]
          have hNextHistoryUsed : next.history.usedHistory = usedPrefix ++
              (observations ++ [({ status := statusNumber status, used := rubyNext.usedDays } : Observation)]).map
                Observation.used := by
            simp only [next, appendEffects, updated, hCreateHistory.2, List.map_append]
            rw [hHistoryUsed, hWorld]
            simp [hCreateUsedValue, List.append_assoc]
          have hTailContained : ∀ a, a ∈ rest → a ∈ checked.value.actions := by
            intro a ha
            exact hContained a (List.mem_cons_of_mem _ ha)
          exact ih hTailContained next rubyNext hNextWorld hNextRows hNextWithin
            (observations ++ [{ status := statusNumber status, used := rubyNext.usedDays }])
            hNextObservations statusPrefix usedPrefix hNextHistoryStatus hNextHistoryUsed
            finalState rubyFinal rubyObservations hLowerTail hRubyTail
      | approve actorId requestId =>
          have hCurrent : Action.approve actorId requestId ∈ checked.value.actions :=
            hContained _ (by simp)
          have hActor := checkedScenario_approval_actor_supported checked actorId requestId hCurrent
          have hPositiveRows : ∀ row, row ∈ rubyState.requests → 0 < row.requestedDays := by
            intro row hRow
            rcases hRows row hRow with hCreated | hFixture
            · rcases hCreated with ⟨_, _, _, _, hDays, _⟩
              simpa [hDays] using (checkedScenario_positive_parameters checked).2
            · rcases hFixture with ⟨_, _, _, hDays, _⟩
              simpa [hDays] using (checkedScenario_positive_parameters checked).2
          have hStep := lowerApprovalTransition_matches_rails checked.value actorId requestId
            rubyState hActor hWithin hPositiveRows
          let replay := requestId ∈ state.world.approvedRequestIds
          let config : Rails.LeaveApproval.Config := {
            owner := finiteOwner
            actor := actorForId actorId
            requestDays := checked.value.requestDays
            totalDays := checked.value.total
            tenureMonths := 12
            policy := ⟨5, 6, false⟩
          }
          let approvalState : Rails.LeaveApproval.State := {
            used := state.world.usedDays
            status := if replay then .approved actorId 0 state.world.usedDays else .pending
            approvedEventCount := if replay then 1 else 0
          }
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedApprove({quintActorName actorId}, {quintRequestName requestId}))"
            actionIndex := state.actionIndex + 1
            world := lowerApprovalTransition checked.value actorId requestId state.world
            observations := state.observations ++
              [lowerApprovalObservation checked.value actorId requestId state.world]
            history := lowerApprovalHistoryUpdate checked.value actorId requestId state }
          let next := appendEffects updated (Rails.LeaveApproval.approvalEffects config approvalState)
          let rubyResult := Rails.ApplicationWorld.approve
            (approvalConfig actorId checked.value.total) requestId rubyState
          let rubyNext := rubyResult.1
          let status := rubyResult.2
          have hObservationStep := lowerApprovalObservation_matches_rails checked.value
            actorId requestId rubyState hActor hWithin hPositiveRows
          have hObservationEntry : lowerApprovalObservation checked.value actorId requestId rubyState =
              { status := statusNumber status, used := rubyNext.usedDays } := by
            simpa [rubyNext, status, rubyResult] using hObservationStep
          have hObservationStatus := congrArg Observation.status hObservationEntry
          have hObservationUsed := congrArg Observation.used hObservationEntry
          have hApprovalStatusValue :
              (lowerApprovalObservation checked.value actorId requestId rubyState).status =
                statusNumber status := by
            simpa using hObservationStatus
          have hApprovalUsedValue :
              (lowerApprovalObservation checked.value actorId requestId rubyState).used =
                rubyNext.usedDays := by
            simpa using hObservationUsed
          have hRowPresent := lowerRunActions_approval_row_present checked.value actorId
            requestId rest state finalState hLower
          have hLowerTail : lowerRunActions checked.value rest next = .ok finalState := by
            simpa [lowerRunActions, hRowPresent, replay, config, approvalState, updated, next,
              appendEffects, quintRequestName, quintString, lowerApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalAuthorized] using hLower
          have hRubyTail : executeActions checked.value rest rubyNext
              (observations ++ [{ status := statusNumber status, used := rubyNext.usedDays }]) =
              .ok (rubyFinal, rubyObservations) := by
            dsimp [rubyNext, status, rubyResult]
            simpa only [executeActions] using hRuby
          have hNextRows : scenarioRowsSupported checked.value rubyNext := by
            change scenarioRowsSupported checked.value
              (Rails.ApplicationWorld.approve
                (approvalConfig actorId checked.value.total) requestId rubyState).1
            exact approve_preserves_row_support checked.value rubyState actorId requestId hRows
          have hNextWithin : rubyNext.usedDays ≤ checked.value.total := by
            change (Rails.ApplicationWorld.approve
              (approvalConfig actorId checked.value.total) requestId rubyState).1.usedDays ≤
                checked.value.total
            exact Rails.ApplicationWorld.approve_preserves_balance
              (approvalConfig actorId checked.value.total) requestId rubyState hWithin rfl
          have hNextWorld : next.world = rubyNext := by
            change lowerApprovalTransition checked.value actorId requestId state.world =
              (Rails.ApplicationWorld.approve
                (approvalConfig actorId checked.value.total) requestId rubyState).1
            rw [hWorld]
            simpa [approvalConfig, lowerApprovalTransition,
              Rails.QuintCorrespondence.quintApplicationApprovalStep,
              Rails.QuintCorrespondence.applicationStepProjection,
              Rails.QuintCorrespondence.quintApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalAuthorized] using hStep.symm
          have hNextObservations : next.observations = observations ++
              [{ status := statusNumber status, used := rubyNext.usedDays }] := by
            dsimp [next, appendEffects, updated]
            rw [hObservations, hWorld]
            exact congrArg (fun observation => observations ++ [observation]) hObservationEntry
          have hApprovalHistory := lowerApprovalHistoryUpdate_observation
            checked.value actorId requestId state
          have hNextHistoryStatus : next.history.statusHistory = statusPrefix ++
              (observations ++ [({ status := statusNumber status, used := rubyNext.usedDays } : Observation)]).map
                Observation.status := by
            simp only [next, appendEffects, updated, hApprovalHistory.1, List.map_append]
            rw [hHistoryStatus, hWorld]
            simp [hApprovalStatusValue, List.append_assoc]
          have hNextHistoryUsed : next.history.usedHistory = usedPrefix ++
              (observations ++ [({ status := statusNumber status, used := rubyNext.usedDays } : Observation)]).map
                Observation.used := by
            simp only [next, appendEffects, updated, hApprovalHistory.2, List.map_append]
            rw [hHistoryUsed, hWorld]
            simp [hApprovalUsedValue, List.append_assoc]
          have hTailContained : ∀ a, a ∈ rest → a ∈ checked.value.actions := by
            intro a ha
            exact hContained a (List.mem_cons_of_mem _ ha)
          exact ih hTailContained next rubyNext hNextWorld hNextRows hNextWithin
            (observations ++ [{ status := statusNumber status, used := rubyNext.usedDays }])
            hNextObservations statusPrefix usedPrefix hNextHistoryStatus hNextHistoryUsed
            finalState rubyFinal rubyObservations hLowerTail hRubyTail
      | expectStatus statusExpected =>
          have hLowerTail : lowerRunActions checked.value rest
              { state with checks := state.checks ++
                [s!"statusHistory.nth({state.actionIndex - 1}) == {statusExpected}"] } =
              .ok finalState := by
            simpa only [lowerRunActions] using hLower
          have hRubyTail : executeActions checked.value rest rubyState observations =
              .ok (rubyFinal, rubyObservations) := by
            simp only [executeActions] at hRuby
            cases hLast : observations.getLast? with
            | none => simp [hLast] at hRuby
            | some last =>
                rw [hLast] at hRuby
                by_cases hCheck : last.status = statusExpected
                · have hCheckBool : (last.status == statusExpected) = true :=
                    beq_iff_eq.mpr hCheck
                  simpa [hCheckBool] using hRuby
                · have hCheckBool : (last.status == statusExpected) = false := by
                    cases hBool : (last.status == statusExpected)
                    · rfl
                    · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                  simp_all
                  cases hRuby
          let nextState := { state with checks := state.checks ++
            [s!"statusHistory.nth({state.actionIndex - 1}) == {statusExpected}"] }
          exact ih (by intro a ha; exact hContained a (List.mem_cons_of_mem _ ha))
            nextState rubyState (by simp [nextState, hWorld]) hRows hWithin observations
            (by simp [nextState, hObservations]) statusPrefix usedPrefix
            (by simpa [nextState] using hHistoryStatus)
            (by simpa [nextState] using hHistoryUsed) finalState rubyFinal
            rubyObservations hLowerTail hRubyTail
      | expectUsed usedExpected =>
          have hLowerTail : lowerRunActions checked.value rest
              { state with checks := state.checks ++
                [s!"usedHistory.nth({state.actionIndex - 1}) == {usedExpected}"] } =
              .ok finalState := by
            simpa only [lowerRunActions] using hLower
          have hRubyTail : executeActions checked.value rest rubyState observations =
              .ok (rubyFinal, rubyObservations) := by
            simp only [executeActions] at hRuby
            cases hLast : observations.getLast? with
            | none => simp [hLast] at hRuby
            | some last =>
                rw [hLast] at hRuby
                by_cases hCheck : last.used = usedExpected
                · have hCheckBool : (last.used == usedExpected) = true :=
                    beq_iff_eq.mpr hCheck
                  simpa [hCheckBool] using hRuby
                · have hCheckBool : (last.used == usedExpected) = false := by
                    cases hBool : (last.used == usedExpected)
                    · rfl
                    · exact False.elim (hCheck (beq_iff_eq.mp hBool))
                  simp_all
                  cases hRuby
          let nextState := { state with checks := state.checks ++
            [s!"usedHistory.nth({state.actionIndex - 1}) == {usedExpected}"] }
          exact ih (by intro a ha; exact hContained a (List.mem_cons_of_mem _ ha))
            nextState rubyState (by simp [nextState, hWorld]) hRows hWithin observations
            (by simp [nextState, hObservations]) statusPrefix usedPrefix
            (by simpa [nextState] using hHistoryStatus)
            (by simpa [nextState] using hHistoryUsed) finalState rubyFinal
            rubyObservations hLowerTail hRubyTail

theorem lowerRunActions_actionIndex (scenario : Scenario) :
    ∀ actions state finalState,
      lowerRunActions scenario actions state = .ok finalState →
        finalState.actionIndex = state.actionIndex + runOperationCount actions := by
  intro actions
  induction actions with
  | nil =>
      intro state finalState hRun
      simp only [lowerRunActions] at hRun
      cases hRun
      simp [runOperationCount]
  | cons action rest ih =>
      intro state finalState hRun
      cases action with
      | createRequest requestId employeeId actorId key =>
          let replay := (Rails.RequestCreation.findByKey key state.world.requests).isSome
          let fits := state.world.usedDays + scenario.requestDays ≤ scenario.total
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedCreateRequest({quintRequestName requestId}, owner, {quintString key}))"
            actionIndex := state.actionIndex + 1
            world := lowerCreateTransition scenario requestId key state.world
            observations := state.observations ++
              [lowerCreateObservation scenario requestId key state.world]
            history := lowerCreateHistoryUpdate scenario requestId actorId key state }
          let next := appendEffects updated
            (Rails.LeaveApproval.creationEffects true true replay fits)
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa only [lowerRunActions, replay, fits, updated, next, appendEffects,
              quintRequestName, quintString] using hRun
          have hIndex := ih next finalState hTail
          have hCount : runOperationCount (.createRequest requestId employeeId actorId key :: rest) =
              runOperationCount rest + 1 := rfl
          have hNextIndex : next.actionIndex = state.actionIndex + 1 := by
            simp [next, appendEffects, updated]
          rw [hCount, hIndex, hNextIndex]
          omega
      | approve actorId requestId =>
          let replay := requestId ∈ state.world.approvedRequestIds
          let unauthorized := actorId != 10
          let fits := state.world.usedDays + scenario.requestDays ≤ scenario.total
          let config : Rails.LeaveApproval.Config := {
            owner := finiteOwner
            actor := actorForId actorId
            requestDays := scenario.requestDays
            totalDays := scenario.total
            tenureMonths := 12
            policy := ⟨5, 6, false⟩
          }
          let approvalState : Rails.LeaveApproval.State := {
            used := state.world.usedDays
            status := if replay then .approved actorId 0 state.world.usedDays else .pending
            approvedEventCount := if replay then 1 else 0
          }
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedApprove({quintActorName actorId}, {quintRequestName requestId}))"
            actionIndex := state.actionIndex + 1
            world := lowerApprovalTransition scenario actorId requestId state.world
            observations := state.observations ++
              [lowerApprovalObservation scenario actorId requestId state.world]
            history := lowerApprovalHistoryUpdate scenario actorId requestId state }
          let next := appendEffects updated (Rails.LeaveApproval.approvalEffects config approvalState)
          have hRowPresent := lowerRunActions_approval_row_present scenario actorId
            requestId rest state finalState hRun
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa [lowerRunActions, hRowPresent, replay, config, approvalState, updated, next,
              appendEffects, quintActorName, quintRequestName, lowerApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalAuthorized] using hRun
          have hIndex := ih next finalState hTail
          have hCount : runOperationCount (.approve actorId requestId :: rest) =
              runOperationCount rest + 1 := rfl
          have hNextIndex : next.actionIndex = state.actionIndex + 1 := by
            simp [next, appendEffects, updated]
          rw [hCount, hIndex, hNextIndex]
          omega
      | expectStatus status =>
          have hTail : lowerRunActions scenario rest
              { state with checks := state.checks ++
                [s!"statusHistory.nth({state.actionIndex - 1}) == {status}"] } =
                .ok finalState := by
            simpa only [lowerRunActions] using hRun
          have hIndex := ih _ finalState hTail
          simpa [runOperationCount] using hIndex
      | expectUsed used =>
          have hTail : lowerRunActions scenario rest
              { state with checks := state.checks ++
                [s!"usedHistory.nth({state.actionIndex - 1}) == {used}"] } =
                .ok finalState := by
            simpa only [lowerRunActions] using hRun
          have hIndex := ih _ finalState hTail
          simpa [runOperationCount] using hIndex

private theorem lowerRunActions_effects_safe (scenario : Scenario) :
    ∀ actions state, Rails.LeaveApproval.effectTraceSafe false state.effects = true →
      ∀ finalState, lowerRunActions scenario actions state = .ok finalState →
        Rails.LeaveApproval.effectTraceSafe false finalState.effects = true := by
  intro actions
  induction actions with
  | nil =>
      intro state hSafe finalState hRun
      simp only [lowerRunActions] at hRun
      cases hRun
      exact hSafe
  | cons action rest ih =>
      intro state hSafe finalState hRun
      cases action with
      | createRequest requestId employeeId actorId key =>
          let replay := (Rails.RequestCreation.findByKey key state.world.requests).isSome
          let fits := state.world.usedDays + scenario.requestDays ≤ scenario.total
          let effects := Rails.LeaveApproval.creationEffects true true replay fits
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedCreateRequest({quintRequestName requestId}, owner, {quintString key}))"
            actionIndex := state.actionIndex + 1
            world := lowerCreateTransition scenario requestId key state.world
            observations := state.observations ++
              [lowerCreateObservation scenario requestId key state.world]
            history := lowerCreateHistoryUpdate scenario requestId actorId key state }
          let next := appendEffects updated effects
          have hSegment : Rails.LeaveApproval.effectTraceSafe false effects = true := by
            exact Rails.LeaveApproval.creation_effect_trace_is_transaction_safe
              true true replay fits
          have hNextSafe : Rails.LeaveApproval.effectTraceSafe false next.effects = true := by
            dsimp [next, appendEffects, updated, effects]
            exact Rails.LeaveApproval.effectTraceSafe_append_of_safe
              state.effects (Rails.LeaveApproval.creationEffects true true replay fits)
              false hSafe hSegment
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa only [lowerRunActions, replay, fits, effects, updated, next,
              appendEffects, quintRequestName, quintString] using hRun
          exact ih next hNextSafe finalState hTail
      | approve actorId requestId =>
          let replay := requestId ∈ state.world.approvedRequestIds
          let unauthorized := actorId != 10
          let fits := state.world.usedDays + scenario.requestDays ≤ scenario.total
          let config : Rails.LeaveApproval.Config := {
            owner := finiteOwner
            actor := actorForId actorId
            requestDays := scenario.requestDays
            totalDays := scenario.total
            tenureMonths := 12
            policy := ⟨5, 6, false⟩
          }
          let approvalState : Rails.LeaveApproval.State := {
            used := state.world.usedDays
            status := if replay then .approved actorId 0 state.world.usedDays else .pending
            approvedEventCount := if replay then 1 else 0
          }
          let effects := Rails.LeaveApproval.approvalEffects config approvalState
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedApprove({quintActorName actorId}, {quintRequestName requestId}))"
            actionIndex := state.actionIndex + 1
            world := lowerApprovalTransition scenario actorId requestId state.world
            observations := state.observations ++
              [lowerApprovalObservation scenario actorId requestId state.world]
            history := lowerApprovalHistoryUpdate scenario actorId requestId state }
          let next := appendEffects updated effects
          have hSegment : Rails.LeaveApproval.effectTraceSafe false effects = true := by
            exact Rails.LeaveApproval.approval_effect_trace_is_transaction_safe config approvalState
          have hNextSafe : Rails.LeaveApproval.effectTraceSafe false next.effects = true := by
            dsimp [next, appendEffects, updated, effects]
            exact Rails.LeaveApproval.effectTraceSafe_append_of_safe
              state.effects (Rails.LeaveApproval.approvalEffects config approvalState)
              false hSafe hSegment
          have hRowPresent := lowerRunActions_approval_row_present scenario actorId
            requestId rest state finalState hRun
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa [lowerRunActions, hRowPresent, replay, config, approvalState, effects, updated,
              next, appendEffects, quintRequestName, quintString, lowerApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalAuthorized] using hRun
          exact ih next hNextSafe finalState hTail
      | expectStatus status =>
          simp only [lowerRunActions] at hRun
          exact ih { state with
            checks := state.checks ++ [s!"statusHistory.nth({state.actionIndex - 1}) == {status}"] }
            (by simpa using hSafe) finalState hRun
      | expectUsed used =>
          simp only [lowerRunActions] at hRun
          exact ih { state with
            checks := state.checks ++ [s!"usedHistory.nth({state.actionIndex - 1}) == {used}"] }
            (by simpa using hSafe) finalState hRun

private theorem lowerRunActions_history_effects_match (scenario : Scenario) :
    ∀ actions state,
      state.history.effectTrace = state.effects.map Rails.LeaveApproval.effectLabel →
      ∀ finalState, lowerRunActions scenario actions state = .ok finalState →
        finalState.history.effectTrace =
          finalState.effects.map Rails.LeaveApproval.effectLabel := by
  intro actions
  induction actions with
  | nil =>
      intro state hAligned finalState hRun
      simp only [lowerRunActions] at hRun
      cases hRun
      exact hAligned
  | cons action rest ih =>
      intro state hAligned finalState hRun
      cases action with
      | createRequest requestId employeeId actorId key =>
          let replay := (Rails.RequestCreation.findByKey key state.world.requests).isSome
          let fits := state.world.usedDays + scenario.requestDays ≤ scenario.total
          let effects := Rails.LeaveApproval.creationEffects true true replay fits
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedCreateRequest({quintRequestName requestId}, owner, {quintString key}))"
            actionIndex := state.actionIndex + 1
            world := lowerCreateTransition scenario requestId key state.world
            observations := state.observations ++
              [lowerCreateObservation scenario requestId key state.world]
            history := lowerCreateHistoryUpdate scenario requestId actorId key state }
          let next := appendEffects updated effects
          have hNextAligned : next.history.effectTrace =
              next.effects.map Rails.LeaveApproval.effectLabel := by
            simp only [next, appendEffects, updated, lowerCreateHistoryUpdate,
              Rails.QuintCorrespondence.recordQuintCreate, List.map_append]
            rw [hAligned]
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa only [lowerRunActions, replay, fits, effects, updated, next,
              appendEffects, quintRequestName, quintString] using hRun
          exact ih next hNextAligned finalState hTail
      | approve actorId requestId =>
          let replay := requestId ∈ state.world.approvedRequestIds
          let config : Rails.LeaveApproval.Config := {
            owner := finiteOwner
            actor := actorForId actorId
            requestDays := scenario.requestDays
            totalDays := scenario.total
            tenureMonths := 12
            policy := ⟨5, 6, false⟩
          }
          let approvalState : Rails.LeaveApproval.State := {
            used := state.world.usedDays
            status := if replay then .approved actorId 0 state.world.usedDays else .pending
            approvedEventCount := if replay then 1 else 0
          }
          let effects := Rails.LeaveApproval.approvalEffects config approvalState
          let updated : RunLoweringState := { state with
            run := s!"({state.run}).then(extractedApprove({quintActorName actorId}, {quintRequestName requestId}))"
            actionIndex := state.actionIndex + 1
            world := lowerApprovalTransition scenario actorId requestId state.world
            observations := state.observations ++
              [lowerApprovalObservation scenario actorId requestId state.world]
            history := lowerApprovalHistoryUpdate scenario actorId requestId state }
          let next := appendEffects updated effects
          have hNextAligned : next.history.effectTrace =
              next.effects.map Rails.LeaveApproval.effectLabel := by
            simp only [next, appendEffects, updated, lowerApprovalHistoryUpdate,
              Rails.QuintCorrespondence.recordQuintApproval, List.map_append]
            rw [hAligned]
          have hRowPresent := lowerRunActions_approval_row_present scenario
            actorId requestId rest state finalState hRun
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa [lowerRunActions, hRowPresent, replay, config, approvalState, effects,
              updated, next, appendEffects, quintActorName, quintRequestName,
              lowerApprovalTransition, Rails.QuintCorrespondence.quintApprovalTransition,
              Rails.QuintCorrespondence.quintApprovalAuthorized] using hRun
          exact ih next hNextAligned finalState hTail
      | expectStatus status =>
          simp only [lowerRunActions] at hRun
          let next : RunLoweringState := { state with
            checks := state.checks ++
              [s!"statusHistory.nth({state.actionIndex - 1}) == {status}"] }
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, next] using hRun
          exact ih next (by simpa [next] using hAligned) finalState hTail
      | expectUsed used =>
          simp only [lowerRunActions] at hRun
          let next : RunLoweringState := { state with
            checks := state.checks ++
              [s!"usedHistory.nth({state.actionIndex - 1}) == {used}"] }
          have hTail : lowerRunActions scenario rest next = .ok finalState := by
            simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, next] using hRun
          exact ih next (by simpa [next] using hAligned) finalState hTail

private def seedFixtureNext (requestDays requestId : Nat) (state : RunLoweringState) :
    RunLoweringState :=
  let request := quintRequestName requestId
  let fixtureKey := s!"fixture-{requestId}"
  let effects := Rails.LeaveApproval.creationEffects true true false true
  let seededWorld := (Rails.QuintCorrespondence.quintSeedRequestTransition
    requestDays requestId fixtureKey state.world).1
  { state with
        run := s!"({state.run}).then(seedRequest({request}, owner, {quintString fixtureKey}))"
        actionIndex := state.actionIndex + 1
        effects := state.effects ++ effects
        world := seededWorld
        history := Rails.QuintCorrespondence.recordQuintCreate state.history 1 requestId
          requestDays (seededWorld, 201) (effects.map Rails.LeaveApproval.effectLabel) }

private theorem seedFixtureNext_usedDays (requestDays requestId : Nat)
    (state : RunLoweringState) :
    (seedFixtureNext requestDays requestId state).world.usedDays = state.world.usedDays := by
  simp [seedFixtureNext, Rails.QuintCorrespondence.quintSeedRequestTransition]

private def seedFixtureRuns (requestDays : Nat) : List Nat → RunLoweringState → RunLoweringState
  | [], state => state
  | requestId :: rest, state =>
      seedFixtureRuns requestDays rest (seedFixtureNext requestDays requestId state)

def renderSeedFixtureRuns : List Nat → String → String
  | [], run => run
  | requestId :: rest, run =>
      renderSeedFixtureRuns rest
        (s!"({run}).then(seedRequest({quintRequestName requestId}, owner, {quintString s!"fixture-{requestId}"}))")

theorem seedFixtureRuns_run (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState) :
    (seedFixtureRuns requestDays requestIds state).run =
      renderSeedFixtureRuns requestIds state.run := by
  induction requestIds generalizing state with
  | nil => rfl
  | cons requestId rest ih =>
      simp only [seedFixtureRuns, renderSeedFixtureRuns]
      exact ih _

theorem seedFixtureRuns_checks (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState) :
    (seedFixtureRuns requestDays requestIds state).checks = state.checks := by
  induction requestIds generalizing state with
  | nil => rfl
  | cons requestId rest ih =>
      simp only [seedFixtureRuns]
      exact ih _

theorem seedFixtureRuns_observations (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState) :
    (seedFixtureRuns requestDays requestIds state).observations = state.observations := by
  induction requestIds generalizing state with
  | nil => rfl
  | cons requestId rest ih =>
      simp only [seedFixtureRuns]
      exact ih _

theorem seedFixtureRuns_history_status (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState) :
    (seedFixtureRuns requestDays requestIds state).history.statusHistory =
      state.history.statusHistory ++ requestIds.map fun _ => 201 := by
  induction requestIds generalizing state with
  | nil => simp [seedFixtureRuns]
  | cons requestId rest ih =>
      let next := seedFixtureNext requestDays requestId state
      have hUsed : next.world.usedDays = state.world.usedDays := by
        simp [next, seedFixtureNext, Rails.QuintCorrespondence.quintSeedRequestTransition]
      have hIH := ih next
      simpa [seedFixtureRuns, next, seedFixtureNext,
        Rails.QuintCorrespondence.recordQuintCreate, hUsed, List.map_cons,
        List.append_assoc] using hIH

theorem seedFixtureRuns_history_used (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState) :
    (seedFixtureRuns requestDays requestIds state).history.usedHistory =
      state.history.usedHistory ++ requestIds.map fun _ => state.world.usedDays := by
  induction requestIds generalizing state with
  | nil => simp [seedFixtureRuns]
  | cons requestId rest ih =>
      let next := seedFixtureNext requestDays requestId state
      have hIH := ih next
      have hReq := seedFixtureNext_usedDays requestDays requestId state
      have hReq' : next.world.usedDays = state.world.usedDays := by simpa [next] using hReq
      change (seedFixtureRuns requestDays rest next).history.usedHistory =
        state.history.usedHistory ++ List.map (fun _ => state.world.usedDays)
          (requestId :: rest)
      rw [hIH]
      simp only [next, seedFixtureNext, Rails.QuintCorrespondence.recordQuintCreate,
        List.map_cons]
      have hTransitionUsed :
          (Rails.QuintCorrespondence.quintSeedRequestTransition requestDays requestId
            s!"fixture-{requestId}" state.world).1.usedDays = state.world.usedDays := by
        exact seedFixtureNext_usedDays requestDays requestId state
      simp only [hTransitionUsed, List.append_assoc]
      rfl

theorem seedFixtureRuns_history_effects (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState)
    (hTrace : state.history.effectTrace = state.effects.map Rails.LeaveApproval.effectLabel) :
    (seedFixtureRuns requestDays requestIds state).history.effectTrace =
      (seedFixtureRuns requestDays requestIds state).effects.map
        Rails.LeaveApproval.effectLabel := by
  induction requestIds generalizing state with
  | nil => exact hTrace
  | cons requestId rest ih =>
      let next := seedFixtureNext requestDays requestId state
      have hNext : next.history.effectTrace =
          next.effects.map Rails.LeaveApproval.effectLabel := by
        simp only [next, seedFixtureNext, Rails.QuintCorrespondence.recordQuintCreate]
        rw [hTrace]
        simp [List.map_append]
      simpa [seedFixtureRuns, next] using ih next hNext

theorem seedFixtureRuns_world (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState) :
    (seedFixtureRuns requestDays requestIds state).world =
      { state.world with requests := state.world.requests ++ requestIds.map fun requestId => {
        id := requestId
        requestedDays := requestDays
        idempotencyKey := s!"fixture-{requestId}"
      } } := by
  induction requestIds generalizing state with
  | nil => simp [seedFixtureRuns]
  | cons requestId rest ih =>
      let next := seedFixtureNext requestDays requestId state
      have hIH := ih next
      simp only [seedFixtureRuns] at hIH ⊢
      have hWorld : next.world = { state.world with requests := state.world.requests ++ [{
          id := requestId
          requestedDays := requestDays
          idempotencyKey := s!"fixture-{requestId}"
        }] } := by
        simp [next, seedFixtureNext, Rails.QuintCorrespondence.quintSeedRequestTransition]
      calc
        (seedFixtureRuns requestDays (requestId :: rest) state).world =
            (seedFixtureRuns requestDays rest next).world := by rfl
        _ = { next.world with requests := next.world.requests ++ rest.map fun requestId => {
            id := requestId
            requestedDays := requestDays
            idempotencyKey := s!"fixture-{requestId}"
          } } := hIH
        _ = { state.world with requests := state.world.requests ++
            (requestId :: rest).map fun requestId => {
              id := requestId
              requestedDays := requestDays
              idempotencyKey := s!"fixture-{requestId}"
            } } := by
          rw [hWorld]
          simp [List.map_cons, List.append_assoc]

theorem seedFixtureRuns_matches_initialState (scenario : Scenario) :
    (seedFixtureRuns scenario.requestDays (fixtureRequestIds scenario.actions) {}).world =
      initialState scenario := by
  rw [seedFixtureRuns_world]
  simp [initialState]

theorem seedFixtureRuns_actionIndex (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState) :
    (seedFixtureRuns requestDays requestIds state).actionIndex =
      state.actionIndex + requestIds.length := by
  induction requestIds generalizing state with
  | nil => simp [seedFixtureRuns]
  | cons requestId rest ih =>
      have hIH := ih (seedFixtureNext requestDays requestId state)
      simp only [seedFixtureRuns, seedFixtureNext, List.length_cons] at hIH ⊢
      omega

private theorem seedFixtureRuns_effects_safe (requestDays : Nat) (requestIds : List Nat)
    (state : RunLoweringState)
    (hSafe : Rails.LeaveApproval.effectTraceSafe false state.effects = true) :
    Rails.LeaveApproval.effectTraceSafe false
      (seedFixtureRuns requestDays requestIds state).effects = true := by
  induction requestIds generalizing state with
  | nil => exact hSafe
  | cons requestId rest ih =>
      let next := seedFixtureNext requestDays requestId state
      let effects := Rails.LeaveApproval.creationEffects true true false true
      have hSegment : Rails.LeaveApproval.effectTraceSafe false
          (Rails.LeaveApproval.creationEffects true true false true) = true := by
        exact Rails.LeaveApproval.creation_effect_trace_is_transaction_safe true true false true
      have hNext : Rails.LeaveApproval.effectTraceSafe false next.effects = true := by
        dsimp [next, seedFixtureNext]
        exact Rails.LeaveApproval.effectTraceSafe_append_of_safe state.effects
          effects false hSafe hSegment
      exact ih next hNext

def lowerScenarioState (checked : CheckedScenario) :
    Except String RunLoweringState :=
  match executeScenarioUnchecked checked with
  | .error error => .error error
  | .ok _ =>
      let scenario := checked.value
      let initial := seedFixtureRuns scenario.requestDays (fixtureRequestIds scenario.actions) {}
      lowerRunActions scenario scenario.actions initial

theorem lowerScenarioState_run_matches_typed_operations
    (checked : CheckedScenario) (lowered : RunLoweringState)
    (hLowered : lowerScenarioState checked = .ok lowered) :
    lowered.run = renderRunOperations checked.value.actions
      (renderSeedFixtureRuns (fixtureRequestIds checked.value.actions) "init") := by
  unfold lowerScenarioState at hLowered
  cases hExecution : executeScenarioUnchecked checked with
  | error error => simp [hExecution] at hLowered
  | ok result =>
      simp only [hExecution] at hLowered
      let initial := seedFixtureRuns checked.value.requestDays
        (fixtureRequestIds checked.value.actions) {}
      have hActions : lowerRunActions checked.value checked.value.actions initial =
          .ok lowered := by
        simpa only [initial] using hLowered
      have hRun := lowerRunActions_run_matches_operations
        checked.value checked.value.actions initial lowered hActions
      rw [hRun]
      have hInitialRun : initial.run =
          renderSeedFixtureRuns (fixtureRequestIds checked.value.actions) "init" := by
        simpa [initial] using seedFixtureRuns_run checked.value.requestDays
          (fixtureRequestIds checked.value.actions) ({} : RunLoweringState)
      rw [hInitialRun]

theorem lowerScenarioState_checks_match_expectations
    (checked : CheckedScenario) (lowered : RunLoweringState)
    (hLowered : lowerScenarioState checked = .ok lowered) :
    lowered.checks = renderRunChecks checked.value.actions
      (fixtureRequestIds checked.value.actions).length := by
  unfold lowerScenarioState at hLowered
  cases hExecution : executeScenarioUnchecked checked with
  | error error => simp [hExecution] at hLowered
  | ok result =>
      simp only [hExecution] at hLowered
      let initial := seedFixtureRuns checked.value.requestDays
        (fixtureRequestIds checked.value.actions) {}
      have hActions : lowerRunActions checked.value checked.value.actions initial =
          .ok lowered := by
        simpa only [initial] using hLowered
      have hChecks := lowerRunActions_checks_match_expectations
        checked.value checked.value.actions initial lowered hActions
      have hInitialChecks : initial.checks = [] := by
        simp [initial, seedFixtureRuns_checks]
      have hInitialIndex : initial.actionIndex =
          (fixtureRequestIds checked.value.actions).length := by
        simpa [initial] using seedFixtureRuns_actionIndex checked.value.requestDays
          (fixtureRequestIds checked.value.actions) ({} : RunLoweringState)
      rw [hInitialChecks, hInitialIndex] at hChecks
      simpa using hChecks

theorem lowerScenarioState_world_matches_executeActions
    (checked : CheckedScenario) (world : Rails.ApplicationWorld.State)
    (observations : List Observation) (lowered : RunLoweringState)
    (hExecuted : executeActions checked.value checked.value.actions
      (initialState checked.value) [] = .ok (world, observations))
    (hLowered : lowerScenarioState checked = .ok lowered) :
    lowered.world = world ∧ lowered.observations = observations ∧
      lowered.history.statusHistory =
        ((fixtureRequestIds checked.value.actions).map fun _ => 201) ++
          observations.map Observation.status ∧
      lowered.history.usedHistory =
        ((fixtureRequestIds checked.value.actions).map fun _ => 0) ++
          observations.map Observation.used := by
  unfold lowerScenarioState at hLowered
  cases hScenario : executeScenarioUnchecked checked with
  | error error => simp [hScenario] at hLowered
  | ok result =>
      simp only [hScenario] at hLowered
      let initial := seedFixtureRuns checked.value.requestDays
        (fixtureRequestIds checked.value.actions) {}
      have hActions : lowerRunActions checked.value checked.value.actions initial =
          .ok lowered := by
        simpa only [initial] using hLowered
      have hInitialWorld : initial.world = initialState checked.value := by
        simpa [initial] using seedFixtureRuns_matches_initialState checked.value
      have hContained : ∀ action, action ∈ checked.value.actions →
          action ∈ checked.value.actions := fun _ h => h
      have hInitialRows := initialState_rows_supported checked.value
      have hInitialWithin : (initialState checked.value).usedDays ≤ checked.value.total := by
        simp [initialState]
      have hInitialObservations : initial.observations = [] := by
        simpa [initial] using seedFixtureRuns_observations checked.value.requestDays
          (fixtureRequestIds checked.value.actions) ({} : RunLoweringState)
      have hHistory := lowerRunActions_world_matches_executeActions checked checked.value.actions
        hContained initial (initialState checked.value) hInitialWorld hInitialRows
        hInitialWithin [] hInitialObservations initial.history.statusHistory
        initial.history.usedHistory (by simp) (by simp)
        lowered world observations hActions hExecuted
      have hFixtureStatus : initial.history.statusHistory =
          (fixtureRequestIds checked.value.actions).map fun _ => 201 := by
        simpa [initial, RunLoweringState, Rails.QuintCorrespondence.emptyQuintHistory] using seedFixtureRuns_history_status checked.value.requestDays
          (fixtureRequestIds checked.value.actions) ({} : RunLoweringState)
      have hFixtureUsed : initial.history.usedHistory =
          (fixtureRequestIds checked.value.actions).map fun _ => 0 := by
        simpa [initial, RunLoweringState, Rails.QuintCorrespondence.emptyQuintHistory] using seedFixtureRuns_history_used checked.value.requestDays
          (fixtureRequestIds checked.value.actions) ({} : RunLoweringState)
      refine ⟨hHistory.1, hHistory.2.1, ?_, ?_⟩
      · rw [hHistory.2.2.1, hFixtureStatus]
      · rw [hHistory.2.2.2, hFixtureUsed]

theorem lowerScenarioState_actionIndex (checked : CheckedScenario)
    (lowered : RunLoweringState)
    (hLowered : lowerScenarioState checked = .ok lowered) :
    lowered.actionIndex = (fixtureRequestIds checked.value.actions).length +
      runOperationCount checked.value.actions := by
  unfold lowerScenarioState at hLowered
  cases hExecution : executeScenarioUnchecked checked with
  | error error => simp [hExecution] at hLowered
  | ok result =>
      simp only [hExecution] at hLowered
      let initial := seedFixtureRuns checked.value.requestDays (fixtureRequestIds checked.value.actions) {}
      have hActions : lowerRunActions checked.value checked.value.actions initial =
          .ok lowered := by
        simpa only [initial] using hLowered
      have hActionIndex := lowerRunActions_actionIndex checked.value checked.value.actions
        initial lowered hActions
      have hFixtureIndex := seedFixtureRuns_actionIndex
        checked.value.requestDays (fixtureRequestIds checked.value.actions) ({} : RunLoweringState)
      have hInitialIndex : initial.actionIndex = (fixtureRequestIds checked.value.actions).length := by
        simpa [initial] using hFixtureIndex
      rw [hInitialIndex] at hActionIndex
      exact hActionIndex

theorem checkedScenario_lowered_actionIndex_matches_observations
    (checked : CheckedScenario) (world : Rails.ApplicationWorld.State)
    (observations : List Observation) (lowered : RunLoweringState)
    (hExecuted : executeActions checked.value checked.value.actions
      (initialState checked.value) [] = .ok (world, observations))
    (hLowered : lowerScenarioState checked = .ok lowered) :
    lowered.actionIndex = (fixtureRequestIds checked.value.actions).length +
      observations.length := by
  have hIndex := lowerScenarioState_actionIndex checked lowered hLowered
  have hObservationCount := executeActions_observationCount checked.value
    checked.value.actions (initialState checked.value) [] world observations hExecuted
  simp only [List.length_nil, Nat.zero_add] at hObservationCount
  rw [← hObservationCount] at hIndex
  omega

theorem lowerScenarioState_effects_safe (checked : CheckedScenario)
    (lowered : RunLoweringState)
    (hLowered : lowerScenarioState checked = .ok lowered) :
    Rails.LeaveApproval.effectTraceSafe false lowered.effects = true := by
  unfold lowerScenarioState at hLowered
  cases hExecution : executeScenarioUnchecked checked with
  | error error =>
      simp [hExecution] at hLowered
  | ok result =>
      simp only [hExecution] at hLowered
      have hInitial := seedFixtureRuns_effects_safe
        checked.value.requestDays (fixtureRequestIds checked.value.actions) {}
        (by simp [Rails.LeaveApproval.effectTraceSafe])
      exact lowerRunActions_effects_safe checked.value checked.value.actions
        (seedFixtureRuns checked.value.requestDays (fixtureRequestIds checked.value.actions) {}) hInitial lowered
        hLowered

/-- For every checked extracted scenario, the ordered labels stored by the
    generated Quint history are exactly the effect trace accumulated by the
    Rails application model, including fixture creation and every operation. -/
theorem lowerScenarioState_history_matches_effects (checked : CheckedScenario)
    (lowered : RunLoweringState)
    (hLowered : lowerScenarioState checked = .ok lowered) :
    lowered.history.effectTrace = lowered.effects.map Rails.LeaveApproval.effectLabel := by
  unfold lowerScenarioState at hLowered
  cases hExecution : executeScenarioUnchecked checked with
  | error error => simp [hExecution] at hLowered
  | ok result =>
      simp only [hExecution] at hLowered
      let initial := seedFixtureRuns checked.value.requestDays
        (fixtureRequestIds checked.value.actions) {}
      have hActions : lowerRunActions checked.value checked.value.actions initial =
          .ok lowered := by
        simpa only [initial] using hLowered
      have hInitial : initial.history.effectTrace =
          initial.effects.map Rails.LeaveApproval.effectLabel := by
        simpa [initial] using seedFixtureRuns_history_effects
          checked.value.requestDays (fixtureRequestIds checked.value.actions)
          ({} : RunLoweringState) (by rfl)
      exact lowerRunActions_history_effects_match checked.value
        checked.value.actions initial hInitial lowered hActions

/-- Concrete trace-refinement theorem for every checked scenario in the
    admitted Rails subset. A successful Quint lowering and the checked Rails
    application-model execution have the same final world and ordered
    observations; the emitted status/usage histories are those observations
    (preceded by fixture-seed entries), and the Quint effect history is exactly
    the label projection of the modeled Rails effect trace. This theorem
    packages the action-list correspondence proofs for the admitted scenario
    subset; it does not instantiate the generic LTS theorem or model the Ruby
    VM, Rails framework, or database implementation. -/
theorem lowerScenarioState_refines_checkedScenarioTrace (checked : CheckedScenario)
    (lowered : RunLoweringState)
    (hLowered : lowerScenarioState checked = .ok lowered) :
    ∃ result world,
      executeScenarioUnchecked checked = .ok result ∧
      executeActions checked.value checked.value.actions
        (initialState checked.value) [] = .ok (world, result.observations) ∧
      lowered.world = world ∧
      lowered.observations = result.observations ∧
      lowered.history.statusHistory =
        ((fixtureRequestIds checked.value.actions).map fun _ => 201) ++
          result.observations.map Observation.status ∧
      lowered.history.usedHistory =
        ((fixtureRequestIds checked.value.actions).map fun _ => 0) ++
          result.observations.map Observation.used ∧
      lowered.history.effectTrace = lowered.effects.map Rails.LeaveApproval.effectLabel := by
  cases hScenario : executeScenarioUnchecked checked with
  | error error =>
      simp [lowerScenarioState, hScenario] at hLowered
  | ok result =>
      have hScenarioEquation := hScenario
      unfold executeScenarioUnchecked at hScenarioEquation
      cases hExecution : executeActions checked.value checked.value.actions
          (initialState checked.value) [] with
      | error error =>
          simp [hExecution, Functor.map, Except.map] at hScenarioEquation
      | ok pair =>
          cases pair with
          | mk world observations =>
              have hResult :
                  ({ name := checked.value.name, observations := observations } : ScenarioResult) = result := by
                simp [hExecution, Functor.map, Except.map] at hScenarioEquation
                exact hScenarioEquation
              have hObservationResult : result.observations = observations := by
                have hFields := congrArg ScenarioResult.observations hResult
                simpa using hFields.symm
              have hCorrespondence := lowerScenarioState_world_matches_executeActions
                checked world observations lowered hExecution hLowered
              have hEffects := lowerScenarioState_history_matches_effects
                checked lowered hLowered
              refine ⟨result, world, rfl, ?_, hCorrespondence.1, ?_, ?_, ?_, hEffects⟩
              · rw [hObservationResult]
              · rw [hObservationResult]
                exact hCorrespondence.2.1
              · rw [hObservationResult]
                exact hCorrespondence.2.2.1
              · rw [hObservationResult]
                exact hCorrespondence.2.2.2

/-- Specialize the existential trace theorem to the deterministic scenario
    result. This projection keeps the useful equalities inside `Prop`, so
    external runtime checkers can consume the expected trace without using
    classical choice to extract a result from an existential witness. -/
theorem lowerScenarioState_refinement_observation_effects
    (checked : CheckedScenario) (lowered : RunLoweringState) (result : ScenarioResult)
    (hLowered : lowerScenarioState checked = .ok lowered)
    (hScenario : executeScenarioUnchecked checked = .ok result) :
    lowered.observations = result.observations ∧
      lowered.history.effectTrace = lowered.effects.map Rails.LeaveApproval.effectLabel := by
  have hRefinement := lowerScenarioState_refines_checkedScenarioTrace checked lowered hLowered
  cases hRefinement with
  | intro refinedResult hRest =>
      cases hRest with
      | intro world hRest =>
          cases hRest with
          | intro hScenarioRun hRest =>
              have hResult : refinedResult = result := by
                have hEqualRuns : Except.ok refinedResult = Except.ok result :=
                  hScenarioRun.symm.trans hScenario
                injection hEqualRuns
              subst result
              cases hRest with
              | intro _hActionRun hRest =>
                  cases hRest with
                  | intro _hWorldMatch hRest =>
                      exact ⟨hRest.1, hRest.2.2.2⟩

def lowerScenarioRun (checked : CheckedScenario) : Except String String := do
  let lowered ← lowerScenarioState checked
  let historyCheck := s!"statusHistory.length() == {lowered.actionIndex}"
  let effectLabels := lowered.effects.map Rails.LeaveApproval.effectLabel
  let effectCheck := s!"effectTrace == List({String.intercalate ", " (effectLabels.map quintString)})"
  let checks := lowered.checks ++ [historyCheck, effectCheck]
  return s!"({lowered.run}).expect({String.intercalate " and " checks})"

end Rails.ScenarioIR
