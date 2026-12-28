import Std

/-!
W206: Formal model of Cloudflare Durable Objects SQLite actor and Queues semantics.

The module models:
* single-actor Durable Object SQLite linearizable execution without lost updates,
* idempotent event-key deduplication enforcing at-most-once state transitions,
* a concrete counterexample where memory-only DO state is lost upon eviction while
  SQLite-persisted state survives,
* Cloudflare Queues retry and dead-letter queue (DLQ) message conservation,
* at-least-once duplicate queue delivery causing double-charge without DO
  idempotency versus exact single application with DO idempotent keys,
* fail-closed unknown verdicts for cross-DO distributed transactions without
  2PC/Saga, global edge network partitions, and queue exactly-once assumptions
  without an idempotent consumer.

All syntax in this file is pure ASCII.
-/

namespace CloudflareDoQueues

structure DoActorState where
  sqlBalance : Int
  memCache : Int
  appliedKeys : List Nat
  history : List Int
  deriving Repr, BEq, DecidableEq

def DoActorState.empty : DoActorState :=
  { sqlBalance := 0, memCache := 0, appliedKeys := [], history := [] }

def sumDeltas : List Int -> Int
  | [] => 0
  | d :: rest => d + sumDeltas rest

/-- Single-actor serialized SQLite write on a Durable Object instance. -/
def applySqlDelta (st : DoActorState) (delta : Int) : DoActorState :=
  { st with
    sqlBalance := st.sqlBalance + delta
    memCache := st.memCache + delta
    history := st.history ++ [delta] }

/-- Serialized execution of a sequence of requests routed to one DO via getByName. -/
def runSerialized (st : DoActorState) : List Int -> DoActorState
  | [] => st
  | d :: rest => runSerialized (applySqlDelta st d) rest

/-- Theorem 1: single-actor serialized SQLite execution preserves exact balance
with zero lost updates. -/
theorem do_single_actor_linearizable_no_lost_update
    (st : DoActorState) (deltas : List Int) :
    (runSerialized st deltas).sqlBalance = st.sqlBalance + sumDeltas deltas /\
    (runSerialized st deltas).history.length = st.history.length + deltas.length := by
  induction deltas generalizing st with
  | nil =>
    simp [runSerialized, sumDeltas]
  | cons d rest ih =>
    have h := ih (applySqlDelta st d)
    simp only [runSerialized, sumDeltas, List.length_cons]
    constructor
    case left =>
      rw [h.1]
      simp only [applySqlDelta]
      omega
    case right =>
      rw [h.2]
      simp only [applySqlDelta, List.length_append, List.length_singleton]
      omega

/-- Check whether an event key has already been recorded in the DO SQLite UNIQUE table. -/
def keyApplied (key : Nat) (st : DoActorState) : Bool :=
  st.appliedKeys.any (fun k => k == key)

def keyCount (key : Nat) (st : DoActorState) : Nat :=
  (st.appliedKeys.filter (fun k => k == key)).length

/-- Idempotent DO SQLite transition guarded by a UNIQUE event key. -/
def applyIdempotent (key : Nat) (delta : Int) (st : DoActorState) : DoActorState :=
  if keyApplied key st then
    st
  else
    { st with
      sqlBalance := st.sqlBalance + delta
      memCache := st.memCache + delta
      appliedKeys := st.appliedKeys ++ [key]
      history := st.history ++ [delta] }

def applyIdempotentN (key : Nat) (delta : Int) : Nat -> DoActorState -> DoActorState
  | 0, st => st
  | n + 1, st => applyIdempotentN key delta n (applyIdempotent key delta st)

theorem applyIdempotent_twice
    (key : Nat) (delta : Int) (st : DoActorState) :
    applyIdempotent key delta (applyIdempotent key delta st) =
      applyIdempotent key delta st := by
  unfold applyIdempotent
  by_cases hpresent : keyApplied key st = true
  case pos =>
    simp [hpresent]
  case neg =>
    have hfalse : keyApplied key st = false := by
      cases hb : keyApplied key st <;> simp_all
    have hafter :
        keyApplied key
          { st with
            sqlBalance := st.sqlBalance + delta
            memCache := st.memCache + delta
            appliedKeys := st.appliedKeys ++ [key]
            history := st.history ++ [delta] } = true := by
      simp [keyApplied, List.any_append]
    simp [hfalse, hafter]

theorem applyIdempotentN_succ
    (key : Nat) (delta : Int) (repeats : Nat) (st : DoActorState) :
    applyIdempotentN key delta (repeats + 1) st =
      applyIdempotent key delta st := by
  induction repeats generalizing st with
  | zero =>
    simp [applyIdempotentN]
  | succ k ih =>
    change applyIdempotentN key delta (k + 1) (applyIdempotent key delta st) =
      applyIdempotent key delta st
    rw [ih (applyIdempotent key delta st)]
    exact applyIdempotent_twice key delta st

/-- Theorem 2: idempotent event-key deduplication applies an event at most once
under arbitrary positive duplicate deliveries. -/
theorem do_idempotent_key_dedup_at_most_once
    (key : Nat) (delta : Int) (st : DoActorState) (repeats : Nat) :
    applyIdempotent key delta (applyIdempotent key delta st) =
      applyIdempotent key delta st /\
    applyIdempotentN key delta (repeats + 1) st =
      applyIdempotent key delta st /\
    keyCount key (applyIdempotentN key delta (repeats + 1) DoActorState.empty) = 1 /\
    (applyIdempotentN key delta (repeats + 1) DoActorState.empty).sqlBalance = delta := by
  constructor
  case left =>
    exact applyIdempotent_twice key delta st
  case right =>
    constructor
    case left =>
      exact applyIdempotentN_succ key delta repeats st
    case right =>
      have hrun := applyIdempotentN_succ key delta repeats DoActorState.empty
      rw [hrun]
      constructor
      case left =>
        simp [keyCount, applyIdempotent, keyApplied, DoActorState.empty]
      case right =>
        simp [applyIdempotent, keyApplied, DoActorState.empty]

/-- Memory-only update that fails to persist to DO SQLite storage. -/
def applyMemoryOnly (st : DoActorState) (delta : Int) : DoActorState :=
  { st with memCache := st.memCache + delta }

/-- Simulated DO isolate eviction/hibernation: in-memory fields reset, SQLite persists. -/
def evictActor (st : DoActorState) : DoActorState :=
  { st with memCache := 0 }

def memOnlyBeforeEviction : DoActorState :=
  applyMemoryOnly DoActorState.empty 100

def sqlPersistedBeforeEviction : DoActorState :=
  applySqlDelta DoActorState.empty 100

/-- Theorem 3: concrete counterexample showing memory-only DO state is lost upon
actor eviction whereas SQLite-persisted state survives. -/
theorem do_memory_only_state_eviction_loss_counterexample :
    (evictActor memOnlyBeforeEviction).memCache = 0 /\
    (evictActor memOnlyBeforeEviction).sqlBalance = 0 /\
    (evictActor memOnlyBeforeEviction).memCache != memOnlyBeforeEviction.memCache /\
    (evictActor sqlPersistedBeforeEviction).sqlBalance = 100 /\
    (evictActor sqlPersistedBeforeEviction).sqlBalance !=
      (evictActor memOnlyBeforeEviction).sqlBalance := by
  decide

/-- Cloudflare Queues message model with retry counter and failure budget. -/
structure QueueMessage where
  msgId : Nat
  eventKey : Nat
  delta : Int
  attempts : Nat
  failuresBeforeSuccess : Nat
  deriving Repr, BEq, DecidableEq

structure QueueBroker where
  pending : List QueueMessage
  acked : List QueueMessage
  dlq : List QueueMessage
  maxRetries : Nat
  deriving Repr, BEq, DecidableEq

def QueueBroker.totalMessages (b : QueueBroker) : Nat :=
  b.pending.length + b.acked.length + b.dlq.length

/-- Execute one delivery attempt from the queue broker.
With `maxRetries`, a message gets up to `maxRetries + 1` attempts on the main
queue before routing to the dead-letter queue (DLQ). -/
def stepBroker (b : QueueBroker) : QueueBroker :=
  match b.pending with
  | [] => b
  | m :: rest =>
      let nextAttempt := m.attempts + 1
      let updated := { m with attempts := nextAttempt }
      if nextAttempt > m.failuresBeforeSuccess then
        { b with pending := rest, acked := b.acked ++ [updated] }
      else if nextAttempt <= b.maxRetries then
        { b with pending := rest ++ [updated] }
      else
        { b with pending := rest, dlq := b.dlq ++ [updated] }

def runBroker : Nat -> QueueBroker -> QueueBroker
  | 0, b => b
  | fuel + 1, b => runBroker fuel (stepBroker b)

theorem stepBroker_conserves (b : QueueBroker) :
    (stepBroker b).totalMessages = b.totalMessages := by
  cases hp : b.pending with
  | nil =>
    simp [stepBroker, hp, QueueBroker.totalMessages]
  | cons m rest =>
    simp only [stepBroker, hp, QueueBroker.totalMessages]
    by_cases hsuc : m.attempts + 1 > m.failuresBeforeSuccess
    case pos =>
      simp only [hsuc, reduceIte, List.length_append, List.length_cons, List.length_nil]
      omega
    case neg =>
      simp only [hsuc, reduceIte]
      by_cases hret : m.attempts + 1 <= b.maxRetries
      case pos =>
        simp only [hret, reduceIte, List.length_append, List.length_cons, List.length_nil]
      case neg =>
        simp only [hret, reduceIte, List.length_append, List.length_cons, List.length_nil]
        omega

theorem runBroker_conserves (b : QueueBroker) (fuel : Nat) :
    (runBroker fuel b).totalMessages = b.totalMessages := by
  induction fuel generalizing b with
  | zero =>
    rfl
  | succ k ih =>
    simp only [runBroker]
    rw [ih (stepBroker b)]
    exact stepBroker_conserves b

/-- Theorem 4: Cloudflare Queues retry and DLQ routing strictly conserve the
total number of messages; once pending is drained, every message is either
acked or in the DLQ. -/
theorem queue_retry_and_dlq_message_conservation
    (b : QueueBroker) (fuel : Nat) :
    (runBroker fuel b).totalMessages = b.totalMessages /\
    ((runBroker fuel b).pending = [] ->
      (runBroker fuel b).acked.length + (runBroker fuel b).dlq.length =
        b.totalMessages) := by
  have hcons := runBroker_conserves b fuel
  constructor
  case left =>
    exact hcons
  case right =>
    intro hempty
    have htot :
        (runBroker fuel b).pending.length +
          (runBroker fuel b).acked.length +
          (runBroker fuel b).dlq.length = b.totalMessages := hcons
    rw [hempty] at htot
    simp only [List.length_nil] at htot
    omega

/-- At-least-once duplicate queue delivery without vs. with DO idempotency key. -/
def deliverDuplicateUnprotected (delta : Int) (st : DoActorState) : DoActorState :=
  applySqlDelta (applySqlDelta st delta) delta

def deliverDuplicateProtected (key : Nat) (delta : Int) (st : DoActorState) : DoActorState :=
  applyIdempotent key delta (applyIdempotent key delta st)

/-- Theorem 5: under at-least-once duplicate queue delivery of a non-zero delta,
an unprotected consumer double-charges while a DO idempotency key guarantees
single application. -/
theorem queue_duplicate_delivery_requires_do_idempotency
    (key : Nat) (delta : Int) (hnonzero : delta != 0) :
    (deliverDuplicateUnprotected delta DoActorState.empty).sqlBalance = delta + delta /\
    (deliverDuplicateUnprotected delta DoActorState.empty).sqlBalance != delta /\
    (deliverDuplicateProtected key delta DoActorState.empty).sqlBalance = delta /\
    keyCount key (deliverDuplicateProtected key delta DoActorState.empty) = 1 := by
  have hne0 : Not (delta = 0) := by
    intro h0
    rw [h0] at hnonzero
    simp at hnonzero
  constructor
  case left =>
    simp [deliverDuplicateUnprotected, applySqlDelta, DoActorState.empty]
  case right =>
    constructor
    case left =>
      have hbal :
          (deliverDuplicateUnprotected delta DoActorState.empty).sqlBalance =
            delta + delta := by
        simp [deliverDuplicateUnprotected, applySqlDelta, DoActorState.empty]
      rw [hbal]
      have hne : Not (delta + delta = delta) := by omega
      simp [bne_iff_ne, hne]
    case right =>
      constructor
      case left =>
        have h2 := do_idempotent_key_dedup_at_most_once key delta DoActorState.empty 1
        simpa [deliverDuplicateProtected, applyIdempotentN] using h2.2.2.2
      case right =>
        have h2 := do_idempotent_key_dedup_at_most_once key delta DoActorState.empty 1
        simpa [deliverDuplicateProtected, applyIdempotentN] using h2.2.2.1

/-- Fail-closed verdict classification for unsupported distributed scopes. -/
inductive DoQueueVerdict where
  | proved
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

structure DoScopeQuery where
  spansMultipleDurableObjectsWithout2pc : Bool
  assumesGlobalEdgePartitionTolerance : Bool
  assumesQueueExactlyOnceWithoutIdempotency : Bool
  deriving Repr, BEq, DecidableEq

def classifyDoQueueScope (q : DoScopeQuery) : DoQueueVerdict :=
  if q.spansMultipleDurableObjectsWithout2pc ||
     q.assumesGlobalEdgePartitionTolerance ||
     q.assumesQueueExactlyOnceWithoutIdempotency then
    DoQueueVerdict.unknown
  else
    DoQueueVerdict.proved

/-- Theorem 6: cross-DO distributed transactions without 2PC/Saga, global edge
network partitions, and queue exactly-once assumptions without idempotent
consumers fail closed as unknown. -/
theorem do_cross_object_distributed_tx_or_global_partition_unknown
    (q : DoScopeQuery)
    (hboundary :
      q.spansMultipleDurableObjectsWithout2pc = true \/
      q.assumesGlobalEdgePartitionTolerance = true \/
      q.assumesQueueExactlyOnceWithoutIdempotency = true) :
    classifyDoQueueScope q = DoQueueVerdict.unknown /\
    classifyDoQueueScope q != DoQueueVerdict.proved := by
  have hcond :
      (q.spansMultipleDurableObjectsWithout2pc ||
       q.assumesGlobalEdgePartitionTolerance ||
       q.assumesQueueExactlyOnceWithoutIdempotency) = true := by
    cases hboundary with
    | inl h1 => simp [h1]
    | inr hrest =>
        cases hrest with
        | inl h2 => simp [h2]
        | inr h3 => simp [h3]
  have hval : classifyDoQueueScope q = DoQueueVerdict.unknown := by
    simp [classifyDoQueueScope, hcond]
  constructor
  case left => exact hval
  case right =>
    rw [hval]
    decide

end CloudflareDoQueues
