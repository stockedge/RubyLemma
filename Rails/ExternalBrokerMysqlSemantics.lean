import Std

/-!
W212: Executable formal semantics and proofs for external database and broker
consistency boundaries:
1. MySQL READ COMMITTED non-repeatable read counterexample
2. MySQL InnoDB gap lock preventing phantom inserts
3. Redis atomic INCRBY conservation vs non-atomic GET+SET lost update
4. Redis SET NX EX mutual exclusion until TTL vs stale-owner unfenced write
5. Kafka single-partition offset monotonicity and rebalance idempotent sink
6. Honest blockedNotInstalled boundary for uninstalled MySQL/Redis/Kafka servers
-/

namespace ExternalBrokerMysqlSemantics

/-! ## 1. MySQL READ COMMITTED non-repeatable read counterexample -/

inductive MysqlIsolation where
  | readCommitted
  | repeatableRead
  deriving DecidableEq, Repr

def readAtIsolation (iso : MysqlIsolation) (snapshotVal latestCommittedVal : Int) : Int :=
  match iso with
  | MysqlIsolation.readCommitted => latestCommittedVal
  | MysqlIsolation.repeatableRead => snapshotVal

structure MysqlTwoReadTrace where
  isolation : MysqlIsolation
  initialVal : Int
  concurrentCommitVal : Int
  deriving DecidableEq, Repr

def firstReadVal (tr : MysqlTwoReadTrace) : Int :=
  readAtIsolation tr.isolation tr.initialVal tr.initialVal

def secondReadVal (tr : MysqlTwoReadTrace) : Int :=
  readAtIsolation tr.isolation tr.initialVal tr.concurrentCommitVal

def mysqlReadCommittedWitness : MysqlTwoReadTrace :=
  { isolation := MysqlIsolation.readCommitted
    initialVal := 100
    concurrentCommitVal := 250 }

theorem mysql_repeatable_read_snapshot_stable (initVal commitVal : Int) :
    let tr : MysqlTwoReadTrace :=
      { isolation := MysqlIsolation.repeatableRead
        initialVal := initVal
        concurrentCommitVal := commitVal }
    firstReadVal tr = secondReadVal tr := by
  rfl

theorem mysql_read_committed_nonrepeatable_read_counterexample :
    mysqlReadCommittedWitness.isolation = MysqlIsolation.readCommitted /\
    firstReadVal mysqlReadCommittedWitness = 100 /\
    secondReadVal mysqlReadCommittedWitness = 250 /\
    Not (firstReadVal mysqlReadCommittedWitness = secondReadVal mysqlReadCommittedWitness) := by
  unfold mysqlReadCommittedWitness firstReadVal secondReadVal readAtIsolation
  decide

/-! ## 2. MySQL InnoDB gap lock prevents phantom inserts -/

def inKeyRange (lo hi k : Nat) : Bool :=
  decide (lo <= k /\ k <= hi)

def rangeCount (lo hi : Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => (if inKeyRange lo hi x then 1 else 0) + rangeCount lo hi xs

inductive GapInsertOutcome where
  | inserted (keys : List Nat)
  | blockedByGapLock (keys : List Nat)
  deriving DecidableEq, Repr

def gapInsertKeys : GapInsertOutcome -> List Nat
  | GapInsertOutcome.inserted ks => ks
  | GapInsertOutcome.blockedByGapLock ks => ks

def innodbInsertWithGapLock (keys : List Nat) (lo hi k : Nat) : GapInsertOutcome :=
  if inKeyRange lo hi k then
    GapInsertOutcome.blockedByGapLock keys
  else
    GapInsertOutcome.inserted (k :: keys)

def unprotectedInsert (keys : List Nat) (k : Nat) : List Nat :=
  k :: keys

theorem mysql_innodb_gap_lock_prevents_phantom
    (keys : List Nat) (lo hi k : Nat) (hin : lo <= k /\ k <= hi) :
    innodbInsertWithGapLock keys lo hi k = GapInsertOutcome.blockedByGapLock keys /\
    rangeCount lo hi (gapInsertKeys (innodbInsertWithGapLock keys lo hi k)) =
      rangeCount lo hi keys /\
    rangeCount lo hi (unprotectedInsert keys k) = rangeCount lo hi keys + 1 := by
  have hIn : inKeyRange lo hi k = true := by
    unfold inKeyRange
    simp [hin.1, hin.2]
  have hBlock :
      innodbInsertWithGapLock keys lo hi k = GapInsertOutcome.blockedByGapLock keys := by
    simp [innodbInsertWithGapLock, hIn]
  have hPres :
      rangeCount lo hi (gapInsertKeys (innodbInsertWithGapLock keys lo hi k)) =
        rangeCount lo hi keys := by
    rw [hBlock]
    rfl
  have hPhantom :
      rangeCount lo hi (unprotectedInsert keys k) = rangeCount lo hi keys + 1 := by
    simp [unprotectedInsert, rangeCount, hIn]
    omega
  exact And.intro hBlock (And.intro hPres hPhantom)

/-! ## 3. Redis atomic INCRBY conservation vs GET+SET lost update -/

def redisAtomicIncrby (v d : Int) : Int :=
  v + d

def redisAtomicConcurrentIncrby (init d1 d2 : Int) : Int :=
  redisAtomicIncrby (redisAtomicIncrby init d1) d2

def redisNonAtomicGetSetLostUpdate (init d1 d2 : Int) : Int :=
  let observed1 := init
  let observed2 := init
  let _afterClient1 := observed1 + d1
  observed2 + d2

theorem redis_atomic_incrby_conserves_vs_get_set_lost_update
    (init d1 d2 : Int) :
    redisAtomicConcurrentIncrby init d1 d2 = init + d1 + d2 /\
    redisAtomicConcurrentIncrby init d1 d2 = redisAtomicConcurrentIncrby init d2 d1 /\
    (Not (d1 = 0) ->
      Not (redisNonAtomicGetSetLostUpdate init d1 d2 =
        redisAtomicConcurrentIncrby init d1 d2)) /\
    (redisNonAtomicGetSetLostUpdate 10 5 7 = 17 /\
     redisAtomicConcurrentIncrby 10 5 7 = 22 /\
     Not (redisNonAtomicGetSetLostUpdate 10 5 7 = redisAtomicConcurrentIncrby 10 5 7)) := by
  unfold redisAtomicConcurrentIncrby redisAtomicIncrby redisNonAtomicGetSetLostUpdate
  have hSum : init + d1 + d2 = init + d1 + d2 := rfl
  have hComm : init + d1 + d2 = init + d2 + d1 := by omega
  have hLost : Not (d1 = 0) -> Not (init + d2 = init + d1 + d2) := by
    intro hd1 heq
    omega
  have hWitness :
      (10 : Int) + 7 = 17 /\
      (10 : Int) + 5 + 7 = 22 /\
      Not ((10 : Int) + 7 = (10 : Int) + 5 + 7) := by
    decide
  exact And.intro hSum (And.intro hComm (And.intro hLost hWitness))

/-! ## 4. Redis SET NX EX mutual exclusion until TTL vs stale-owner unfenced write -/

structure LockEntry where
  owner : Nat
  expiresAt : Nat
  deriving DecidableEq, Repr

structure LockAcquireResult where
  granted : Bool
  state : Option LockEntry
  deriving DecidableEq, Repr

def lockActive (entry : LockEntry) (now : Nat) : Bool :=
  decide (now < entry.expiresAt)

def redisSetNxEx (cur : Option LockEntry) (owner now ttl : Nat) : LockAcquireResult :=
  match cur with
  | none =>
      { granted := true, state := some { owner := owner, expiresAt := now + ttl } }
  | some entry =>
      if lockActive entry now then
        { granted := false, state := some entry }
      else
        { granted := true, state := some { owner := owner, expiresAt := now + ttl } }

structure UnfencedResource where
  lock : Option LockEntry
  value : Int
  lastWriter : Nat
  deriving DecidableEq, Repr

def unfencedWrite (res : UnfencedResource) (writer : Nat) (newVal : Int) : UnfencedResource :=
  { res with value := newVal, lastWriter := writer }

def staleOwnerPostTtlResource : UnfencedResource :=
  let r1 := redisSetNxEx none 1 0 5
  let r2 := redisSetNxEx r1.state 2 6 5
  let afterOwner2 := unfencedWrite { lock := r2.state, value := 0, lastWriter := 0 } 2 200
  unfencedWrite afterOwner2 1 100

theorem redis_set_nx_ex_mutual_exclusion_until_ttl
    (owner1 owner2 expiresAt now ttl2 : Nat)
    (hBeforeExpiry : now < expiresAt) :
    let cur := some { owner := owner1, expiresAt := expiresAt }
    let res := redisSetNxEx cur owner2 now ttl2
    res.granted = false /\
    res.state = cur /\
    (staleOwnerPostTtlResource.lock = some { owner := 2, expiresAt := 11 } /\
     staleOwnerPostTtlResource.lastWriter = 1 /\
     staleOwnerPostTtlResource.value = 100 /\
     Not (staleOwnerPostTtlResource.value = 200)) := by
  have hAct : lockActive { owner := owner1, expiresAt := expiresAt } now = true := by
    unfold lockActive
    simp [hBeforeExpiry]
  have hMutex :
      (redisSetNxEx (some { owner := owner1, expiresAt := expiresAt }) owner2 now ttl2).granted =
        false /\
      (redisSetNxEx (some { owner := owner1, expiresAt := expiresAt }) owner2 now ttl2).state =
        some { owner := owner1, expiresAt := expiresAt } := by
    simp [redisSetNxEx, hAct]
  have hStale :
      staleOwnerPostTtlResource.lock = some { owner := 2, expiresAt := 11 } /\
      staleOwnerPostTtlResource.lastWriter = 1 /\
      staleOwnerPostTtlResource.value = 100 /\
      Not (staleOwnerPostTtlResource.value = 200) := by
    unfold staleOwnerPostTtlResource unfencedWrite redisSetNxEx lockActive
    decide
  exact And.intro hMutex.1 (And.intro hMutex.2 hStale)

/-! ## 5. Kafka partition offset monotonicity and rebalance idempotent sink -/

structure PartitionRecord where
  partition : Nat
  offset : Nat
  amount : Int
  deriving DecidableEq, Repr

structure PartitionLog where
  partition : Nat
  nextOffset : Nat
  records : List PartitionRecord
  deriving DecidableEq, Repr

def emptyPartitionLog (p : Nat) : PartitionLog :=
  { partition := p, nextOffset := 0, records := [] }

def appendPartitionRecord (log : PartitionLog) (amount : Int) : PartitionLog :=
  let recEntry : PartitionRecord :=
    { partition := log.partition, offset := log.nextOffset, amount := amount }
  { log with
    nextOffset := log.nextOffset + 1
    records := log.records ++ [recEntry] }

def strictlyIncreasingOffsets : List PartitionRecord -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      decide (a.offset < b.offset) && strictlyIncreasingOffsets (b :: rest)

def rawSinkApply (total : Int) (ev : PartitionRecord) : Int :=
  total + ev.amount

def rawSinkRun (events : List PartitionRecord) : Int :=
  events.foldl rawSinkApply 0

structure IdempotentSinkState where
  processedKeys : List (Prod Nat Nat)
  total : Int
  deriving DecidableEq, Repr

def keyProcessed (keys : List (Prod Nat Nat)) (k : Prod Nat Nat) : Bool :=
  keys.any (fun x => decide (x = k))

def idempotentSinkApply
    (st : IdempotentSinkState) (ev : PartitionRecord) : IdempotentSinkState :=
  let key : Prod Nat Nat := (ev.partition, ev.offset)
  if keyProcessed st.processedKeys key then
    st
  else
    { processedKeys := key :: st.processedKeys, total := st.total + ev.amount }

def idempotentSinkRun (events : List PartitionRecord) : IdempotentSinkState :=
  events.foldl idempotentSinkApply { processedKeys := [], total := 0 }

def sampleKafkaLog : PartitionLog :=
  appendPartitionRecord
    (appendPartitionRecord
      (appendPartitionRecord (emptyPartitionLog 0) 30)
      40)
    50

def sampleRebalanceEvents : List PartitionRecord :=
  [ { partition := 0, offset := 0, amount := 30 }
  , { partition := 0, offset := 1, amount := 40 }
  , { partition := 0, offset := 1, amount := 40 }
  , { partition := 0, offset := 2, amount := 50 } ]

theorem idempotent_sink_deduplicates_immediate_replay
    (st : IdempotentSinkState) (ev : PartitionRecord) :
    idempotentSinkApply (idempotentSinkApply st ev) ev = idempotentSinkApply st ev := by
  cases hSeen : keyProcessed st.processedKeys (ev.partition, ev.offset) with
  | true =>
      simp [idempotentSinkApply, hSeen]
  | false =>
      simp only [idempotentSinkApply, hSeen]
      simp [keyProcessed]

theorem kafka_partition_offset_monotonic_and_rebalance_requires_idempotency
    (log : PartitionLog) (a1 a2 : Int)
    (st : IdempotentSinkState) (ev : PartitionRecord) :
    log.nextOffset < (appendPartitionRecord log a1).nextOffset /\
    (appendPartitionRecord log a1).nextOffset <
      (appendPartitionRecord (appendPartitionRecord log a1) a2).nextOffset /\
    idempotentSinkApply (idempotentSinkApply st ev) ev = idempotentSinkApply st ev /\
    strictlyIncreasingOffsets sampleKafkaLog.records = true /\
    rawSinkRun sampleKafkaLog.records = 120 /\
    rawSinkRun sampleRebalanceEvents = 160 /\
    Not (rawSinkRun sampleRebalanceEvents = rawSinkRun sampleKafkaLog.records) /\
    (idempotentSinkRun sampleRebalanceEvents).total = rawSinkRun sampleKafkaLog.records := by
  have hStep1 : log.nextOffset < (appendPartitionRecord log a1).nextOffset := by
    simp [appendPartitionRecord]
  have hStep2 :
      (appendPartitionRecord log a1).nextOffset <
        (appendPartitionRecord (appendPartitionRecord log a1) a2).nextOffset := by
    simp [appendPartitionRecord]
  have hIdem :
      idempotentSinkApply (idempotentSinkApply st ev) ev = idempotentSinkApply st ev :=
    idempotent_sink_deduplicates_immediate_replay st ev
  have hConcrete :
      strictlyIncreasingOffsets sampleKafkaLog.records = true /\
      rawSinkRun sampleKafkaLog.records = 120 /\
      rawSinkRun sampleRebalanceEvents = 160 /\
      Not (rawSinkRun sampleRebalanceEvents = rawSinkRun sampleKafkaLog.records) /\
      (idempotentSinkRun sampleRebalanceEvents).total = rawSinkRun sampleKafkaLog.records := by
    unfold strictlyIncreasingOffsets sampleKafkaLog sampleRebalanceEvents
      appendPartitionRecord emptyPartitionLog rawSinkRun rawSinkApply
      idempotentSinkRun idempotentSinkApply keyProcessed
    decide
  exact And.intro hStep1 (And.intro hStep2 (And.intro hIdem hConcrete))

/-! ## 6. Honest blockedNotInstalled boundary for uninstalled servers -/

inductive ExternalServerKind where
  | mysql
  | redis
  | kafka
  deriving DecidableEq, Repr

inductive ServerExecutionVerdict where
  | executedLive
  | blockedNotInstalled
  | unknown
  deriving DecidableEq, Repr

def serverExecutionVerdict
    (binaryPresent : Bool) (loopbackProbeRan : Bool) : ServerExecutionVerdict :=
  let _ := loopbackProbeRan
  if binaryPresent then
    ServerExecutionVerdict.executedLive
  else
    ServerExecutionVerdict.blockedNotInstalled

theorem uninstalled_mysql_redis_kafka_remains_blocked_not_installed
    (srv : ExternalServerKind) (loopbackProbeRan : Bool) :
    let v := serverExecutionVerdict false loopbackProbeRan
    (v = ServerExecutionVerdict.blockedNotInstalled \/
     v = ServerExecutionVerdict.unknown) /\
    Not (v = ServerExecutionVerdict.executedLive) := by
  cases srv <;> exact And.intro (Or.inl rfl) (by simp [serverExecutionVerdict])

end ExternalBrokerMysqlSemantics
