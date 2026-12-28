import Std

/-!
W207: Executable formal semantics and proofs for PostgreSQL MVCC Repeatable Read
write skew, Serializable Snapshot Isolation (SSI) SQLSTATE 40001 rejection,
SELECT ... FOR UPDATE row-level serialization, SAVEPOINT / ROLLBACK TO SAVEPOINT
outer-transaction preservation, CHECK constraint + BEFORE INSERT trigger guards,
and honest external backend status verdicts.
-/

namespace PostgresqlLiveMvcc

/-! ## 1. PostgreSQL MVCC Repeatable Read write skew vs Serializable SSI -/

inductive Doctor where
  | alice
  | bob
  deriving DecidableEq, Repr

abbrev OnCallState := Doctor -> Bool

def initialOnCall : OnCallState := fun _ => true

def onCallCount (st : OnCallState) : Nat :=
  (if st Doctor.alice then 1 else 0) + (if st Doctor.bob then 1 else 0)

def onCallInvariant (st : OnCallState) : Prop :=
  onCallCount st >= 1

structure PgTxn where
  readTs : Nat
  commitTs : Nat
  readSet : Doctor -> Bool
  observed : OnCallState
  writeSet : Doctor -> Bool
  writeVal : Doctor -> Bool

def applyPgTxn (st : OnCallState) (tx : PgTxn) : OnCallState :=
  fun d => if tx.writeSet d then tx.writeVal d else st d

def applyPgConcurrent (st : OnCallState) (t1 t2 : PgTxn) : OnCallState :=
  applyPgTxn (applyPgTxn st t1) t2

def disjointWriteSets (t1 t2 : PgTxn) : Prop :=
  forall d : Doctor, Not (t1.writeSet d = true /\ t2.writeSet d = true)

def rwDependency (reader writer : PgTxn) : Prop :=
  exists d : Doctor, reader.readSet d = true /\ writer.writeSet d = true

def rwAntidependencyCycle (t1 t2 : PgTxn) : Prop :=
  rwDependency t1 t2 /\ rwDependency t2 t1

def hasRwDep (reader writer : PgTxn) : Bool :=
  (reader.readSet Doctor.alice && writer.writeSet Doctor.alice) ||
  (reader.readSet Doctor.bob && writer.writeSet Doctor.bob)

def hasDangerousStructure (t1 t2 : PgTxn) : Bool :=
  hasRwDep t1 t2 && hasRwDep t2 t1

theorem hasRwDep_of_rwDependency (r w : PgTxn) (h : rwDependency r w) :
    hasRwDep r w = true := by
  cases h with
  | intro d hd =>
      cases hd with
      | intro hr hw =>
          cases d with
          | alice =>
              simp [hasRwDep, hr, hw]
          | bob =>
              simp [hasRwDep, hr, hw]

theorem hasDangerousStructure_of_cycle (t1 t2 : PgTxn)
    (h : rwAntidependencyCycle t1 t2) :
    hasDangerousStructure t1 t2 = true := by
  cases h with
  | intro h12 h21 =>
      have b12 := hasRwDep_of_rwDependency t1 t2 h12
      have b21 := hasRwDep_of_rwDependency t2 t1 h21
      simp [hasDangerousStructure, b12, b21]

def repeatableReadAdmits (t1 t2 : PgTxn) : Prop :=
  t1.readTs = t2.readTs /\
  t1.readTs < t1.commitTs /\
  t2.readTs < t2.commitTs /\
  disjointWriteSets t1 t2 /\
  (forall d : Doctor, t1.observed d = initialOnCall d) /\
  (forall d : Doctor, t2.observed d = initialOnCall d) /\
  onCallInvariant t1.observed /\
  onCallInvariant t2.observed

def writeAliceOnly : Doctor -> Bool
  | Doctor.alice => true
  | Doctor.bob => false

def writeBobOnly : Doctor -> Bool
  | Doctor.alice => false
  | Doctor.bob => true

def txnAliceOffCall : PgTxn :=
  { readTs := 0
    commitTs := 1
    readSet := fun _ => true
    observed := initialOnCall
    writeSet := writeAliceOnly
    writeVal := fun _ => false }

def txnBobOffCall : PgTxn :=
  { readTs := 0
    commitTs := 2
    readSet := fun _ => true
    observed := initialOnCall
    writeSet := writeBobOnly
    writeVal := fun _ => false }

def writeSkewFinalState : OnCallState :=
  applyPgConcurrent initialOnCall txnAliceOffCall txnBobOffCall

theorem pg_repeatable_read_write_skew_counterexample :
    repeatableReadAdmits txnAliceOffCall txnBobOffCall /\
    onCallCount initialOnCall = 2 /\
    onCallCount writeSkewFinalState = 0 /\
    Not (onCallInvariant writeSkewFinalState) := by
  have hdisj : disjointWriteSets txnAliceOffCall txnBobOffCall := by
    intro d h
    cases h with
    | intro h1 h2 =>
        cases d with
        | alice =>
            have hb : txnBobOffCall.writeSet Doctor.alice = false := rfl
            rw [hb] at h2
            contradiction
        | bob =>
            have ha : txnAliceOffCall.writeSet Doctor.bob = false := rfl
            rw [ha] at h1
            contradiction
  have hObs1 : forall d : Doctor, txnAliceOffCall.observed d = initialOnCall d := by
    intro d
    rfl
  have hObs2 : forall d : Doctor, txnBobOffCall.observed d = initialOnCall d := by
    intro d
    rfl
  have hInv1 : onCallInvariant txnAliceOffCall.observed := by
    unfold onCallInvariant onCallCount txnAliceOffCall initialOnCall
    decide
  have hInv2 : onCallInvariant txnBobOffCall.observed := by
    unfold onCallInvariant onCallCount txnBobOffCall initialOnCall
    decide
  have hRR : repeatableReadAdmits txnAliceOffCall txnBobOffCall := by
    unfold repeatableReadAdmits
    exact And.intro rfl (And.intro (by decide) (And.intro (by decide)
      (And.intro hdisj (And.intro hObs1 (And.intro hObs2
        (And.intro hInv1 hInv2))))))
  have hInit : onCallCount initialOnCall = 2 := by
    unfold onCallCount initialOnCall
    decide
  have hFinal : onCallCount writeSkewFinalState = 0 := by
    unfold onCallCount writeSkewFinalState applyPgConcurrent applyPgTxn
      txnAliceOffCall txnBobOffCall writeAliceOnly writeBobOnly initialOnCall
    decide
  have hViol : Not (onCallInvariant writeSkewFinalState) := by
    unfold onCallInvariant
    rw [hFinal]
    decide
  exact And.intro hRR (And.intro hInit (And.intro hFinal hViol))

inductive SsiOutcome where
  | committed (st : OnCallState)
  | abortedSerializationFailure (sqlstate : String) (st : OnCallState)

def ssiResultState : SsiOutcome -> OnCallState
  | SsiOutcome.committed st => st
  | SsiOutcome.abortedSerializationFailure _ st => st

def ssiSqlState : SsiOutcome -> Option String
  | SsiOutcome.committed _ => none
  | SsiOutcome.abortedSerializationFailure code _ => some code

def ssiExecuteSecond (t1 t2 : PgTxn) : SsiOutcome :=
  let st1 := applyPgTxn initialOnCall t1
  if hasDangerousStructure t1 t2 then
    SsiOutcome.abortedSerializationFailure "40001" st1
  else
    SsiOutcome.committed (applyPgTxn st1 t2)

theorem pg_serializable_ssi_blocks_write_skew
    (t1 t2 : PgTxn)
    (hcycle : rwAntidependencyCycle t1 t2)
    (hinv1 : onCallInvariant (applyPgTxn initialOnCall t1)) :
    ssiExecuteSecond t1 t2 =
      SsiOutcome.abortedSerializationFailure "40001" (applyPgTxn initialOnCall t1) /\
    ssiSqlState (ssiExecuteSecond t1 t2) = some "40001" /\
    onCallInvariant (ssiResultState (ssiExecuteSecond t1 t2)) := by
  have hdanger : hasDangerousStructure t1 t2 = true :=
    hasDangerousStructure_of_cycle t1 t2 hcycle
  have hExec :
      ssiExecuteSecond t1 t2 =
        SsiOutcome.abortedSerializationFailure "40001" (applyPgTxn initialOnCall t1) := by
    simp [ssiExecuteSecond, hdanger]
  have hCode : ssiSqlState (ssiExecuteSecond t1 t2) = some "40001" := by
    rw [hExec]
    rfl
  have hSafe : onCallInvariant (ssiResultState (ssiExecuteSecond t1 t2)) := by
    rw [hExec]
    exact hinv1
  exact And.intro hExec (And.intro hCode hSafe)

theorem concrete_doctor_cycle : rwAntidependencyCycle txnAliceOffCall txnBobOffCall := by
  have h12 : rwDependency txnAliceOffCall txnBobOffCall :=
    Exists.intro Doctor.bob (And.intro rfl rfl)
  have h21 : rwDependency txnBobOffCall txnAliceOffCall :=
    Exists.intro Doctor.alice (And.intro rfl rfl)
  exact And.intro h12 h21

theorem concrete_alice_preserves_oncall :
    onCallInvariant (applyPgTxn initialOnCall txnAliceOffCall) := by
  unfold onCallInvariant onCallCount applyPgTxn txnAliceOffCall writeAliceOnly initialOnCall
  decide

/-! ## 2. SELECT ... FOR UPDATE row-level lock prevents lost update -/

structure AccountPair where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr

def transferOnce (acc : AccountPair) (amount : Nat) : AccountPair :=
  if amount <= acc.src then
    { src := acc.src - amount, dst := acc.dst + amount }
  else
    acc

def serializedForUpdate (acc : AccountPair) (a1 a2 : Nat) : AccountPair :=
  transferOnce (transferOnce acc a1) a2

def lostUpdateOverwrite (acc : AccountPair) (a2 : Nat) : AccountPair :=
  transferOnce acc a2

theorem pg_select_for_update_row_lock_prevents_lost_update
    (acc : AccountPair) (a1 a2 : Nat)
    (hfund : a1 + a2 <= acc.src) :
    (serializedForUpdate acc a1 a2).src = acc.src - a1 - a2 /\
    (serializedForUpdate acc a1 a2).dst = acc.dst + a1 + a2 /\
    (serializedForUpdate acc a1 a2).src + (serializedForUpdate acc a1 a2).dst =
      acc.src + acc.dst /\
    (a1 > 0 -> (serializedForUpdate acc a1 a2).dst != (lostUpdateOverwrite acc a2).dst) := by
  have h1 : a1 <= acc.src := by omega
  have h2 : a2 <= acc.src - a1 := by omega
  have h2base : a2 <= acc.src := by omega
  have hstep1 : transferOnce acc a1 = { src := acc.src - a1, dst := acc.dst + a1 } := by
    simp [transferOnce, h1]
  have hstep2 :
      serializedForUpdate acc a1 a2 =
        { src := acc.src - a1 - a2, dst := acc.dst + a1 + a2 } := by
    unfold serializedForUpdate
    rw [hstep1]
    simp [transferOnce, h2]
  have hsrc : (serializedForUpdate acc a1 a2).src = acc.src - a1 - a2 := by
    rw [hstep2]
  have hdst : (serializedForUpdate acc a1 a2).dst = acc.dst + a1 + a2 := by
    rw [hstep2]
  have hsum :
      (serializedForUpdate acc a1 a2).src + (serializedForUpdate acc a1 a2).dst =
        acc.src + acc.dst := by
    rw [hsrc, hdst]
    omega
  have hnolost :
      a1 > 0 -> (serializedForUpdate acc a1 a2).dst != (lostUpdateOverwrite acc a2).dst := by
    intro hpos
    have hlost : (lostUpdateOverwrite acc a2).dst = acc.dst + a2 := by
      simp [lostUpdateOverwrite, transferOnce, h2base]
    rw [hdst, hlost]
    simp
    omega
  exact And.intro hsrc (And.intro hdst (And.intro hsum hnolost))

/-! ## 3. SAVEPOINT / ROLLBACK TO SAVEPOINT preserves outer transaction -/

abbrev TableState := List Nat

abbrev TxStack := List TableState

def txBegin (committed : TableState) : TxStack :=
  [committed]

def txInsert (row : Nat) : TxStack -> TxStack
  | [] => []
  | top :: rest => (row :: top) :: rest

def txSavepoint : TxStack -> TxStack
  | [] => []
  | top :: rest => top :: top :: rest

def txRollbackToSavepoint : TxStack -> TxStack
  | [] => []
  | [_] => []
  | _ :: saved :: rest => saved :: rest

def txCommit : TxStack -> Option TableState
  | [top] => some top
  | _ => none

def applyInserts (ops : List Nat) (st : TxStack) : TxStack :=
  ops.foldl (fun acc row => txInsert row acc) st

theorem applyInserts_cons (ops : List Nat) (top : TableState) (rest : TxStack) :
    exists top' : TableState, applyInserts ops (top :: rest) = top' :: rest := by
  induction ops generalizing top with
  | nil =>
      exact Exists.intro top rfl
  | cons row more ih =>
      simp only [applyInserts, List.foldl_cons, txInsert]
      exact ih (row :: top)

theorem pg_savepoint_rollback_preserves_outer_tx
    (committed : TableState) (outerOps innerOps : List Nat) :
    txCommit (txRollbackToSavepoint
      (applyInserts innerOps (txSavepoint (applyInserts outerOps (txBegin committed))))) =
    txCommit (applyInserts outerOps (txBegin committed)) := by
  have houter := applyInserts_cons outerOps committed []
  cases houter with
  | intro outerTop hOuterEq =>
      rw [txBegin, hOuterEq]
      simp only [txSavepoint]
      have hinner := applyInserts_cons innerOps outerTop [outerTop]
      cases hinner with
      | intro innerTop hInnerEq =>
          rw [hInnerEq]
          rfl

/-! ## 4. CHECK (amount >= 0) constraint and BEFORE INSERT trigger guard -/

def checkNonNeg (amount : Int) : Bool :=
  decide (0 <= amount)

def triggerGuardNonNeg (amount : Int) : Bool :=
  decide (0 <= amount)

inductive InsertResult where
  | accepted (ledger : List Int)
  | rejectedCheckViolation
  | rejectedTriggerException
  deriving DecidableEq, Repr

def pgInsertWithCheckOnly (ledger : List Int) (amount : Int) : InsertResult :=
  if checkNonNeg amount then
    InsertResult.accepted (amount :: ledger)
  else
    InsertResult.rejectedCheckViolation

def pgInsertWithTriggerAndCheck (ledger : List Int) (amount : Int) : InsertResult :=
  if !triggerGuardNonNeg amount then
    InsertResult.rejectedTriggerException
  else if !checkNonNeg amount then
    InsertResult.rejectedCheckViolation
  else
    InsertResult.accepted (amount :: ledger)

def AllNonNeg (ledger : List Int) : Prop :=
  forall a : Int, List.Mem a ledger -> 0 <= a

def resultLedger (ledger : List Int) : InsertResult -> List Int
  | InsertResult.accepted next => next
  | InsertResult.rejectedCheckViolation => ledger
  | InsertResult.rejectedTriggerException => ledger

theorem pg_check_constraint_and_trigger_enforces_nonneg
    (ledger : List Int) (amount : Int) (hledger : AllNonNeg ledger) :
    AllNonNeg (resultLedger ledger (pgInsertWithTriggerAndCheck ledger amount)) /\
    AllNonNeg (resultLedger ledger (pgInsertWithCheckOnly ledger amount)) /\
    (amount < 0 ->
      pgInsertWithTriggerAndCheck ledger amount = InsertResult.rejectedTriggerException /\
      pgInsertWithCheckOnly ledger amount = InsertResult.rejectedCheckViolation /\
      resultLedger ledger (pgInsertWithTriggerAndCheck ledger amount) = ledger /\
      resultLedger ledger (pgInsertWithCheckOnly ledger amount) = ledger) := by
  by_cases hge : 0 <= amount
  case pos =>
      have hchk : checkNonNeg amount = true := by
        simp [checkNonNeg, hge]
      have htrg : triggerGuardNonNeg amount = true := by
        simp [triggerGuardNonNeg, hge]
      have hAllCons : AllNonNeg (amount :: ledger) := by
        intro a ha
        cases ha with
        | head => exact hge
        | tail _ htail => exact hledger a htail
      have h1 : AllNonNeg (resultLedger ledger (pgInsertWithTriggerAndCheck ledger amount)) := by
        simp [pgInsertWithTriggerAndCheck, htrg, hchk, resultLedger]
        exact hAllCons
      have h2 : AllNonNeg (resultLedger ledger (pgInsertWithCheckOnly ledger amount)) := by
        simp [pgInsertWithCheckOnly, hchk, resultLedger]
        exact hAllCons
      have hneg : amount < 0 ->
          pgInsertWithTriggerAndCheck ledger amount = InsertResult.rejectedTriggerException /\
          pgInsertWithCheckOnly ledger amount = InsertResult.rejectedCheckViolation /\
          resultLedger ledger (pgInsertWithTriggerAndCheck ledger amount) = ledger /\
          resultLedger ledger (pgInsertWithCheckOnly ledger amount) = ledger := by
        intro hlt
        omega
      exact And.intro h1 (And.intro h2 hneg)
  case neg =>
      have hchk : checkNonNeg amount = false := by
        simp [checkNonNeg, hge]
      have htrg : triggerGuardNonNeg amount = false := by
        simp [triggerGuardNonNeg, hge]
      have h1 : AllNonNeg (resultLedger ledger (pgInsertWithTriggerAndCheck ledger amount)) := by
        simp [pgInsertWithTriggerAndCheck, htrg, resultLedger]
        exact hledger
      have h2 : AllNonNeg (resultLedger ledger (pgInsertWithCheckOnly ledger amount)) := by
        simp [pgInsertWithCheckOnly, hchk, resultLedger]
        exact hledger
      have hneg : amount < 0 ->
          pgInsertWithTriggerAndCheck ledger amount = InsertResult.rejectedTriggerException /\
          pgInsertWithCheckOnly ledger amount = InsertResult.rejectedCheckViolation /\
          resultLedger ledger (pgInsertWithTriggerAndCheck ledger amount) = ledger /\
          resultLedger ledger (pgInsertWithCheckOnly ledger amount) = ledger := by
        intro _hlt
        simp [pgInsertWithTriggerAndCheck, pgInsertWithCheckOnly, htrg, hchk, resultLedger]
      exact And.intro h1 (And.intro h2 hneg)

/-! ## 5. Honest status for uninstalled external backends (MySQL, Redis, Kafka) -/

inductive LiveDbBackend where
  | postgresql18
  | mysql
  | redis
  | kafka
  deriving DecidableEq, Repr

inductive LiveExecutionVerdict where
  | executedLivePostgresql18
  | blockedNotInstalled
  | unknown
  deriving DecidableEq, Repr

def backendInstalled : LiveDbBackend -> Bool
  | LiveDbBackend.postgresql18 => true
  | LiveDbBackend.mysql => false
  | LiveDbBackend.redis => false
  | LiveDbBackend.kafka => false

def liveBackendVerdict (b : LiveDbBackend) : LiveExecutionVerdict :=
  if backendInstalled b then
    LiveExecutionVerdict.executedLivePostgresql18
  else
    LiveExecutionVerdict.blockedNotInstalled

def IsUninstalledExternal : LiveDbBackend -> Prop
  | LiveDbBackend.postgresql18 => False
  | LiveDbBackend.mysql => True
  | LiveDbBackend.redis => True
  | LiveDbBackend.kafka => True

theorem uninstalled_mysql_redis_kafka_remains_blocked_or_unknown
    (b : LiveDbBackend) (h : IsUninstalledExternal b) :
    (liveBackendVerdict b = LiveExecutionVerdict.blockedNotInstalled \/
     liveBackendVerdict b = LiveExecutionVerdict.unknown) /\
    Not (liveBackendVerdict b = LiveExecutionVerdict.executedLivePostgresql18) := by
  cases b with
  | postgresql18 =>
      cases h
  | mysql =>
      exact And.intro (Or.inl rfl) (by simp [liveBackendVerdict, backendInstalled])
  | redis =>
      exact And.intro (Or.inl rfl) (by simp [liveBackendVerdict, backendInstalled])
  | kafka =>
      exact And.intro (Or.inl rfl) (by simp [liveBackendVerdict, backendInstalled])

end PostgresqlLiveMvcc
