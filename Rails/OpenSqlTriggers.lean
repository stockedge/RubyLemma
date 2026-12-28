import Std

/-!
W186: Restricted modeling of raw SQL and SQLite CREATE TRIGGER invariants.

This module formalizes a bounded, whitelisted fragment of SQLite triggers:

* BEFORE INSERT RAISE(ABORT) guard for non-negative account balances.
* AFTER INSERT append-only audit-log trigger preserving an ID bijection.
* Bounded acyclic AFTER UPDATE cascade (accounts -> mirrors, depth 1, DAG).
* Cyclic trigger graph (tableA -> tableB -> tableA) nontermination witness.
* Raw SQL bypass of the application validation layer is still caught by the
  database BEFORE INSERT trigger.
* Unmodeled SQL UDFs or extensions fail closed and return no verdict.

All syntax in this file is pure ASCII.
-/

namespace OpenSqlTriggers

structure Account where
  id : Nat
  balance : Int
  deriving Repr, BEq, DecidableEq

structure AuditEntry where
  accountId : Nat
  balance : Int
  deriving Repr, BEq, DecidableEq

structure Mirror where
  accountId : Nat
  balance : Int
  deriving Repr, BEq, DecidableEq

structure DbState where
  accounts : List Account
  auditLog : List AuditEntry
  mirrors : List Mirror
  deriving Repr, BEq, DecidableEq

def emptyState : DbState :=
  { accounts := [], auditLog := [], mirrors := [] }

def accountNonNegative (a : Account) : Bool :=
  decide (a.balance >= 0)

def accountsInvariant (accounts : List Account) : Bool :=
  accounts.all accountNonNegative

/-- BEFORE INSERT guard: the balance must be non-negative. -/
def beforeInsertGuard (balance : Int) : Bool :=
  decide (balance >= 0)

inductive TriggerOutcome where
  | aborted (state : DbState)
  | committed (state : DbState)
  deriving Repr, BEq, DecidableEq

/-- Synchronize the mirror row for an account (one row per account id). -/
def syncMirror (id : Nat) (balance : Int) (mirrors : List Mirror) : List Mirror :=
  { accountId := id, balance := balance } ::
    mirrors.filter (fun m => m.accountId != id)

theorem syncMirror_contains (id : Nat) (balance : Int) (mirrors : List Mirror) :
    List.Mem (Mirror.mk id balance) (syncMirror id balance mirrors) := by
  unfold syncMirror
  exact List.Mem.head _

/-- AFTER INSERT audit trigger appends one audit row. -/
def auditTrigger (id : Nat) (balance : Int) (s : DbState) : DbState :=
  { s with
    auditLog := s.auditLog ++ [{ accountId := id, balance := balance }] }

/-- Executing an account insert through the database trigger pipeline. -/
def insertAccount (s : DbState) (id : Nat) (balance : Int) : TriggerOutcome :=
  match beforeInsertGuard balance with
  | false => TriggerOutcome.aborted s
  | true =>
      let s1 :=
        { s with
          accounts := s.accounts ++ [{ id := id, balance := balance }] }
      let s2 := auditTrigger id balance s1
      TriggerOutcome.committed
        { s2 with mirrors := syncMirror id balance s2.mirrors }

/-- Application-layer validation blocked only when it is not bypassed. -/
def appValidationBlocked (bypassAppValidation : Bool) (balance : Int) : Bool :=
  (!bypassAppValidation) && decide (balance < 0)

/-- Insert path with an optional bypass of the application validation layer. -/
def insertWithLayers
    (bypassAppValidation : Bool) (s : DbState) (id : Nat) (balance : Int) :
    TriggerOutcome :=
  match appValidationBlocked bypassAppValidation balance with
  | true => TriggerOutcome.aborted s
  | false => insertAccount s id balance

def auditIds (s : DbState) : List Nat :=
  s.auditLog.map (fun e => e.accountId)

def accountIds (s : DbState) : List Nat :=
  s.accounts.map (fun a => a.id)

def auditBijection (s : DbState) : Prop :=
  s.auditLog.length = s.accounts.length /\ auditIds s = accountIds s

/-- Theorem 1: a negative balance is aborted by the BEFORE INSERT trigger,
leaving the account table unchanged and preserving non-negativity. -/
theorem before_insert_abort_trigger_enforces_invariant
    (s : DbState) (id : Nat) (balance : Int)
    (hneg : balance < 0)
    (hinv : forall a : Account, List.Mem a s.accounts -> a.balance >= 0) :
    insertAccount s id balance = TriggerOutcome.aborted s /\
    (forall a : Account, List.Mem a s.accounts -> a.balance >= 0) := by
  have hguard : beforeInsertGuard balance = false := by
    simp [beforeInsertGuard, Int.not_le.mpr hneg]
  constructor
  case left =>
    unfold insertAccount
    rw [hguard]
  case right =>
    exact hinv

/-- Theorem 5: when raw SQL bypasses the application validation layer, the
database BEFORE INSERT trigger still aborts invalid inserts. -/
theorem raw_sql_bypass_caught_by_db_trigger
    (s : DbState) (id : Nat) (balance : Int)
    (hneg : balance < 0)
    (hinv : forall a : Account, List.Mem a s.accounts -> a.balance >= 0) :
    appValidationBlocked true balance = false /\
    insertWithLayers true s id balance = TriggerOutcome.aborted s /\
    (forall a : Account, List.Mem a s.accounts -> a.balance >= 0) := by
  have hblock : appValidationBlocked true balance = false := by
    simp [appValidationBlocked]
  have hdb := before_insert_abort_trigger_enforces_invariant
    s id balance hneg hinv
  constructor
  case left =>
    exact hblock
  case right =>
    constructor
    case left =>
      unfold insertWithLayers
      rw [hblock]
      exact hdb.1
    case right =>
      exact hinv

/-- Theorem 2: every valid insert commits both the account row and a matching
audit_log row, preserving length and ID bijection. -/
theorem after_insert_audit_trigger_preserves_log_bijection
    (s : DbState) (id : Nat) (balance : Int)
    (hvalid : balance >= 0)
    (hbijection : auditBijection s) :
    exists s' : DbState,
      insertAccount s id balance = TriggerOutcome.committed s' /\
      auditBijection s' /\
      s'.accounts.length = s.accounts.length + 1 /\
      s'.auditLog.length = s.auditLog.length + 1 /\
      List.Mem (Account.mk id balance) s'.accounts /\
      List.Mem (AuditEntry.mk id balance) s'.auditLog /\
      auditIds s' = accountIds s' := by
  have hguard : beforeInsertGuard balance = true := by
    simp [beforeInsertGuard, hvalid]
  have hids : auditIds s = accountIds s := hbijection.2
  unfold auditIds accountIds at hids
  let target : DbState :=
    { accounts := s.accounts ++ [{ id := id, balance := balance }],
      auditLog := s.auditLog ++ [{ accountId := id, balance := balance }],
      mirrors := syncMirror id balance s.mirrors }
  have hcommit : insertAccount s id balance = TriggerOutcome.committed target := by
    simp [insertAccount, hguard, auditTrigger, target]
  refine Exists.intro target ?_
  constructor
  case left =>
    exact hcommit
  case right =>
    constructor
    case left =>
      unfold auditBijection auditIds accountIds
      constructor
      case left =>
        simp [target, hbijection.1]
      case right =>
        simp [target, List.map_append, hids]
    case right =>
      constructor
      case left =>
        simp [target]
      case right =>
        constructor
        case left =>
          simp [target]
        case right =>
          constructor
          case left =>
            unfold target
            exact List.mem_append_right s.accounts (List.Mem.head [])
          case right =>
            constructor
            case left =>
              unfold target
              exact List.mem_append_right s.auditLog (List.Mem.head [])
            case right =>
              unfold target auditIds accountIds
              simp [List.map_append, hids]

/-- Tables participating in the trigger graph. -/
inductive TableName where
  | accounts
  | auditLog
  | mirrors
  | tableA
  | tableB
  deriving Repr, BEq, DecidableEq

structure TriggerEdge where
  source : TableName
  target : TableName
  deriving Repr, BEq, DecidableEq

structure TriggerGraph where
  edges : List TriggerEdge
  deriving Repr, BEq, DecidableEq

def TriggerGraph.hasEdge (g : TriggerGraph) (source target : TableName) : Bool :=
  g.edges.any (fun e => e.source == source && e.target == target)

def TriggerGraph.acyclicCascade (g : TriggerGraph) : Bool :=
  (!(g.hasEdge TableName.accounts TableName.accounts)) &&
  (!(g.hasEdge TableName.mirrors TableName.mirrors)) &&
  (!(g.hasEdge TableName.mirrors TableName.accounts)) &&
  (!(g.hasEdge TableName.auditLog TableName.accounts)) &&
  (!(g.hasEdge TableName.auditLog TableName.mirrors))

def accountsToMirrorsGraph : TriggerGraph :=
  { edges := [{ source := TableName.accounts, target := TableName.mirrors }] }

def cascadeDepth : Nat := accountsToMirrorsGraph.edges.length

theorem accounts_to_mirrors_graph_is_acyclic :
    accountsToMirrorsGraph.acyclicCascade = true := by
  decide

inductive CascadeOutcome where
  | halted (state : DbState) (steps : Nat)
  | exhausted (state : DbState) (steps : Nat)
  deriving Repr, BEq, DecidableEq

def applyCascadeEdge
    (id : Nat) (balance : Int) (s : DbState) (edge : TriggerEdge) : DbState :=
  match edge.target with
  | TableName.mirrors =>
      { s with mirrors := syncMirror id balance s.mirrors }
  | _ => s

def runBoundedCascade
    (fuel : Nat) (id : Nat) (balance : Int) (s : DbState) : CascadeOutcome :=
  match fuel with
  | 0 => CascadeOutcome.exhausted s 0
  | _ + 1 =>
      match accountsToMirrorsGraph.edges with
      | [] => CascadeOutcome.halted s 0
      | edge :: _ =>
          CascadeOutcome.halted (applyCascadeEdge id balance s edge) 1

/-- Theorem 3: the acyclic accounts -> mirrors cascade always halts within
depth 1 and synchronizes the mirror balance. -/
theorem bounded_cascade_trigger_terminates
    (fuel : Nat) (hfuel : fuel >= cascadeDepth)
    (id : Nat) (balance : Int) (s : DbState) :
    accountsToMirrorsGraph.acyclicCascade = true /\
    match runBoundedCascade fuel id balance s with
    | CascadeOutcome.halted s' steps =>
        steps <= cascadeDepth /\
        List.Mem (Mirror.mk id balance) s'.mirrors
    | CascadeOutcome.exhausted _ _ => False := by
  constructor
  case left =>
    exact accounts_to_mirrors_graph_is_acyclic
  case right =>
    have hd : cascadeDepth = 1 := by decide
    have hfuel1 : fuel >= 1 := by
      rw [hd] at hfuel
      exact hfuel
    cases fuel with
    | zero => omega
    | succ n =>
        unfold runBoundedCascade
        simp [accountsToMirrorsGraph, applyCascadeEdge, syncMirror, hd]
        exact List.Mem.head _

/-- Nodes of the two-node cyclic trigger graph. -/
inductive CycleNode where
  | tableA
  | tableB
  deriving Repr, BEq, DecidableEq

def cycleNext : CycleNode -> CycleNode
  | CycleNode.tableA => CycleNode.tableB
  | CycleNode.tableB => CycleNode.tableA

theorem cycleNext_ne_self (n : CycleNode) :
    Not (cycleNext n = n) := by
  cases n <;> decide

structure CycleState where
  node : CycleNode
  pending : Bool
  stackDepth : Nat
  deriving Repr, BEq, DecidableEq

def cycleStep (s : CycleState) : CycleState :=
  { node := cycleNext s.node,
    pending := true,
    stackDepth := s.stackDepth + 1 }

theorem cycleStep_ne_self (s : CycleState) :
    Not (cycleStep s = s) := by
  intro h
  have hnode : cycleNext s.node = s.node := by
    have h' := congrArg CycleState.node h
    simpa [cycleStep] using h'
  exact cycleNext_ne_self s.node hnode

def cycleInitialState : CycleState :=
  { node := CycleNode.tableA, pending := true, stackDepth := 0 }

def cycleRun : Nat -> CycleState -> CycleState
  | 0, s => s
  | n + 1, s => cycleRun n (cycleStep s)

theorem cycleRun_pending_and_depth (k : Nat) (s : CycleState)
    (hp : s.pending = true) :
    (cycleRun k s).pending = true /\
    (cycleRun k s).stackDepth = s.stackDepth + k := by
  induction k generalizing s with
  | zero =>
      simp [cycleRun, hp]
  | succ k ih =>
      have h := ih (cycleStep s) rfl
      constructor
      case left =>
        rw [show cycleRun (k + 1) s = cycleRun k (cycleStep s) from rfl]
        exact h.1
      case right =>
        rw [show cycleRun (k + 1) s = cycleRun k (cycleStep s) from rfl]
        rw [h.2]
        simp only [cycleStep]
        omega

/-- Theorem 4: the 2-node cyclic trigger graph A -> B -> A never terminates for
any finite step fuel k; after k steps it is still pending with stack depth k. -/
theorem cyclic_trigger_graph_nontermination_witness :
    forall k : Nat,
      (cycleRun k cycleInitialState).pending = true /\
      (cycleRun k cycleInitialState).stackDepth = k /\
      Not (cycleStep (cycleRun k cycleInitialState) =
        cycleRun k cycleInitialState) := by
  intro k
  have h := cycleRun_pending_and_depth k cycleInitialState rfl
  have hdepth : (cycleRun k cycleInitialState).stackDepth = k := by
    have h2 := h.2
    simp [cycleInitialState] at h2
    exact h2
  exact And.intro h.1
    (And.intro hdepth (cycleStep_ne_self (cycleRun k cycleInitialState)))

/-- Model descriptor carrying the fail-closed flag for unmodeled extensions. -/
structure TriggerModel where
  hasUnmodeledUdfOrExtension : Bool
  deriving Repr, BEq, DecidableEq

def unmodeledTriggerModel : TriggerModel :=
  { hasUnmodeledUdfOrExtension := true }

def verifyTriggerModel (m : TriggerModel) : Option String :=
  if m.hasUnmodeledUdfOrExtension then
    none
  else
    some "bounded_sql_trigger_model_verified"

/-- Theorem 6: any model with an unmodeled SQL UDF or virtual-table extension
fails closed and returns no verdict. -/
theorem unmodeled_sql_extension_or_udf_fails_closed :
    verifyTriggerModel unmodeledTriggerModel = none /\
    (forall m : TriggerModel,
      m.hasUnmodeledUdfOrExtension = true -> verifyTriggerModel m = none) := by
  constructor
  case left =>
    simp [verifyTriggerModel, unmodeledTriggerModel]
  case right =>
    intro m h
    unfold verifyTriggerModel
    simp [h]

end OpenSqlTriggers
