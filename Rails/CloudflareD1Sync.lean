import Std

/-!
W201: Formal model of Cloudflare D1 edge SQLite semantics.

The module models:
* atomic D1.batch execution with full rollback to the pre-batch state,
* a BEFORE INSERT guard trigger rejecting negative amounts,
* idempotent inbox deduplication through a UNIQUE event key,
* bounded acyclic WITH RECURSIVE hierarchy queries over finite edge tables,
* a concrete unbatched non-atomic write counterexample,
* fail-closed unknown verdicts for unbounded edge partitions and read-replica
  eventual consistency without a session bookmark.

All syntax in this file is pure ASCII.
-/

namespace CloudflareD1Sync

structure D1Order where
  id : Nat
  amount : Int
  deriving Repr, BEq, DecidableEq

structure D1InboxEntry where
  eventId : Nat
  delta : Int
  deriving Repr, BEq, DecidableEq

structure D1Db where
  orders : List D1Order
  inbox : List D1InboxEntry
  balance : Int
  deriving Repr, BEq, DecidableEq

def D1Db.empty : D1Db :=
  { orders := [], inbox := [], balance := 0 }

inductive D1Stmt where
  | insertOrder (id : Nat) (amount : Int)
  | applyEvent (eventId : Nat) (delta : Int)
  deriving Repr, BEq, DecidableEq

inductive StmtOutcome where
  | committed (db : D1Db)
  | aborted (db : D1Db)
  deriving Repr, BEq, DecidableEq

inductive BatchOutcome where
  | committed (db : D1Db)
  | rolledBack (db : D1Db)
  deriving Repr, BEq, DecidableEq

/-- BEFORE INSERT trigger guard on `d1_orders.amount`. -/
def beforeInsertGuard (amount : Int) : Bool :=
  decide (amount >= 0)

/-- Execute one D1 SQL statement; `none` means the statement failed. -/
def execStmtOpt : D1Stmt -> D1Db -> Option D1Db
  | D1Stmt.insertOrder id amount, db =>
      if beforeInsertGuard amount then
        some
          { db with
            orders := db.orders ++ [{ id := id, amount := amount }]
            balance := db.balance + amount }
      else
        none
  | D1Stmt.applyEvent eventId delta, db =>
      if db.inbox.any (fun entry => entry.eventId == eventId) then
        some db
      else
        some
          { db with
            inbox := db.inbox ++ [{ eventId := eventId, delta := delta }]
            balance := db.balance + delta }

/-- Single-statement execution with explicit abort rollback state. -/
def execStmt (stmt : D1Stmt) (db : D1Db) : StmtOutcome :=
  match execStmtOpt stmt db with
  | some db1 => StmtOutcome.committed db1
  | none => StmtOutcome.aborted db

def d1Invariant (db : D1Db) : Prop :=
  (forall order : D1Order, List.Mem order db.orders -> order.amount >= 0) /\
  db.balance >= 0

theorem insertOrder_preserves_invariant
    (db : D1Db) (id : Nat) (amount : Int)
    (hinv : d1Invariant db) (hnonneg : amount >= 0) :
    d1Invariant
      { db with
        orders := db.orders ++ [{ id := id, amount := amount }]
        balance := db.balance + amount } := by
  constructor
  case left =>
    intro order hmem
    change List.Mem order (db.orders ++ [{ id := id, amount := amount }]) at hmem
    have hmem' := (List.mem_append (a := order) (s := db.orders)
      (t := [{ id := id, amount := amount }])).mp hmem
    cases hmem' with
    | inl hprev => exact hinv.1 order hprev
    | inr hnew =>
        have heq : order = { id := id, amount := amount } :=
          (List.mem_singleton).mp hnew
        rw [heq]
        exact hnonneg
  case right =>
    have hbal := hinv.2
    dsimp
    omega

/-- Theorem 1: any failing D1.batch rolls back the entire database to db0. -/
def runBatchFrom : List D1Stmt -> D1Db -> Option D1Db
  | [], db => some db
  | stmt :: rest, db =>
      match execStmtOpt stmt db with
      | none => none
      | some db1 => runBatchFrom rest db1

def execBatch (stmts : List D1Stmt) (db0 : D1Db) : BatchOutcome :=
  match runBatchFrom stmts db0 with
  | some db1 => BatchOutcome.committed db1
  | none => BatchOutcome.rolledBack db0

theorem d1_batch_atomic_all_or_nothing
    (stmts : List D1Stmt) (db0 : D1Db)
    (hfail : runBatchFrom stmts db0 = none) :
    execBatch stmts db0 = BatchOutcome.rolledBack db0 := by
  simp [execBatch, hfail]

/-- Theorem 2: a negative amount is aborted by the BEFORE INSERT trigger. -/
theorem d1_before_insert_trigger_blocks_negative_amount
    (db : D1Db) (id : Nat) (amount : Int)
    (hneg : amount < 0) (hinv : d1Invariant db) :
    execStmt (D1Stmt.insertOrder id amount) db = StmtOutcome.aborted db /\
    d1Invariant db := by
  have hnot : Not (amount >= 0) := by omega
  have hguard : beforeInsertGuard amount = false := by
    simp [beforeInsertGuard, hnot]
  constructor
  case left =>
    simp [execStmt, execStmtOpt, hguard]
  case right =>
    exact hinv

/-- Theorem 3: idempotent UNIQUE inbox applies an event at most once. -/
def eventEffectCount (eventId : Nat) (db : D1Db) : Nat :=
  (db.inbox.filter (fun entry => entry.eventId == eventId)).length

def applyEventOnce (eventId : Nat) (delta : Int) (db : D1Db) : D1Db :=
  if db.inbox.any (fun entry => entry.eventId == eventId) then
    db
  else
    { db with
      inbox := db.inbox ++ [{ eventId := eventId, delta := delta }]
      balance := db.balance + delta }

def applyEventTwice (eventId : Nat) (delta : Int) (db : D1Db) : D1Db :=
  applyEventOnce eventId delta (applyEventOnce eventId delta db)

theorem applyEventOnce_idempotent
    (eventId : Nat) (delta : Int) (db : D1Db) :
    applyEventOnce eventId delta (applyEventOnce eventId delta db) =
      applyEventOnce eventId delta db := by
  unfold applyEventOnce
  by_cases hpresent : db.inbox.any (fun entry => entry.eventId == eventId) = true
  case pos =>
    simp [hpresent]
  case neg =>
    have hfalse : db.inbox.any (fun entry => entry.eventId == eventId) = false := by
      cases hb : db.inbox.any (fun entry => entry.eventId == eventId) <;> simp_all
    simp [hfalse, List.any_append]

theorem d1_idempotent_inbox_at_most_once
    (eventId : Nat) (delta : Int) (db : D1Db) :
    applyEventTwice eventId delta db = applyEventOnce eventId delta db /\
    eventEffectCount eventId (applyEventTwice eventId delta D1Db.empty) = 1 /\
    (applyEventTwice eventId delta D1Db.empty).balance = delta := by
  constructor
  case left =>
    exact applyEventOnce_idempotent eventId delta db
  case right =>
    constructor
    case left =>
      simp [eventEffectCount, applyEventTwice, applyEventOnce, D1Db.empty]
    case right =>
      simp [applyEventTwice, applyEventOnce, D1Db.empty]

/-- Theorem 4: bounded acyclic WITH RECURSIVE CTE stays in finite vertices. -/
def cteNext (edges : List (Prod Nat Nat)) (frontier : List Nat) : List Nat :=
  edges.filterMap (fun edge =>
    if frontier.any (fun node => node == edge.1) then some edge.2 else none)

def cteRun (edges : List (Prod Nat Nat)) : Nat -> List Nat -> List Nat
  | 0, frontier => frontier
  | fuel + 1, frontier => cteRun edges fuel (frontier ++ cteNext edges frontier)

def RankedAcyclic (rank : Nat -> Nat) (edges : List (Prod Nat Nat)) : Prop :=
  forall a b : Nat, List.Mem (a, b) edges -> rank a < rank b

theorem cteNext_mem
    (edges : List (Prod Nat Nat)) (frontier : List Nat) (b : Nat)
    (hmem : List.Mem b (cteNext edges frontier)) :
    exists a : Nat, List.Mem a frontier /\ List.Mem (a, b) edges := by
  unfold cteNext at hmem
  have hmem' := (List.mem_filterMap
    (f := fun edge : Prod Nat Nat =>
      if frontier.any (fun node => node == edge.1) then some edge.2 else none)
    (l := edges) (b := b)).mp hmem
  cases hmem' with
  | intro edge hedge =>
    cases hedge with
    | intro hedgeMem hedgeSome =>
      by_cases hany : frontier.any (fun node => node == edge.1) = true
      case pos =>
        have hsome : some edge.2 = some b := by
          simpa [hany] using hedgeSome
        have hb : edge.2 = b := Option.some.inj hsome
        have hnode := (List.any_eq_true).mp hany
        cases hnode with
        | intro a ha =>
          cases ha with
          | intro haFront haEq =>
            have hae : a = edge.1 := by simpa using haEq
            refine Exists.intro a ?_
            constructor
            case left => exact haFront
            case right =>
              have hpair : (a, b) = (edge.1, edge.2) := by simp [hae, hb]
              rw [hpair]
              exact hedgeMem
      case neg =>
        have hfalse : frontier.any (fun node => node == edge.1) = false := by
          cases hb : frontier.any (fun node => node == edge.1) <;> simp_all
        simp [hfalse] at hedgeSome

theorem cteRun_subset
    (vertices : List Nat) (edges : List (Prod Nat Nat))
    (hclosed : forall a b : Nat,
      List.Mem (a, b) edges -> List.Mem a vertices -> List.Mem b vertices)
    (fuel : Nat) :
    forall frontier : List Nat,
      (forall n : Nat, List.Mem n frontier -> List.Mem n vertices) ->
      forall n : Nat, List.Mem n (cteRun edges fuel frontier) ->
        List.Mem n vertices := by
  induction fuel with
  | zero =>
    intro frontier hfront n hn
    exact hfront n hn
  | succ k ih =>
    intro frontier hfront n hn
    apply ih (frontier ++ cteNext edges frontier)
    case a =>
      intro m hm
      have hm' := (List.mem_append (a := m) (s := frontier)
        (t := cteNext edges frontier)).mp hm
      cases hm' with
      | inl hmem => exact hfront m hmem
      | inr hnext =>
          cases cteNext_mem edges frontier m hnext with
          | intro a ha =>
            cases ha with
            | intro haFront haEdge =>
              exact hclosed a m haEdge (hfront a haFront)
    case a => exact hn

theorem cteRun_preserves_mem
    (edges : List (Prod Nat Nat)) (fuel : Nat) (frontier : List Nat) (n : Nat)
    (hmem : List.Mem n frontier) :
    List.Mem n (cteRun edges fuel frontier) := by
  induction fuel generalizing frontier with
  | zero => exact hmem
  | succ k ih =>
    simp only [cteRun]
    apply ih
    exact (List.mem_append (a := n) (s := frontier)
      (t := cteNext edges frontier)).mpr (Or.inl hmem)

theorem d1_recursive_cte_bounded_termination
    (vertices : List Nat) (edges : List (Prod Nat Nat)) (root : Nat) (fuel : Nat)
    (rank : Nat -> Nat)
    (hroot : List.Mem root vertices)
    (hclosed : forall a b : Nat,
      List.Mem (a, b) edges -> List.Mem a vertices -> List.Mem b vertices)
    (hAcyclic : RankedAcyclic rank edges) :
    (forall n : Nat, List.Mem n (cteRun edges fuel [root]) -> List.Mem n vertices) /\
    List.Mem root (cteRun edges fuel [root]) := by
  have _ := hAcyclic
  constructor
  case left =>
    apply cteRun_subset vertices edges hclosed fuel [root]
    intro n hn
    have heq : n = root := (List.mem_singleton).mp hn
    rw [heq]
    exact hroot
  case right =>
    apply cteRun_preserves_mem edges fuel [root] root
    exact (List.mem_singleton).mpr rfl

/-- Theorem 5: two unbatched D1 calls leave a non-atomic write on failure. -/
def execUnbatched : List D1Stmt -> D1Db -> Prod D1Db Bool
  | [], db => (db, true)
  | stmt :: rest, db =>
      match execStmtOpt stmt db with
      | none => (db, false)
      | some db1 => execUnbatched rest db1

def counterexampleInitial : D1Db := D1Db.empty

def counterexampleStatements : List D1Stmt :=
  [D1Stmt.insertOrder 1 100, D1Stmt.insertOrder 2 (-5)]

def counterexamplePartialState : D1Db :=
  { orders := [{ id := 1, amount := 100 }], inbox := [], balance := 100 }

theorem d1_non_atomic_unbatched_partial_write_counterexample :
    execUnbatched counterexampleStatements counterexampleInitial =
      (counterexamplePartialState, false) /\
    counterexamplePartialState != counterexampleInitial /\
    counterexamplePartialState.orders.length = 1 /\
    execBatch counterexampleStatements counterexampleInitial =
      BatchOutcome.rolledBack counterexampleInitial := by
  decide

/-- Theorem 6: unbounded edge partitions and replica lag remain unknown. -/
inductive D1Verdict where
  | proved
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

def classifyD1Query
    (requiresGlobalLinearizabilityWithoutBookmark : Bool)
    (hasSessionBookmark : Bool) : D1Verdict :=
  if requiresGlobalLinearizabilityWithoutBookmark then
    D1Verdict.unknown
  else if hasSessionBookmark then
    D1Verdict.proved
  else
    D1Verdict.unknown

theorem d1_edge_network_or_replica_lag_remains_unknown
    (requiresGlobalLinearizabilityWithoutBookmark : Bool)
    (hasSessionBookmark : Bool)
    (hrequires : requiresGlobalLinearizabilityWithoutBookmark = true) :
    classifyD1Query requiresGlobalLinearizabilityWithoutBookmark hasSessionBookmark =
        D1Verdict.unknown /\
    classifyD1Query requiresGlobalLinearizabilityWithoutBookmark hasSessionBookmark !=
        D1Verdict.proved := by
  have hval :
      classifyD1Query requiresGlobalLinearizabilityWithoutBookmark hasSessionBookmark =
        D1Verdict.unknown := by
    simp [classifyD1Query, hrequires]
  constructor
  case left => exact hval
  case right =>
    rw [hval]
    decide

end CloudflareD1Sync
