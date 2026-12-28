import Std

/-!
W178: Capability 7 - Rails and ActiveRecord replay.

This module formalizes a closed-world ActiveRecord save/update/transaction
lifecycle: before_validation normalization, validation, before_save,
DB UNIQUE constraint checking, optimistic locking via lock_version CAS,
after_commit, after_rollback, and fail-closed handling of unmodeled raw SQL
or database triggers.

All syntax and proofs in this file are pure ASCII.
-/

namespace CapRailsReplay

inductive Callback where
  | beforeValidation
  | beforeSave
  | afterCommit
  | afterRollback
  deriving Repr, BEq, DecidableEq

inductive Outcome where
  | committed
  | invalid
  | staleObjectError
  | recordNotUnique
  | rolledBack
  deriving Repr, BEq, DecidableEq

structure Row where
  id : Nat
  key : String
  value : String
  lockVersion : Nat
  saveStamp : Nat
  deriving Repr, BEq, DecidableEq

structure DbState where
  rows : List Row
  deriving Repr, BEq, DecidableEq

structure SaveOp where
  id : Nat
  rawKey : String
  value : String
  expectedLockVersion : Nat
  isInsert : Bool
  deriving Repr, BEq, DecidableEq

structure Config where
  normalize : String -> String
  validate : String -> Bool
  hasUnmodeledRawSql : Bool
  hasUnmodeledTrigger : Bool

structure SaveResult where
  outcome : Outcome
  callbacks : List Callback
  db : DbState
  persisted : Option Row
  deriving Repr, BEq, DecidableEq

def normalizeRow (normalize : String -> String) (row : Row) : Row :=
  { row with key := normalize row.key }

/-- before_save always advances the observable save stamp exactly once. -/
def beforeSave (row : Row) : Row :=
  { row with saveStamp := row.saveStamp + 1 }

def isCommitted : Outcome -> Bool
  | .committed => true
  | _ => false

def rollbackCallbacks : List Callback -> List Callback
  | [] => [Callback.afterRollback]
  | Callback.afterCommit :: rest => rollbackCallbacks rest
  | cb :: rest => cb :: rollbackCallbacks rest

def callbackIn (target : Callback) : List Callback -> Bool
  | [] => false
  | cb :: rest =>
      match cb, target with
      | .beforeValidation, .beforeValidation => true
      | .beforeSave, .beforeSave => true
      | .afterCommit, .afterCommit => true
      | .afterRollback, .afterRollback => true
      | _, _ => callbackIn target rest

def findById (id : Nat) : List Row -> Option Row
  | [] => none
  | row :: rest => if row.id = id then some row else findById id rest

def replaceById (id : Nat) (replacement : Row) : List Row -> List Row
  | [] => []
  | row :: rest =>
      if row.id = id then replacement :: rest
      else row :: replaceById id replacement rest

def keyExists (key : String) (rows : List Row) : Bool :=
  rows.any (fun row => row.key == key)

def keyExistsExcluding (selfId : Nat) (key : String) (rows : List Row) : Bool :=
  rows.any (fun row => row.key == key && row.id != selfId)

/-- Uniqueness invariant over all rows in the logical database. -/
def UniqueKeys (rows : List Row) : Prop :=
  forall a : Row, List.Mem a rows -> forall b : Row, List.Mem b rows ->
    a.key = b.key -> a.id = b.id

def runSave (cfg : Config) (db : DbState) (op : SaveOp) : Option SaveResult :=
  if cfg.hasUnmodeledRawSql || cfg.hasUnmodeledTrigger then
    none
  else
    let normalized : Row :=
      normalizeRow cfg.normalize
        { id := op.id, key := op.rawKey, value := op.value,
          lockVersion := op.expectedLockVersion, saveStamp := 0 }
    if cfg.validate normalized.key then
      let staged := beforeSave normalized
      if op.isInsert then
        if keyExists normalized.key db.rows then
          some { outcome := .recordNotUnique,
                 callbacks := [.beforeValidation, .beforeSave],
                 db := db, persisted := none }
        else
          let stored := { staged with lockVersion := 0 }
          some { outcome := .committed,
                 callbacks := [.beforeValidation, .beforeSave, .afterCommit],
                 db := { rows := db.rows ++ [stored] },
                 persisted := some stored }
      else
        match findById op.id db.rows with
        | none => none
        | some existing =>
            if existing.lockVersion = op.expectedLockVersion then
              if keyExistsExcluding op.id normalized.key db.rows then
                some { outcome := .recordNotUnique,
                       callbacks := [.beforeValidation, .beforeSave],
                       db := db, persisted := none }
              else
                let stagedUpdate :=
                  beforeSave { normalized with saveStamp := existing.saveStamp }
                let stored :=
                  { stagedUpdate with lockVersion := existing.lockVersion + 1 }
                let nextRows := replaceById op.id stored db.rows
                some { outcome := .committed,
                       callbacks := [.beforeValidation, .beforeSave, .afterCommit],
                       db := { rows := nextRows },
                       persisted := some stored }
            else
              some { outcome := .staleObjectError,
                     callbacks := [.beforeValidation, .beforeSave],
                     db := db, persisted := none }
    else
      some { outcome := .invalid,
             callbacks := [.beforeValidation],
             db := db, persisted := none }

def runTransaction (cfg : Config) (db : DbState) (op : SaveOp)
    (raiseRollback : Bool) : Option SaveResult :=
  if cfg.hasUnmodeledRawSql || cfg.hasUnmodeledTrigger then
    none
  else
    match runSave cfg db op with
    | none => none
    | some result =>
        if raiseRollback && isCommitted result.outcome then
          some {
            outcome := .rolledBack,
            callbacks := rollbackCallbacks result.callbacks,
            db := db,
            persisted := none
          }
        else
          some result

theorem findById_replaceById (id : Nat) (replacement : Row)
    (hrep : replacement.id = id) :
    forall rows : List Row, Not (findById id rows = none) ->
      findById id (replaceById id replacement rows) = some replacement
  | [], h => False.elim (h rfl)
  | row :: rest, h => by
      by_cases hid : row.id = id
      case pos =>
        simp [replaceById, findById, hid, hrep]
      case neg =>
        have hrest : Not (findById id rest = none) := by
          intro hnone
          apply h
          simp [findById, hid, hnone]
        have ih := findById_replaceById id replacement hrep rest hrest
        simp [replaceById, findById, hid, ih]

/-- 1. A valid committed save fires callbacks in exact order
       [before_validation, before_save, after_commit] and persists the
       normalized row. -/
theorem callback_pipeline_order_sound
    (cfg : Config) (db : DbState) (op : SaveOp)
    (hraw : cfg.hasUnmodeledRawSql = false)
    (htrig : cfg.hasUnmodeledTrigger = false)
    (hvalid : cfg.validate (cfg.normalize op.rawKey) = true)
    (hinsert : op.isInsert = true)
    (hnotdup : keyExists (cfg.normalize op.rawKey) db.rows = false) :
    Exists (fun res : SaveResult =>
      runSave cfg db op = some res /\
      res.outcome = .committed /\
      res.callbacks = [Callback.beforeValidation, Callback.beforeSave,
        Callback.afterCommit] /\
      Exists (fun stored : Row =>
        res.persisted = some stored /\
        stored.key = cfg.normalize op.rawKey /\
        stored.lockVersion = 0 /\
        stored.saveStamp = 1 /\
        res.db.rows = db.rows ++ [stored])) := by
  let stored : Row :=
    { id := op.id, key := cfg.normalize op.rawKey, value := op.value,
      lockVersion := 0, saveStamp := 1 }
  let res : SaveResult :=
    { outcome := .committed,
      callbacks := [Callback.beforeValidation, Callback.beforeSave,
        Callback.afterCommit],
      db := { rows := db.rows ++ [stored] },
      persisted := some stored }
  have hrun : runSave cfg db op = some res := by
    simp [runSave, normalizeRow, beforeSave, stored, res,
      hraw, htrig, hvalid, hinsert, hnotdup]
  exact Exists.intro res (And.intro hrun (And.intro rfl (And.intro rfl
    (Exists.intro stored (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl rfl))))))))

/-- 2. If validation fails after before_validation, neither before_save nor
       after_commit runs and the database state is unchanged. -/
theorem validation_failure_aborts_before_save_and_commit
    (cfg : Config) (db : DbState) (op : SaveOp)
    (hraw : cfg.hasUnmodeledRawSql = false)
    (htrig : cfg.hasUnmodeledTrigger = false)
    (hinvalid : cfg.validate (cfg.normalize op.rawKey) = false) :
    Exists (fun res : SaveResult =>
      runSave cfg db op = some res /\
      res.outcome = .invalid /\
      res.db = db /\
      res.persisted = none /\
      res.callbacks = [Callback.beforeValidation] /\
      callbackIn Callback.beforeSave res.callbacks = false /\
      callbackIn Callback.afterCommit res.callbacks = false) := by
  let res : SaveResult :=
    { outcome := .invalid,
      callbacks := [Callback.beforeValidation],
      db := db,
      persisted := none }
  have hrun : runSave cfg db op = some res := by
    simp [runSave, normalizeRow, res, hraw, htrig, hinvalid]
  exact Exists.intro res (And.intro hrun (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))

/-- 3. If two concurrent writers read lock_version = v, the first succeeds and
       bumps lock_version to v + 1, and the second writer with stale v is
       rejected (staleObjectError) leaving the first write intact. -/
theorem optimistic_lock_prevents_lost_update
    (cfg : Config) (db : DbState) (op1 op2 : SaveOp)
    (existing : Row) (v : Nat)
    (hraw : cfg.hasUnmodeledRawSql = false)
    (htrig : cfg.hasUnmodeledTrigger = false)
    (hinsert1 : op1.isInsert = false)
    (hinsert2 : op2.isInsert = false)
    (hvalid1 : cfg.validate (cfg.normalize op1.rawKey) = true)
    (hvalid2 : cfg.validate (cfg.normalize op2.rawKey) = true)
    (hdup1 : keyExistsExcluding op1.id (cfg.normalize op1.rawKey) db.rows = false)
    (hread1 : findById op1.id db.rows = some existing)
    (_hread2 : findById op2.id db.rows = some existing)
    (hid12 : op2.id = op1.id)
    (hlock : existing.lockVersion = v)
    (hexp1 : op1.expectedLockVersion = v)
    (hexp2 : op2.expectedLockVersion = v) :
    Exists (fun res1 : SaveResult => Exists (fun res2 : SaveResult =>
      Exists (fun stored : Row =>
        runSave cfg db op1 = some res1 /\
        res1.outcome = .committed /\
        res1.persisted = some stored /\
        stored.key = cfg.normalize op1.rawKey /\
        stored.lockVersion = v + 1 /\
        stored.saveStamp = existing.saveStamp + 1 /\
        res1.db.rows = replaceById op1.id stored db.rows /\
        runSave cfg res1.db op2 = some res2 /\
        res2.outcome = .staleObjectError /\
        res2.db = res1.db /\
        res2.persisted = none /\
        findById op1.id res2.db.rows = some stored))) := by
  let stored : Row :=
    { id := op1.id, key := cfg.normalize op1.rawKey, value := op1.value,
      lockVersion := v + 1, saveStamp := existing.saveStamp + 1 }
  let res1 : SaveResult :=
    { outcome := .committed,
      callbacks := [Callback.beforeValidation, Callback.beforeSave,
        Callback.afterCommit],
      db := { rows := replaceById op1.id stored db.rows },
      persisted := some stored }
  let res2 : SaveResult :=
    { outcome := .staleObjectError,
      callbacks := [Callback.beforeValidation, Callback.beforeSave],
      db := res1.db,
      persisted := none }
  have hrun1 : runSave cfg db op1 = some res1 := by
    simp [runSave, normalizeRow, beforeSave, stored, res1,
      hraw, htrig, hvalid1, hinsert1, hread1, hlock, hexp1, hdup1]
  have hfind : findById op2.id res1.db.rows = some stored := by
    rw [hid12]
    exact findById_replaceById op1.id stored rfl db.rows (by rw [hread1]; simp)
  have hrun2 : runSave cfg res1.db op2 = some res2 := by
    simp [runSave, normalizeRow, stored, res1, res2,
      hraw, htrig, hvalid2, hinsert2, hfind, hexp2]
  have hfindStored : findById op1.id res2.db.rows = some stored := by
    exact findById_replaceById op1.id stored rfl db.rows (by rw [hread1]; simp)
  refine Exists.intro res1 ?_
  refine Exists.intro res2 ?_
  refine Exists.intro stored ?_
  refine And.intro hrun1 ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro hrun2 ?_
  refine And.intro rfl ?_
  refine And.intro rfl ?_
  refine And.intro rfl hfindStored

/-- 4. Attempting to insert a duplicate key fails with recordNotUnique and
       preserves uniqueness across all DB rows. -/
theorem db_unique_constraint_enforces_invariant
    (cfg : Config) (db : DbState) (op : SaveOp)
    (hraw : cfg.hasUnmodeledRawSql = false)
    (htrig : cfg.hasUnmodeledTrigger = false)
    (hvalid : cfg.validate (cfg.normalize op.rawKey) = true)
    (hinsert : op.isInsert = true)
    (hdup : keyExists (cfg.normalize op.rawKey) db.rows = true)
    (huniq : UniqueKeys db.rows) :
    Exists (fun res : SaveResult =>
      runSave cfg db op = some res /\
      res.outcome = .recordNotUnique /\
      res.db = db /\
      res.persisted = none /\
      UniqueKeys res.db.rows /\
      callbackIn Callback.afterCommit res.callbacks = false) := by
  let res : SaveResult :=
    { outcome := .recordNotUnique,
      callbacks := [Callback.beforeValidation, Callback.beforeSave],
      db := db,
      persisted := none }
  have hrun : runSave cfg db op = some res := by
    simp [runSave, normalizeRow, res, hraw, htrig, hvalid, hinsert, hdup]
  exact Exists.intro res (And.intro hrun (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro huniq (by simp [res, callbackIn]))))))

/-- 5. When an outer transaction raises ActiveRecord::Rollback, DB state is
       restored, after_rollback fires, and after_commit does NOT fire. -/
theorem after_rollback_suppresses_after_commit
    (cfg : Config) (db : DbState) (op : SaveOp)
    (hraw : cfg.hasUnmodeledRawSql = false)
    (htrig : cfg.hasUnmodeledTrigger = false)
    (hvalid : cfg.validate (cfg.normalize op.rawKey) = true)
    (hinsert : op.isInsert = true)
    (hnotdup : keyExists (cfg.normalize op.rawKey) db.rows = false) :
    Exists (fun res : SaveResult =>
      runTransaction cfg db op true = some res /\
      res.outcome = .rolledBack /\
      res.db = db /\
      res.persisted = none /\
      res.callbacks = [Callback.beforeValidation, Callback.beforeSave,
        Callback.afterRollback] /\
      callbackIn Callback.afterCommit res.callbacks = false) := by
  let stored : Row :=
    { id := op.id, key := cfg.normalize op.rawKey, value := op.value,
      lockVersion := 0, saveStamp := 1 }
  let inner : SaveResult :=
    { outcome := .committed,
      callbacks := [Callback.beforeValidation, Callback.beforeSave,
        Callback.afterCommit],
      db := { rows := db.rows ++ [stored] },
      persisted := some stored }
  let res : SaveResult :=
    { outcome := .rolledBack,
      callbacks := [Callback.beforeValidation, Callback.beforeSave,
        Callback.afterRollback],
      db := db,
      persisted := none }
  have hsave : runSave cfg db op = some inner := by
    simp [runSave, normalizeRow, beforeSave, stored, inner,
      hraw, htrig, hvalid, hinsert, hnotdup]
  have htx : runTransaction cfg db op true = some res := by
    simp [runTransaction, hraw, htrig, hsave, inner, res, isCommitted,
      rollbackCallbacks]
  exact Exists.intro res (And.intro htx (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (by simp [res, callbackIn]))))))

/-- 6. Any unmodeled raw SQL or database trigger makes replay fail closed. -/
theorem unmodeled_raw_sql_or_trigger_fails_closed
    (cfg : Config) (db : DbState) (op : SaveOp)
    (hraw : cfg.hasUnmodeledRawSql = true) :
    runSave cfg db op = none /\ runTransaction cfg db op true = none := by
  simp [runSave, runTransaction, hraw]

theorem unmodeled_trigger_fails_closed
    (cfg : Config) (db : DbState) (op : SaveOp)
    (htrig : cfg.hasUnmodeledTrigger = true) :
    runSave cfg db op = none /\ runTransaction cfg db op true = none := by
  simp [runSave, runTransaction, htrig]

end CapRailsReplay
