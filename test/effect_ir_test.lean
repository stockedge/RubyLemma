import LeanRuby.Effect.IR
import LeanRuby.Effect.Transaction
import LeanRuby.Effect.TransactionalHandler
import Rails.EffectBridge

open LeanRuby.Effect

def modelHandler : Handler Nat := fun {result} request store =>
  match request with
  | .databaseRead _ => .success (some (toString store)) store
  | .databaseExecute _ => .success () (store + 1)
  | .beginTransaction => .success () store
  | .commitTransaction => .success () store
  | .rollbackTransaction => .success () store
  | .httpGet url => .success url store
  | .readClock => .success store store
  | .enqueueJob _ => .success () store

def approvalProgram : Program (Option String) := do
  let balance ← Program.perform (.databaseRead "employee.balance") Program.pure
  Program.perform .beginTransaction fun _ => do
    Program.perform (.databaseExecute "UPDATE employees") fun _ => do
      Program.perform .commitTransaction fun _ => Program.pure balance

def expectedTrace : List Event :=
  [ ⟨.read, "db.read:employee.balance"⟩
  , ⟨.begin, "transaction.begin"⟩
  , ⟨.write, "db.execute:UPDATE employees"⟩
  , ⟨.commit, "transaction.commit"⟩
  ]

#eval match run modelHandler 8 approvalProgram ⟨5, []⟩ with
  | .returned (some balance) state =>
      balance == "5" && state.store == 6 && state.trace == expectedTrace &&
        transactionSafe false state.trace
  | _ => false

def failingHandler : Handler Nat := fun {result} request store =>
  match request with
  | .databaseRead _ => .success (some (toString store)) store
  | .databaseExecute _ => .failure "database unavailable" (store + 1)
  | .beginTransaction => .success () store
  | .commitTransaction => .success () store
  | .rollbackTransaction => .success () store
  | .httpGet url => .success url store
  | .readClock => .success store store
  | .enqueueJob _ => .success () store

def failureProgram : Program Unit :=
  Program.perform (.databaseExecute "UPDATE employees") fun _ => Program.pure ()

#eval match run failingHandler 2 failureProgram ⟨5, []⟩ with
  | .raised message state =>
      message == "database unavailable" && state.store == 6 &&
        state.trace == ([{ kind := .write, label := "db.execute:UPDATE employees" }] : List Event)
  | _ => false

#eval match run modelHandler 0
    (Program.perform (.databaseRead "employee.balance") fun _ => Program.pure ()) ⟨5, []⟩ with
  | .outOfFuel state => state.store == 5 && state.trace.isEmpty
  | _ => false

theorem arithmetic_effect_example_is_safe :
    transactionSafe false expectedTrace = true := by decide

/- The ordered event kinds emitted by the Rails forced-failure integration test.
   Reads inside the transaction are observational; all three writes precede rollback. -/
def railsObservedRollbackCommands : List (TransactionCommand Nat) :=
  [.begin, .read, .read, .write 7, .write 11, .write 13, .rollback]

theorem rails_observed_rollback_trace_is_well_formed :
    transactionSafe false
      (railsObservedRollbackCommands.map TransactionCommand.event) = true := by
  decide

theorem rails_observed_rollback_trace_restores_store (initial : Nat) :
    runTransactionCommands (.outside initial) railsObservedRollbackCommands =
      some (.outside initial) :=
  transaction_rollback_restores_snapshot initial [7, 11, 13]

def stagedRollbackCommands : List (TransactionCommand Nat) :=
  [.begin, .read, .write 7, .write 11, .rollback]

#eval match runTransactionCommands (.outside 5) stagedRollbackCommands with
  | some (.outside value) => value == 5
  | _ => false

#eval transactionSafe false (stagedRollbackCommands.map TransactionCommand.event)

#eval match runTransactionCommands (.outside 5)
    ([.begin, .write 7, .write 11, .commit] : List (TransactionCommand Nat)) with
  | some (.outside value) => value == 11
  | _ => false

#eval runTransactionCommands (.outside 5)
    ([.write 7] : List (TransactionCommand Nat)) == none

open LeanRuby.CoreToRuby

def importedPureExample : Prog :=
  { adts := []
    decls := [⟨"Add.add", [⟨"a", .int⟩, ⟨"b", .int⟩], .int,
      .prim .intAdd [.var "a", .var "b"]⟩] }

def liftedAdd : Program Val :=
  .coreCall importedPureExample 8 "Add.add" [.lit (.int 19), .lit (.int 23)] Program.pure

#eval match run modelHandler 1 liftedAdd ⟨5, []⟩ with
  | .returned (.int 42) state => state.store == 5 && state.trace.isEmpty
  | _ => false

def importedThenEffect : Program Val := do
  let result ← liftedAdd
  Program.perform .beginTransaction fun _ => do
    Program.perform (.databaseExecute "INSERT INTO calculations") fun _ => do
      Program.perform .commitTransaction fun _ => Program.pure result

#eval match run modelHandler 4 importedThenEffect ⟨5, []⟩ with
  | .returned (.int 42) state =>
      state.store == 6 && transactionSafe false state.trace &&
        state.trace.map Event.kind ==
          ([EventClass.begin, EventClass.write, EventClass.commit] : List EventClass)
  | _ => false

#eval match run modelHandler 0 liftedAdd ⟨5, []⟩ with
  | .outOfFuel state => state.store == 5 && state.trace.isEmpty
  | _ => false

def failingImportedCall : Program Val :=
  .coreCall importedPureExample 8 "Missing.method" [] Program.pure

#eval match run modelHandler 1 failingImportedCall ⟨5, []⟩ with
  | .raised message state =>
      message == "unknown function: Missing.method" && state.store == 5 && state.trace.isEmpty
  | _ => false

def natIncrementAdapter : TransactionalAdapter Nat where
  read key state := if key == "balance" then some (toString state) else none
  exec stmt state :=
    match stmt with
    | "inc" => .ok (state + 1)
    | "dbl" => .ok (state * 2)
    | _ => .error s!"unknown stmt: {stmt}"

#eval match run (strictTransactionHandler natIncrementAdapter) 8
    (Program.perform .beginTransaction fun _ =>
      Program.perform (.databaseExecute "inc") fun _ =>
        Program.perform (.databaseExecute "dbl") fun _ =>
          Program.perform .commitTransaction fun _ => Program.pure ())
    ⟨.outside 5, []⟩ with
  | .returned () ⟨.outside finalStore, tr⟩ =>
      finalStore == 12 && transactionSafe false tr
  | _ => false

#eval match run (strictTransactionHandler natIncrementAdapter) 8
    (rollbackAndRaiseProgram (α := Unit) ["inc", "dbl"] "forced abort")
    ⟨.outside 5, []⟩ with
  | .raised msg ⟨.outside finalStore, tr⟩ =>
      msg == "forced abort" && finalStore == 5 && transactionSafe false tr
  | _ => false

#eval match run (strictTransactionHandler natIncrementAdapter) 4
    (Program.perform (.databaseExecute "inc") fun _ => Program.pure ())
    ⟨.outside 5, []⟩ with
  | .raised msg ⟨.outside 5, _⟩ => msg == "database write outside transaction"
  | _ => false

#eval match run (strictTransactionHandler natIncrementAdapter) 4
    (Program.perform (.httpGet "https://example.invalid") fun _ => Program.pure ())
    ⟨.outside 5, []⟩ with
  | .raised msg ⟨.outside 5, _⟩ => msg == "unmodeled external effect: http.get:https://example.invalid"
  | _ => false

#eval match run (strictTransactionHandler natIncrementAdapter) 4
    (Program.perform .readClock fun _ => Program.pure ())
    ⟨.outside 5, []⟩ with
  | .raised msg ⟨.outside 5, _⟩ => msg == "unmodeled external effect: clock.read"
  | _ => false

#eval match run (strictTransactionHandler natIncrementAdapter) 4
    (Program.perform (.enqueueJob "MailJob") fun _ => Program.pure ())
    ⟨.outside 5, []⟩ with
  | .raised msg ⟨.outside 5, _⟩ => msg == "unmodeled external effect: job.enqueue:MailJob"
  | _ => false

#eval match run (strictTransactionHandler (Rails.EffectBridge.railsCreateAdapter 10 3 42 "k1")) 16
    (Rails.EffectBridge.railsCreateEffectProgram 10 4 3 false)
    ⟨.outside { usedDays := 4, requests := [], approvedRequestIds := [] }, []⟩ with
  | .returned (201, 4) ⟨.outside w, tr⟩ =>
      w.requests.length == 1 && transactionSafe false tr &&
        tr.filterMap Rails.EffectBridge.railsEventLabel ==
          ["employee_read", "transaction_begin", "employee_read", "request_read",
           "request_insert", "audit_insert", "transaction_commit"]
  | _ => false

#check @run_strictTransactionHandler_returned_safe
#check @run_rollbackAndRaiseProgram_restores_snapshot
#check @Rails.EffectBridge.railsCreateEffectProgram_refines_concreteSystem
#check @Rails.EffectBridge.railsApproveEffectProgram_refines_concreteSystem
#check @Rails.EffectBridge.railsAbortRollback_restores_world_and_stutters
#check @Rails.EffectBridge.rails_effect_external_boundary_isolated
