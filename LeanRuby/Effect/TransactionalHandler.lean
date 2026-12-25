import LeanRuby.Effect.IR
import LeanRuby.Effect.Transaction

/-!
# Transactional Handler & External Boundary Isolation for Level 2 Effect IR

Connects `LeanRuby.Effect.Program` (`run`, `Request`, `transactionSafe`) with
`LeanRuby.Effect.TransactionState` (`outside`, `inside`).

Modeled contract:
- `beginTransaction`: valid only in `.outside s`, entering `.inside s s`.
- `databaseRead`: read-only observation in both `.outside` and `.inside`.
- `databaseExecute`: valid only in `.inside snap work`, updating `work`.
- `commitTransaction`: valid only in `.inside snap work`, publishing `.outside work`.
- `rollbackTransaction`: valid only in `.inside snap work`, restoring `.outside snap`.

Unmodeled external boundaries (explicitly fail-closed):
- `httpGet`, `readClock`, `enqueueJob`: rejected without mutating database state.
- `databaseExecute` outside a transaction, nested `beginTransaction`, and
  `commitTransaction`/`rollbackTransaction` outside a transaction: rejected without
  mutating database state.
- Arbitrary Ruby exceptions inside unmodeled blocks, concurrent DB isolation
  levels, real SQL query parsing, and ActiveRecord callbacks lie outside this
  contract.
-/

namespace LeanRuby.Effect

structure TransactionalAdapter (Store : Type) where
  read : String → Store → Option String
  exec : String → Store → Except String Store

def currentVisibleStore {Store : Type} : TransactionState Store → Store
  | .outside committed => committed
  | .inside _ working => working

def strictTransactionHandler {Store : Type} (adapter : TransactionalAdapter Store) :
    Handler (TransactionState Store) := fun {α} request state =>
  match request with
  | .databaseRead query =>
      .success (adapter.read query (currentVisibleStore state)) state
  | .databaseExecute statement =>
      match state with
      | .outside committed =>
          .failure "database write outside transaction" (.outside committed)
      | .inside snapshot working =>
          match adapter.exec statement working with
          | .ok nextWorking => .success () (.inside snapshot nextWorking)
          | .error message => .failure message (.inside snapshot working)
  | .beginTransaction =>
      match state with
      | .outside committed => .success () (.inside committed committed)
      | .inside snapshot working =>
          .failure "nested beginTransaction" (.inside snapshot working)
  | .commitTransaction =>
      match state with
      | .outside committed =>
          .failure "commitTransaction outside transaction" (.outside committed)
      | .inside _ working => .success () (.outside working)
  | .rollbackTransaction =>
      match state with
      | .outside committed =>
          .failure "rollbackTransaction outside transaction" (.outside committed)
      | .inside snapshot _ => .success () (.outside snapshot)
  | .httpGet url =>
      .failure s!"unmodeled external effect: http.get:{url}" state
  | .readClock =>
      .failure "unmodeled external effect: clock.read" state
  | .enqueueJob name =>
      .failure s!"unmodeled external effect: job.enqueue:{name}" state

theorem strictTransactionHandler_rejects_write_outside {Store : Type}
    (adapter : TransactionalAdapter Store) (statement : String) (committed : Store) :
    strictTransactionHandler adapter (.databaseExecute statement) (.outside committed) =
      .failure "database write outside transaction" (.outside committed) := rfl

theorem strictTransactionHandler_rejects_nested_begin {Store : Type}
    (adapter : TransactionalAdapter Store) (snapshot working : Store) :
    strictTransactionHandler adapter .beginTransaction (.inside snapshot working) =
      .failure "nested beginTransaction" (.inside snapshot working) := rfl

theorem strictTransactionHandler_rejects_httpGet {Store : Type}
    (adapter : TransactionalAdapter Store) (url : String) (state : TransactionState Store) :
    strictTransactionHandler adapter (.httpGet url) state =
      .failure s!"unmodeled external effect: http.get:{url}" state := rfl

theorem strictTransactionHandler_rejects_readClock {Store : Type}
    (adapter : TransactionalAdapter Store) (state : TransactionState Store) :
    strictTransactionHandler adapter .readClock state =
      .failure "unmodeled external effect: clock.read" state := rfl

theorem strictTransactionHandler_rejects_enqueueJob {Store : Type}
    (adapter : TransactionalAdapter Store) (name : String) (state : TransactionState Store) :
    strictTransactionHandler adapter (.enqueueJob name) state =
      .failure s!"unmodeled external effect: job.enqueue:{name}" state := rfl

/-- Direct structural step lemma: if every prefix has a single-step transition of
`TransactionState`, `transactionSafe` is preserved modulo remaining inside/outside flag. -/
def eventTransitions (inside : Bool) (event : Event) : Option Bool :=
  match event.kind with
  | .read | .external => some inside
  | .begin => if !inside then some true else none
  | .commit | .rollback => if inside then some false else none
  | .write => if inside then some inside else none

theorem transactionSafe_append_single (initInside midInside finalInside : Bool)
    (prefixEvents : List Event) (ev : Event)
    (hPref : ∀ tail, transactionSafe midInside tail = true →
      transactionSafe initInside (prefixEvents ++ tail) = true)
    (hStep : eventTransitions midInside ev = some finalInside) :
    ∀ tail, transactionSafe finalInside tail = true →
      transactionSafe initInside ((prefixEvents ++ [ev]) ++ tail) = true := by
  intro tail hTail
  rw [List.append_assoc, List.singleton_append]
  apply hPref
  cases hKind : ev.kind <;> simp only [eventTransitions, hKind] at hStep
  · simp [transactionSafe, hKind]; cases hStep; exact hTail
  · cases midInside <;> simp at hStep
    cases hStep; simp [transactionSafe, hKind, hTail]
  · cases midInside <;> simp at hStep
    cases hStep; simp [transactionSafe, hKind, hTail]
  · cases midInside <;> simp at hStep
    cases hStep; simp [transactionSafe, hKind, hTail]
  · cases midInside <;> simp at hStep
    cases hStep; simp [transactionSafe, hKind, hTail]
  · simp [transactionSafe, hKind]; cases hStep; exact hTail

theorem strictTransactionHandler_event_transition {Store : Type}
    (adapter : TransactionalAdapter Store) {α : Type} (request : Request α)
    (state nextState : TransactionState Store) (response : α)
    (hStep : strictTransactionHandler adapter request state = .success response nextState) :
    eventTransitions (transactionStateInside state) (Request.event request) =
      some (transactionStateInside nextState) := by
  cases request <;> cases state <;>
    simp [strictTransactionHandler, eventTransitions, Request.event, transactionStateInside] at hStep ⊢ <;>
    first
    | (rcases hStep with ⟨_, rfl⟩; rfl)
    | (cases hStep; rfl)
    | (split at hStep <;> cases hStep <;> rfl)

theorem run_strictTransactionHandler_trace_invariant {Store : Type}
    (adapter : TransactionalAdapter Store) (initInside : Bool) :
    ∀ {α : Type} (fuel : Nat) (prog : Program α)
      (state : State (TransactionState Store))
      (ret : α) (finalState : State (TransactionState Store)),
      (∀ tail, transactionSafe (transactionStateInside state.store) tail = true →
        transactionSafe initInside (state.trace ++ tail) = true) →
      run (strictTransactionHandler adapter) fuel prog state = .returned ret finalState →
      transactionSafe (transactionStateInside finalState.store) [] = true →
      transactionSafe initInside finalState.trace = true := by
  intro α fuel
  induction fuel with
  | zero =>
      intro prog state ret finalState hPref hRun hEnd
      cases prog <;> simp [run] at hRun
      · rcases hRun with ⟨rfl, rfl⟩
        simpa using hPref [] hEnd
  | succ fuel ih =>
      intro prog state ret finalState hPref hRun hEnd
      cases prog with
      | pure v =>
          simp only [run] at hRun
          rcases hRun with ⟨rfl, rfl⟩
          simpa using hPref [] hEnd
      | raise _ =>
          simp [run] at hRun
      | coreCall program coreFuel fn args nextStep =>
          simp only [run] at hRun
          split at hRun
          · exact ih (nextStep _) state ret finalState hPref hRun hEnd
          · cases hRun
      | perform request nextStep =>
          simp only [run] at hRun
          cases hH : strictTransactionHandler adapter request state.store with
          | failure msg st' => simp [hH] at hRun
          | success resp st' =>
              simp only [hH] at hRun
              have hEv := strictTransactionHandler_event_transition adapter request state.store st' resp hH
              have hPref' := transactionSafe_append_single initInside (transactionStateInside state.store)
                (transactionStateInside st') state.trace (Request.event request) hPref hEv
              exact ih (nextStep resp) { store := st', trace := state.trace ++ [Request.event request] }
                ret finalState hPref' hRun hEnd

theorem run_strictTransactionHandler_returned_safe {Store : Type}
    (adapter : TransactionalAdapter Store) {α : Type} (fuel : Nat) (prog : Program α)
    (s0 : Store) (ret : α) (finalStore : Store) (finalTrace : List Event)
    (hRun : run (strictTransactionHandler adapter) fuel prog ⟨.outside s0, []⟩ =
      .returned ret ⟨.outside finalStore, finalTrace⟩) :
    transactionSafe false finalTrace = true := by
  exact run_strictTransactionHandler_trace_invariant adapter false fuel prog
    ⟨.outside s0, []⟩ ret ⟨.outside finalStore, finalTrace⟩
    (fun tail hTail => by simpa [transactionStateInside] using hTail) hRun
    (by simp [transactionStateInside, transactionSafe])

/-- Sequence of database statements executed inside a single transaction block. -/
def execStatements : List String → Program Unit
  | [] => .pure ()
  | stmt :: rest => .perform (.databaseExecute stmt) fun _ => execStatements rest

def applyStatements {Store : Type} (exec : String → Store → Except String Store)
    (stmts : List String) (s : Store) : Except String Store :=
  match stmts with
  | [] => .ok s
  | stmt :: rest => do
      let next ← exec stmt s
      applyStatements exec rest next

theorem run_execStatements_inside {Store α : Type} (adapter : TransactionalAdapter Store)
    (stmts : List String) (snapshot working finalWorking : Store)
    (trace : List Event) (k : Unit → Program α)
    (hApply : applyStatements adapter.exec stmts working = .ok finalWorking)
    (fuel : Nat) (hFuel : stmts.length ≤ fuel) :
    ∀ extraFuel,
      run (strictTransactionHandler adapter) (fuel + extraFuel)
        ((execStatements stmts).bind k) ⟨.inside snapshot working, trace⟩ =
        run (strictTransactionHandler adapter) ((fuel - stmts.length) + extraFuel)
          (k ()) ⟨.inside snapshot finalWorking,
            trace ++ stmts.map (fun s => Request.event (.databaseExecute s))⟩ := by
  induction stmts generalizing working trace fuel with
  | nil =>
      intro extraFuel
      simp only [applyStatements] at hApply
      cases hApply
      simp [execStatements, Program.bind]
  | cons stmt rest ih =>
      intro extraFuel
      simp only [applyStatements, bind, Except.bind] at hApply
      cases hExec : adapter.exec stmt working with
      | error msg => simp [hExec] at hApply
      | ok mid =>
          simp only [hExec] at hApply
          obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by simp at hFuel; omega⟩
          have hRestLen : rest.length ≤ fuel' := by simp at hFuel; omega
          have hShow : (fuel' + 1) + extraFuel = (fuel' + extraFuel) + 1 := by omega
          have hBind : ((execStatements (stmt :: rest)).bind k) =
              Program.perform (.databaseExecute stmt)
                (fun _ => (execStatements rest).bind k) := rfl
          rw [hShow, hBind]
          simp only [run, strictTransactionHandler, hExec]
          have hSub := ih mid (trace ++ [Request.event (.databaseExecute stmt)])
            hApply fuel' hRestLen extraFuel
          simpa [List.append_assoc, show fuel' + 1 - (rest.length + 1) = fuel' - rest.length by omega] using hSub

/-- A transaction block that rolls back and raises restores the committed snapshot
`initialStore` cleanly and produces a closed transaction-safe trace. -/
def rollbackAndRaiseProgram {α : Type} (stmts : List String) (msg : String) : Program α :=
  .perform .beginTransaction fun _ =>
    (execStatements stmts).bind fun _ =>
      .perform .rollbackTransaction fun _ => .raise msg

private theorem transactionSafe_writes_rollback (stmts : List String) :
    transactionSafe true
      (stmts.map (fun s => Request.event (.databaseExecute s)) ++
        [Request.event (.rollbackTransaction : Request Unit)]) = true := by
  induction stmts with
  | nil => rfl
  | cons s rest ih =>
      simpa [List.map_cons, List.cons_append, Request.event, transactionSafe] using ih

theorem run_rollbackAndRaiseProgram_restores_snapshot {Store : Type} {α : Type}
    (adapter : TransactionalAdapter Store) (initialStore : Store)
    (stmts : List String) (msg : String) (working : Store)
    (hApply : applyStatements adapter.exec stmts initialStore = .ok working) :
    ∃ finalTrace,
      run (strictTransactionHandler adapter) (stmts.length + 2)
        (rollbackAndRaiseProgram (α := α) stmts msg) ⟨.outside initialStore, []⟩ =
        .raised msg ⟨.outside initialStore, finalTrace⟩ ∧
      transactionSafe false finalTrace = true := by
  have hExec := run_execStatements_inside (α := α) adapter stmts initialStore initialStore working
    [Request.event (.beginTransaction : Request Unit)]
    (fun _ => (Program.perform .rollbackTransaction fun _ => Program.raise msg : Program α))
    hApply stmts.length (Nat.le_refl _) 1
  have hSteps :
      run (strictTransactionHandler adapter) (stmts.length + 2)
        (rollbackAndRaiseProgram (α := α) stmts msg) ⟨.outside initialStore, []⟩ =
        .raised msg ⟨.outside initialStore,
          [Request.event (.beginTransaction : Request Unit)] ++
            stmts.map (fun s => Request.event (.databaseExecute s)) ++
            [Request.event (.rollbackTransaction : Request Unit)]⟩ := by
    rw [show stmts.length + 2 = (stmts.length + 1) + 1 by omega]
    simp only [rollbackAndRaiseProgram, run, strictTransactionHandler, List.nil_append]
    rw [hExec]
    simp [Nat.sub_self, run, strictTransactionHandler]
  refine ⟨_, hSteps, ?_⟩
  have hMid := transactionSafe_writes_rollback stmts
  simpa [List.append_assoc, Request.event, transactionSafe] using hMid

end LeanRuby.Effect
