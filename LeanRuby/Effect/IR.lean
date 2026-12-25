import Lean
import LeanRuby.CoreToRuby.Core

/-!
# Effectful Level 2 Ruby IR

This is a typed request/response language for stateful Ruby operations. A
program is independent of its handler: the same syntax can be run against a
model store or an external adapter. Exceptions and finite-fuel exhaustion are
observable outcomes, and every attempted effect is retained in the trace.

This module is an execution foundation used by a restricted Prism/Ruby effect
importer. The normal Level 1 importer remains pure and Level 3 continues to use
RubyCore.
-/

namespace LeanRuby.Effect

inductive Request : Type → Type where
  | databaseRead (query : String) : Request (Option String)
  | databaseExecute (statement : String) : Request Unit
  | beginTransaction : Request Unit
  | commitTransaction : Request Unit
  | rollbackTransaction : Request Unit
  | httpGet (url : String) : Request String
  | readClock : Request Nat
  | enqueueJob (name : String) : Request Unit
  deriving Repr

inductive EventClass where
  | read
  | write
  | begin
  | commit
  | rollback
  | external
  deriving Repr, BEq, DecidableEq

structure Event where
  kind : EventClass
  label : String
  deriving Repr, BEq, DecidableEq

def Request.event {α : Type} : Request α → Event
  | .databaseRead query => ⟨.read, s!"db.read:{query}"⟩
  | .databaseExecute statement => ⟨.write, s!"db.execute:{statement}"⟩
  | .beginTransaction => ⟨.begin, "transaction.begin"⟩
  | .commitTransaction => ⟨.commit, "transaction.commit"⟩
  | .rollbackTransaction => ⟨.rollback, "transaction.rollback"⟩
  | .httpGet url => ⟨.external, s!"http.get:{url}"⟩
  | .readClock => ⟨.external, "clock.read"⟩
  | .enqueueJob name => ⟨.external, s!"job.enqueue:{name}"⟩

inductive Program : Type → Type 2 where
  | pure {α : Type} (value : α) : Program α
  | raise {α : Type} (message : String) : Program α
  /-- Run one call in the pure Core subset produced by `RubyImport`, then continue in the
  effect program. This makes the Level 1 artifact executable inside the Level 2 handler without
  pretending that Ruby effects have already been lowered. -/
  | coreCall (program : LeanRuby.CoreToRuby.Prog) (fuel : Nat) (functionName : String)
      (arguments : List LeanRuby.CoreToRuby.Expr)
      (nextStep : LeanRuby.CoreToRuby.Val → Program α) : Program α
  | perform {α β : Type} (request : Request β) (nextStep : β → Program α) : Program α

def Program.bind : Program α → (α → Program β) → Program β
  | .pure value, next => next value
  | .raise message, _ => .raise message
  | .coreCall program fuel functionName arguments nextStep, next =>
      .coreCall program fuel functionName arguments (fun value => (nextStep value).bind next)
  | .perform request nextStep, next =>
      .perform request (fun response => (nextStep response).bind next)

instance : Monad Program where
  pure := Program.pure
  bind := Program.bind

structure State (Store : Type) where
  store : Store
  trace : List Event

inductive Outcome (α Store : Type) where
  | returned (value : α) (state : State Store)
  | raised (message : String) (state : State Store)
  | outOfFuel (state : State Store)

inductive Handled (α Store : Type) where
  | success (value : α) (store : Store)
  | failure (message : String) (store : Store)

abbrev Handler (Store : Type) :=
  {α : Type} → Request α → Store → Handled α Store

/-- Interpret one request at a time. Fuel bounds interpreted Core calls and effectful requests;
pure returns and explicit raises are observed even with zero remaining fuel. -/
def run (handler : Handler Store) : Nat → Program α → State Store → Outcome α Store
  | _, .pure value, state => .returned value state
  | _, .raise message, state => .raised message state
  | 0, .coreCall _ _ _ _ _, state => .outOfFuel state
  | fuel + 1, .coreCall program coreFuel functionName arguments nextStep, state =>
      match LeanRuby.CoreToRuby.evalCore program coreFuel []
          (.call functionName arguments) with
      | .ok value => run handler fuel (nextStep value) state
      | .error message => .raised message state
  | 0, .perform _ _, state => .outOfFuel state
  | fuel + 1, .perform request nextStep, state =>
      let event := Request.event request
      match handler request state.store with
      | .failure message store =>
          .raised message { store := store, trace := state.trace ++ [event] }
      | .success response store =>
          run handler fuel (nextStep response)
            { store := store, trace := state.trace ++ [event] }
termination_by fuel _ _ => fuel
decreasing_by all_goals omega

/-- A Core call lifted into Level 2 has exactly Core's result and leaves the effect state
untouched. This is the semantic bridge for the pure fragment; external Ruby behavior remains
outside the Core model. -/
theorem coreCall_preserves_evaluation (handler : Handler Store) (state : State Store)
    (program : LeanRuby.CoreToRuby.Prog) (coreFuel : Nat) (functionName : String)
    (arguments : List LeanRuby.CoreToRuby.Expr) :
    run handler 1 (.coreCall program coreFuel functionName arguments Program.pure) state =
      match LeanRuby.CoreToRuby.evalCore program coreFuel []
          (.call functionName arguments) with
      | .ok value => .returned value state
      | .error message => .raised message state := by
  cases hEval : LeanRuby.CoreToRuby.evalCore program coreFuel []
      (.call functionName arguments) <;> simp [run, hEval]

/-- Exact one-step observation of a generated effect request: handler result, state update, and
ordered trace are all visible in the interpreter outcome. -/
theorem single_request_observation (handler : Handler Store) (state : State Store)
    (request : Request α) :
    run handler 1 (.perform request Program.pure) state =
      match handler request state.store with
      | .failure message store =>
          .raised message { store := store, trace := state.trace ++ [Request.event request] }
      | .success value store =>
          .returned value { store := store, trace := state.trace ++ [Request.event request] } := by
  cases h : handler request state.store <;> simp [run, h]

def transactionSafe (inside : Bool) : List Event → Bool
  | [] => !inside
  | event :: rest =>
      match event.kind with
      | .read | .external => transactionSafe inside rest
      | .begin => !inside && transactionSafe true rest
      | .commit | .rollback => inside && transactionSafe false rest
      | .write => inside && transactionSafe inside rest

theorem transactionSafe_write_body (writes : List Event)
    (hWrites : ∀ event, event ∈ writes → event.kind = .write) :
    transactionSafe true
      (writes ++ [{ kind := .commit, label := "transaction.commit" }]) = true := by
  induction writes with
  | nil => rfl
  | cons event rest ih =>
      have hkind := hWrites event (by simp)
      have hRest : ∀ next, next ∈ rest → next.kind = .write := by
        intro next hnext
        exact hWrites next (by simp [hnext])
      simp only [List.cons_append]
      simp [transactionSafe, hkind, ih hRest]

theorem transactionSafe_read_prefix (events tail : List Event)
    (hReads : ∀ event, event ∈ events →
      event.kind = .read ∨ event.kind = .external)
    (hTail : transactionSafe false tail = true) :
    transactionSafe false (events ++ tail) = true := by
  induction events generalizing tail with
  | nil => simpa using hTail
  | cons event rest ih =>
      have hkind := hReads event (by simp)
      have hRest : ∀ next, next ∈ rest →
          next.kind = .read ∨ next.kind = .external := by
        intro next hnext
        exact hReads next (by simp [hnext])
      simp only [List.cons_append]
      cases hkind with
      | inl hread => simpa [transactionSafe, hread] using ih tail hRest hTail
      | inr hexternal => simpa [transactionSafe, hexternal] using ih tail hRest hTail

theorem transactionSafe_single_transaction (reads writes : List Event)
    (hReads : ∀ event, event ∈ reads →
      event.kind = .read ∨ event.kind = .external)
    (hWrites : ∀ event, event ∈ writes → event.kind = .write) :
    transactionSafe false
      (reads ++ [{ kind := .begin, label := "transaction.begin" }] ++ writes ++
        [{ kind := .commit, label := "transaction.commit" }]) = true := by
  have hBody := transactionSafe_write_body writes hWrites
  have hAfterBegin : transactionSafe false
      ([{ kind := .begin, label := "transaction.begin" }] ++ writes ++
        [{ kind := .commit, label := "transaction.commit" }]) = true := by
    simp [transactionSafe, hBody]
  have hAll := transactionSafe_read_prefix reads
      ([{ kind := .begin, label := "transaction.begin" }] ++ writes ++
        [{ kind := .commit, label := "transaction.commit" }]) hReads hAfterBegin
  simpa only [List.append_assoc] using hAll

theorem pure_runs_without_fuel (handler : Handler Store) (state : State Store)
    (value : α) :
    run handler 0 (.pure value) state = .returned value state := by simp [run]

theorem raise_runs_without_fuel (handler : Handler Store) (state : State Store)
    (message : String) :
    run handler 0 (.raise message : Program α) state = .raised message state := by simp [run]

end LeanRuby.Effect
