import LeanRuby.Effect.IR
import Rails.TraceRefinement

/-!
# ML50-12 Effect/State IR boundary

This module ties the ML50 Effect/State IR to the existing Level 2 effect
interpreter. It proves three bounded facts used by the Ruby IR checks:

* a pure Core call leaves the effect state (store and trace) untouched;
* a concrete database/transaction program has exactly the expected ordered
  event trace;
* zero fuel is an observable outcome, so bounded safety is not silently
  promoted to liveness.

The general handlers, DBMS, HTTP, clock, and queue are external boundaries. The
Ruby layer supplies handler responses and checks the ITF trace/refinement
properties; this module only proves the interpreter facts.
-/

namespace Rails.ML50.EffectState

open LeanRuby.Effect

/-- A total handler used by the concrete trace proof. The numeric store is the
    only modeled state; database, HTTP, clock, and queue behavior is replaced by
    deterministic responses. -/
def modelHandler : Handler Nat := fun {_α} request store =>
  match request with
  | .databaseRead query => .success (some query) store
  | .databaseExecute _ => .success () (store + 1)
  | .beginTransaction => .success () store
  | .commitTransaction => .success () store
  | .rollbackTransaction => .success () store
  | .httpGet url => .success url store
  | .readClock => .success store store
  | .enqueueJob _ => .success () store

/-- Begin, read, write, commit with no rollback. -/
def approvalProgram : Program Unit :=
  Program.perform .beginTransaction fun _ =>
    Program.perform (.databaseRead "employee.balance") fun _ =>
      Program.perform (.databaseExecute "UPDATE employees") fun _ =>
        Program.perform .commitTransaction fun _ => Program.pure ()

def expectedTrace : List Event :=
  [ Request.event .beginTransaction
  , Request.event (.databaseRead "employee.balance")
  , Request.event (.databaseExecute "UPDATE employees")
  , Request.event .commitTransaction
  ]

/-- Exact ordered observation of the concrete program. -/
theorem approval_trace_order :
    run modelHandler 4 approvalProgram ⟨5, []⟩ =
      .returned () ⟨6, expectedTrace⟩ := by
  simp [run, approvalProgram, modelHandler, expectedTrace, Request.event]

/-- The same trace is accepted by the existing transaction-safety predicate. -/
theorem approval_trace_transaction_safe :
    transactionSafe false expectedTrace = true := by
  decide

/-- Zero fuel is an explicit `outOfFuel` outcome with the input state. This is
    the bounded interpreter boundary; it is not a successful run. -/
theorem zero_fuel_is_out_of_fuel (store : Nat) (trace : List Event) :
    run modelHandler 0 approvalProgram ⟨store, trace⟩ = .outOfFuel ⟨store, trace⟩ := by
  simp [run, approvalProgram]

/-- A pure Core call lifted into the effect program returns Core's value and
    leaves both the store and the trace unchanged. This is the frame-preservation
    theorem for pure calls; it is a restatement of the existing interpreter
    theorem with an ML50-specific name. -/
theorem pure_call_frame_preserved
    (handler : Handler Store) (state : State Store)
    (program : LeanRuby.CoreToRuby.Prog) (coreFuel : Nat) (functionName : String)
    (arguments : List LeanRuby.CoreToRuby.Expr) :
    run handler 1 (.coreCall program coreFuel functionName arguments Program.pure) state =
      match LeanRuby.CoreToRuby.evalCore program coreFuel [] (.call functionName arguments) with
      | .ok value => .returned value state
      | .error message => .raised message state :=
  coreCall_preserves_evaluation handler state program coreFuel functionName arguments

/-- The concrete trace is exactly the abstract trace recorded in the ML50
    fixture. This is the refinement witness consumed by the Ruby ITF replay. -/
theorem approval_trace_refines_abstract :
    (match run modelHandler 4 approvalProgram ⟨5, []⟩ with
     | .returned _ state => state.trace
     | _ => []) = expectedTrace := by
  rw [approval_trace_order]

end Rails.ML50.EffectState
