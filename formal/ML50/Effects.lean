import ML50.ExtendedIR

namespace ML50.ExtendedIR.Effects

/-- Observations of an isolated two-write transaction and its delivery. -/
structure World where
  durable : Nat := 0
  pending : Nat := 0
  http : Nat := 0
  queued : Nat := 0
  deriving Repr, DecidableEq

inductive Event where
  | start | clock | read | first | commit | rollback | partialCommit
  | sent | http_failed | queued | queue_failed
  deriving DecidableEq, Repr

def label : Event → String
  | .start => "start"
  | .clock => "clock"
  | .read => "read"
  | .first => "first"
  | .commit => "commit"
  | .rollback => "rollback"
  | .partialCommit => "partial"
  | .sent => "sent"
  | .http_failed => "http_failed"
  | .queued => "queued"
  | .queue_failed => "queue_failed"

inductive Fault where
  | none | secondWrite | http | queue
  deriving Repr, DecidableEq

def advance (atomic : Bool) (w : World) : Event → World
  | .start | .clock | .read | .partialCommit | .queue_failed => w
  | .first => if atomic then { w with pending := w.pending + 1 }
              else { w with durable := w.durable + 1 }
  | .commit => { w with durable := w.durable + w.pending + 1, pending := 0 }
  | .rollback => { w with pending := 0 }
  | .sent => { w with http := 200 }
  | .http_failed => { w with http := 503 }
  | .queued => { w with queued := w.queued + 1 }

inductive Op where
  | pureCall (f : Nat → Nat) (arg : Nat)
  | effect (e : Event)

/-- Local computations may return a value but cannot modify the world or trace. -/
def invoke (atomic : Bool) (w : World) : Op → Option Nat × World × List Event
  | .pureCall f arg => (some (f arg), w, [])
  | .effect e => (none, advance atomic w e, [e])

theorem pure_frame (atomic : Bool) (w : World) (f : Nat → Nat) (arg : Nat) :
    invoke atomic w (.pureCall f arg) = (some (f arg), w, []) := rfl

def run (atomic : Bool) (w : World) : List Op → World × List Event
  | [] => (w, [])
  | op :: rest =>
    let (_, next, events) := invoke atomic w op
    let (last, suffix) := run atomic next rest
    (last, events ++ suffix)

def visible : Op → List Event
  | .pureCall .. => []
  | .effect e => [e]

theorem effect_order (atomic : Bool) (w : World) (ops : List Op) :
    (run atomic w ops).2 = ops.flatMap visible := by
  induction ops generalizing w with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [run, invoke, visible, ih]

theorem insert_pure (atomic : Bool) (w : World) (before after : List Op)
    (f : Nat → Nat) (arg : Nat) :
    run atomic w (before ++ .pureCall f arg :: after) = run atomic w (before ++ after) := by
  induction before generalizing w with
  | nil => simp [run, invoke]
  | cons op rest ih => cases op <;> simp [run, invoke, ih]

def schedule (atomic : Bool) (fault : Fault) : List Event :=
  [.start, .clock, .read, .first] ++
    match fault with
    | .secondWrite => [if atomic then .rollback else .partialCommit]
    | .http => [.commit, .http_failed]
    | .queue => [.commit, .sent, .queue_failed]
    | .none => [.commit, .sent, .queued]

def finish (atomic : Bool) (fault : Fault) : World :=
  (run atomic {} ((schedule atomic fault).map Op.effect)).1

theorem rollback_empty : finish true .secondWrite = {} := by decide
theorem partial_visible : finish false .secondWrite = { durable := 1 } := by decide
theorem http_after_commit :
    finish true .http = { durable := 2, http := 503 } := by decide
theorem queue_after_http :
    finish true .queue = { durable := 2, http := 200 } := by decide

def trace (atomic : Bool) (w : World) : List Event → List (Event × World)
  | [] => []
  | e :: es =>
    let next := advance atomic w e
    (e, next) :: trace atomic next es

def safe (w : World) : Bool :=
  w.durable != 1 && (w.http == 0 || w.durable == 2) && (w.queued == 0 || w.http == 200)

theorem trace_order (atomic : Bool) (w : World) (events : List Event) :
    (trace atomic w events).map Prod.fst = events := by
  induction events generalizing w with
  | nil => rfl
  | cons e rest ih => simp [trace, ih]

private theorem last_default (x a b : World) (xs : List World) :
    (x :: xs).getLast?.getD a = (x :: xs).getLast?.getD b := by
  cases h : (x :: xs).getLast? with
  | some _ => rfl
  | none => simp [List.getLast?_eq_none_iff] at h

theorem trace_finish (atomic : Bool) (w : World) (events : List Event) :
    ((trace atomic w events).map Prod.snd).getLast?.getD w =
      (run atomic w (events.map Op.effect)).1 := by
  induction events generalizing w with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => rfl
    | cons e' rest =>
      simp [trace, run, invoke]
      rw [last_default _ w (advance atomic w e)]
      simpa [trace, run, invoke] using ih (advance atomic w e)

theorem atomic_prefix_safety (fault : Fault) :
    (trace true {} (schedule true fault)).all (fun point => safe point.2) = true := by
  cases fault <;> decide

theorem ordered_delivery (atomic : Bool) (fault : Fault) :
    Event.queued ∈ schedule atomic fault →
      schedule atomic fault = [.start, .clock, .read, .first, .commit, .sent, .queued] := by
  cases atomic <;> cases fault <;> decide

end ML50.ExtendedIR.Effects
