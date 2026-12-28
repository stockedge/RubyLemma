import Std

namespace GenRactorComposite

/-! ## Generic finite reachability helpers -/

def member {α : Type} [DecidableEq α] (x : α) (xs : List α) : Bool :=
  xs.any (fun y => decide (x = y))

theorem member_eq_true_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    member x xs = true ↔ x ∈ xs := by
  unfold member
  rw [List.any_eq_true]
  constructor
  · intro h
    rcases h with ⟨y, hy, hxy⟩
    have hxe : x = y := of_decide_eq_true hxy
    subst hxe
    exact hy
  · intro h
    exact ⟨x, h, by simp⟩

def addNew {α : Type} [DecidableEq α] (acc xs : List α) : List α :=
  xs.foldl (fun a x => if member x a then a else x :: a) acc

def reachFix {α : Type} [DecidableEq α] (step : α → List α) :
    Nat → List α → List α
  | 0, acc => acc
  | n + 1, acc =>
      let next := addNew acc (acc.flatMap step)
      if next.length == acc.length then acc else reachFix step n next

theorem member_addNew_of_mem {α : Type} [DecidableEq α]
    (acc xs : List α) (y : α) (h : member y acc = true) :
    member y (addNew acc xs) = true := by
  unfold addNew
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hx : member x acc = true
      · simp [hx]
        exact ih acc h
      · simp [hx]
        have h' : member y (x :: acc) = true := by
          unfold member at h ⊢
          simp [h]
        exact ih (x :: acc) h'

theorem reachFix_mem_of_mem {α : Type} [DecidableEq α]
    (step : α → List α) (n : Nat) (acc : List α) (y : α)
    (h : member y acc = true) :
    member y (reachFix step n acc) = true := by
  induction n generalizing acc with
  | zero => exact h
  | succ k ih =>
      unfold reachFix
      dsimp only
      split
      · exact h
      · exact ih (addNew acc (acc.flatMap step))
          (member_addNew_of_mem acc (acc.flatMap step) y h)

/-! ### (A) Ractor shareable / unshareable object isolation -/

inductive ObjKind where
  | immutableInt (n : Int)
  | frozenShareable (tag : Nat)
  | mutableUnshareable (id : Nat)
  deriving DecidableEq, Repr

def isShareable : ObjKind → Bool
  | .immutableInt _ => true
  | .frozenShareable _ => true
  | .mutableUnshareable _ => false

/-- The access view of an object held by one Ractor after delivery.
`mutableOriginal id` is the sole writable view of the original mutable
object; `movedMarker id` is the invalidated source handle; and
`independentCopy id` is a separate copy that does not alias the original. -/
inductive RactorValue where
  | intLiteral (n : Int)
  | frozenString (tag : Nat)
  | mutableOriginal (id : Nat)
  | movedMarker (id : Nat)
  | independentCopy (originalId : Nat)
  deriving DecidableEq, Repr

structure SendResult where
  source : RactorValue
  dest : RactorValue
  deriving DecidableEq, Repr

/-- Send an object to another Ractor. Shareable values are shared read-only,
unshareable mutable values are either moved (source invalidated) or copied
into an independent value with no mutable alias. -/
def sendToRactor (move : Bool) (obj : ObjKind) : SendResult :=
  match obj with
  | .immutableInt n => { source := .intLiteral n, dest := .intLiteral n }
  | .frozenShareable tag => { source := .frozenString tag, dest := .frozenString tag }
  | .mutableUnshareable id =>
      if move then
        { source := .movedMarker id, dest := .mutableOriginal id }
      else
        { source := .mutableOriginal id, dest := .independentCopy id }

def writableMutableId : RactorValue → Option Nat
  | .mutableOriginal id => some id
  | _ => none

def hasSharedMutableAlias (r : SendResult) : Bool :=
  match writableMutableId r.source, writableMutableId r.dest with
  | some a, some b => a == b
  | _, _ => false

/-- In every send mode (shared, copy, move), the source and destination
Ractors never hold simultaneous writable views of the same mutable
unshareable object ID. -/
theorem ractor_no_shared_mutable_alias (move : Bool) (obj : ObjKind) :
    hasSharedMutableAlias (sendToRactor move obj) = false := by
  cases obj with
  | immutableInt n => cases move <;> rfl
  | frozenShareable tag => cases move <;> rfl
  | mutableUnshareable id => cases move <;> rfl

/-- Shareable values remain readable in both Ractors after the send. -/
theorem ractor_shareable_remains_readable (obj : ObjKind)
    (hshare : isShareable obj = true) :
    (sendToRactor true obj).source = (sendToRactor false obj).source ∧
      (sendToRactor true obj).dest = (sendToRactor false obj).dest := by
  cases obj with
  | immutableInt n => exact ⟨rfl, rfl⟩
  | frozenShareable tag => exact ⟨rfl, rfl⟩
  | mutableUnshareable id => simp [isShareable] at hshare

/-! ### (B) Composite Mutex + capacity-1 pool deadlock and lock order -/

inductive CompOp where
  | lockMutex
  | unlockMutex
  | checkoutPool
  | checkinPool
  deriving DecidableEq, Repr

structure CompState where
  mutexOwner : Option Nat
  poolOwner : Option Nat
  pcs : List Nat
  deriving DecidableEq, Repr

def compInitial (n : Nat) : CompState :=
  { mutexOwner := none, poolOwner := none, pcs := List.replicate n 0 }

def compNextOp (progs : List (List CompOp)) (i : Nat) (s : CompState) : Option CompOp :=
  match progs[i]?, s.pcs[i]? with
  | some prog, some pc => prog[pc]?
  | _, _ => none

def compStepThread (progs : List (List CompOp)) (i : Nat) (s : CompState) :
    Option CompState :=
  match compNextOp progs i s with
  | none => none
  | some op =>
      let pc := s.pcs.getD i 0
      let pcs' := s.pcs.set i (pc + 1)
      match op with
      | CompOp.lockMutex =>
          if s.mutexOwner = none then
            some { s with mutexOwner := some i, pcs := pcs' }
          else none
      | CompOp.unlockMutex =>
          if s.mutexOwner = some i then
            some { s with mutexOwner := none, pcs := pcs' }
          else none
      | CompOp.checkoutPool =>
          if s.poolOwner = none then
            some { s with poolOwner := some i, pcs := pcs' }
          else none
      | CompOp.checkinPool =>
          if s.poolOwner = some i then
            some { s with poolOwner := none, pcs := pcs' }
          else none

def compSucc (progs : List (List CompOp)) (s : CompState) : List CompState :=
  (List.range progs.length).filterMap (fun i => compStepThread progs i s)

def compStep (progs : List (List CompOp)) (s t : CompState) : Bool :=
  member t (compSucc progs s)

inductive CompReach (progs : List (List CompOp)) : CompState → Prop where
  | init : CompReach progs (compInitial progs.length)
  | step {s t : CompState} :
      CompReach progs s → compStep progs s t = true → CompReach progs t

def compDone (progs : List (List CompOp)) (s : CompState) : Bool :=
  (List.range progs.length).all (fun i =>
    s.pcs.getD i 0 == (progs.getD i []).length)

def mutexFirstProgram : List CompOp :=
  [CompOp.lockMutex, CompOp.checkoutPool, CompOp.checkinPool, CompOp.unlockMutex]

def poolFirstProgram : List CompOp :=
  [CompOp.checkoutPool, CompOp.lockMutex, CompOp.unlockMutex, CompOp.checkinPool]

def reverseProgs : List (List CompOp) := [mutexFirstProgram, poolFirstProgram]

def orderedProgs : List (List CompOp) := [mutexFirstProgram, mutexFirstProgram]

/-- Reverse acquisition order reaches a terminal state where T0 owns the
Mutex, T1 owns the pool, and both are blocked on their next acquisition. -/
theorem composite_pool_mutex_deadlock_reachable :
    ∃ s : CompState,
      CompReach reverseProgs s ∧
        compSucc reverseProgs s = [] ∧
        compDone reverseProgs s = false ∧
        s.mutexOwner = some 0 ∧
        s.poolOwner = some 1 ∧
        s.pcs = [1, 1] := by
  let s1 : CompState :=
    { mutexOwner := some 0, poolOwner := none, pcs := [1, 0] }
  let s2 : CompState :=
    { mutexOwner := some 0, poolOwner := some 1, pcs := [1, 1] }
  have h1 : compStep reverseProgs (compInitial reverseProgs.length) s1 = true := by decide
  have h2 : compStep reverseProgs s1 s2 = true := by decide
  have hr : CompReach reverseProgs s2 :=
    CompReach.step (CompReach.step CompReach.init h1) h2
  refine ⟨s2, hr, ?_, ?_, rfl, rfl, rfl⟩
  · decide
  · decide

def compReachList (progs : List (List CompOp)) : List CompState :=
  reachFix (compSucc progs) 128 [compInitial progs.length]

def compClosedB (progs : List (List CompOp)) : Bool :=
  (compReachList progs).all (fun s =>
    (compSucc progs s).all (fun t => member t (compReachList progs)))

def compTerminalOk (progs : List (List CompOp)) (s : CompState) : Bool :=
  compDone progs s && s.mutexOwner.isNone && s.poolOwner.isNone

def compSafeB (progs : List (List CompOp)) : Bool :=
  (compReachList progs).all (fun s =>
    !(compSucc progs s).isEmpty || compTerminalOk progs s)

theorem compReach_mem (progs : List (List CompOp))
    (hclosed : compClosedB progs = true) :
    ∀ s : CompState, CompReach progs s → member s (compReachList progs) = true := by
  intro s hs
  induction hs with
  | init =>
      unfold compReachList
      exact reachFix_mem_of_mem (compSucc progs) 128
        [compInitial progs.length] (compInitial progs.length) (by simp [member])
  | @step s t hprev hstep ih =>
      have hall : ∀ x ∈ compReachList progs,
          (compSucc progs x).all (fun y => member y (compReachList progs)) = true :=
        List.all_eq_true.mp hclosed
      have hsreach : s ∈ compReachList progs :=
        (member_eq_true_iff s (compReachList progs)).mp ih
      have h1 := hall s hsreach
      have h2 := List.all_eq_true.mp h1
      have htstep : t ∈ compSucc progs s :=
        (member_eq_true_iff t (compSucc progs s)).mp hstep
      exact h2 t htstep

theorem comp_closed_safe_no_deadlock (progs : List (List CompOp))
    (hclosed : compClosedB progs = true)
    (hsafe : compSafeB progs = true) :
    ∀ s : CompState, CompReach progs s → compSucc progs s = [] →
      compDone progs s = true ∧ s.mutexOwner = none ∧ s.poolOwner = none := by
  intro s hs hterm
  have hmem := compReach_mem progs hclosed s hs
  have hsreach : s ∈ compReachList progs :=
    (member_eq_true_iff s (compReachList progs)).mp hmem
  have hall := List.all_eq_true.mp hsafe s hsreach
  have hempty : (compSucc progs s).isEmpty = true := by simp [hterm]
  rw [hempty] at hall
  have hok0 : compTerminalOk progs s = true := by simpa using hall
  simp only [compTerminalOk, Bool.and_eq_true] at hok0
  have hdone : compDone progs s = true := hok0.1.1
  have hmutex : s.mutexOwner.isNone = true := hok0.1.2
  have hpool : s.poolOwner.isNone = true := hok0.2
  have hnmutex : s.mutexOwner = none := by
    cases hm : s.mutexOwner with
    | none => rfl
    | some x =>
        rw [hm] at hmutex
        simp [Option.isNone] at hmutex
  have hnpool : s.poolOwner = none := by
    cases hp : s.poolOwner with
    | none => rfl
    | some x =>
        rw [hp] at hpool
        simp [Option.isNone] at hpool
  exact ⟨hdone, hnmutex, hnpool⟩

/-- With a unified acquisition order (Mutex then pool), every reachable
terminal state has both threads finished and both resources released. -/
theorem composite_ordered_no_deadlock :
    ∀ s : CompState, CompReach orderedProgs s → compSucc orderedProgs s = [] →
      compDone orderedProgs s = true ∧ s.mutexOwner = none ∧ s.poolOwner = none := by
  have hclosed : compClosedB orderedProgs = true := by decide +kernel
  have hsafe : compSafeB orderedProgs = true := by decide +kernel
  exact comp_closed_safe_no_deadlock orderedProgs hclosed hsafe

/-! ### (C) Retry queue and dead-letter queue (DLQ) conservation -/

structure QueueState where
  inFlight : List (Nat × Nat)
  acked : List Nat
  dlq : List Nat
  totalEnqueued : Nat
  deriving DecidableEq, Repr

def queueInitial : QueueState :=
  { inFlight := [], acked := [], dlq := [], totalEnqueued := 0 }

inductive QueueEvent where
  | enqueue (id retries : Nat)
  | ackHead
  | failHead
  deriving DecidableEq, Repr

def queueStep (s : QueueState) : QueueEvent → QueueState
  | .enqueue id retries =>
      { s with inFlight := s.inFlight ++ [(id, retries)],
               totalEnqueued := s.totalEnqueued + 1 }
  | .ackHead =>
      match s.inFlight with
      | [] => s
      | (id, _) :: rest =>
          { s with inFlight := rest, acked := s.acked ++ [id] }
  | .failHead =>
      match s.inFlight with
      | [] => s
      | (id, retries) :: rest =>
          if retries > 0 then
            { s with inFlight := rest ++ [(id, retries - 1)] }
          else
            { s with inFlight := rest, dlq := s.dlq ++ [id] }

def runQueue (s : QueueState) : List QueueEvent → QueueState
  | [] => s
  | e :: rest => runQueue (queueStep s e) rest

def queueInvariant (s : QueueState) : Prop :=
  s.inFlight.length + s.acked.length + s.dlq.length = s.totalEnqueued

theorem queue_step_conservation (s : QueueState) (e : QueueEvent)
    (h : queueInvariant s) : queueInvariant (queueStep s e) := by
  cases e with
  | enqueue id retries =>
      simp [queueInvariant, queueStep] at h ⊢
      omega
  | ackHead =>
      cases hin : s.inFlight with
      | nil =>
          simp [queueInvariant, queueStep, hin] at h ⊢
          exact h
      | cons head rest =>
          rcases head with ⟨id, retries⟩
          simp [queueInvariant, queueStep, hin] at h ⊢
          omega
  | failHead =>
      cases hin : s.inFlight with
      | nil =>
          simp [queueInvariant, queueStep, hin] at h ⊢
          exact h
      | cons head rest =>
          rcases head with ⟨id, retries⟩
          by_cases hr : retries > 0
          · simp [queueInvariant, queueStep, hin, hr] at h ⊢
            omega
          · simp [queueInvariant, queueStep, hin, hr] at h ⊢
            omega

theorem queue_run_conservation (s : QueueState) (events : List QueueEvent)
    (h : queueInvariant s) : queueInvariant (runQueue s events) := by
  induction events generalizing s with
  | nil => exact h
  | cons e rest ih =>
      exact ih (queueStep s e) (queue_step_conservation s e h)

/-- Every reachable queue state keeps each enqueued message in exactly one
of in-flight, acknowledged, or dead-letter storage. -/
theorem dlq_message_conservation (events : List QueueEvent) :
    let q := runQueue queueInitial events
    q.inFlight.length + q.acked.length + q.dlq.length = q.totalEnqueued := by
  have h0 : queueInvariant queueInitial := by simp [queueInvariant, queueInitial]
  exact queue_run_conservation queueInitial events h0

/-- Failing the head message whose retry budget is exhausted moves that
message to the DLQ and reduces the in-flight length by one. -/
theorem dlq_exhausted_moves_to_dlq (s : QueueState) (id : Nat)
    (rest : List (Nat × Nat)) (h : s.inFlight = (id, 0) :: rest) :
    (queueStep s .failHead).dlq = s.dlq ++ [id] ∧
      (queueStep s .failHead).inFlight = rest ∧
      (queueStep s .failHead).inFlight.length + 1 = s.inFlight.length := by
  simp [queueStep, h]

end GenRactorComposite
