import Std

namespace GenSync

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

/-! ### (A) Condition variable: lost wakeup and guarded protocol -/

inductive CVPhase where
  | running
  | waiting
  | done
  deriving DecidableEq, Repr

structure CVState where
  ready : Bool
  owner : Option Nat
  waiter : CVPhase
  signaler : Nat
  deriving DecidableEq, Repr

def cvInitial : CVState :=
  { ready := false, owner := none, waiter := CVPhase.running, signaler := 0 }

def cvSignalerSucc (s : CVState) : List CVState :=
  match s.signaler with
  | 0 =>
      if s.owner.isNone then
        [{ s with owner := some 1, signaler := 1 }]
      else []
  | 1 =>
      if s.owner = some 1 then
        [{ s with ready := true, signaler := 2 }]
      else []
  | 2 =>
      if s.owner = some 1 then
        let waiter := if s.waiter = CVPhase.waiting then CVPhase.done else s.waiter
        [{ s with waiter := waiter, signaler := 3 }]
      else []
  | 3 =>
      if s.owner = some 1 then
        [{ s with owner := none, signaler := 4 }]
      else []
  | _ => []

def cvUnguardedWaiterSucc (s : CVState) : List CVState :=
  if s.waiter = CVPhase.running ∧ s.owner.isNone then
    [{ s with waiter := CVPhase.waiting }]
  else []

def cvGuardedWaiterSucc (s : CVState) : List CVState :=
  if s.waiter = CVPhase.running ∧ s.owner.isNone then
    if s.ready then
      [{ s with waiter := CVPhase.done }]
    else
      [{ s with waiter := CVPhase.waiting }]
  else []

def cvSucc (guarded : Bool) (s : CVState) : List CVState :=
  (if guarded then cvGuardedWaiterSucc s else cvUnguardedWaiterSucc s) ++
    cvSignalerSucc s

def cvStep (guarded : Bool) (s t : CVState) : Bool :=
  member t (cvSucc guarded s)

inductive CVReach (guarded : Bool) : CVState → Prop where
  | init : CVReach guarded cvInitial
  | step {s t : CVState} :
      CVReach guarded s → cvStep guarded s t = true → CVReach guarded t

def CVTerminal (guarded : Bool) (s : CVState) : Prop :=
  cvSucc guarded s = []

def CVDone (s : CVState) : Prop :=
  s.waiter = CVPhase.done ∧ s.signaler = 4

def cvReachList (guarded : Bool) : List CVState :=
  reachFix (cvSucc guarded) 512 [cvInitial]

def cvClosedB (guarded : Bool) : Bool :=
  (cvReachList guarded).all (fun s =>
    (cvSucc guarded s).all (fun t => member t (cvReachList guarded)))

def cvSafeB (guarded : Bool) : Bool :=
  (cvReachList guarded).all (fun s =>
    !(cvSucc guarded s).isEmpty ||
      (s.waiter == CVPhase.done && s.signaler == 4))

theorem cvReach_mem (guarded : Bool) (hclosed : cvClosedB guarded = true) :
    ∀ s, CVReach guarded s → member s (cvReachList guarded) = true := by
  intro s hs
  induction hs with
  | init =>
      cases guarded <;> decide +kernel
  | @step s t hprev hstep ih =>
      have hall : ∀ x ∈ cvReachList guarded,
          (cvSucc guarded x).all (fun y => member y (cvReachList guarded)) = true :=
        List.all_eq_true.mp hclosed
      have hsreach : s ∈ cvReachList guarded :=
        (member_eq_true_iff s (cvReachList guarded)).mp ih
      have h1 := hall s hsreach
      have h2 := List.all_eq_true.mp h1
      have htstep : t ∈ cvSucc guarded s :=
        (member_eq_true_iff t (cvSucc guarded s)).mp hstep
      exact h2 t htstep

/-- Unguarded condition-variable protocol: a signal delivered before the
    waiter enters `wait` is lost, and the waiter remains blocked forever. -/
theorem lost_wakeup_deadlock_reachable :
    ∃ s : CVState,
      CVReach false s ∧ CVTerminal false s ∧
        s.ready = true ∧ s.waiter = CVPhase.waiting ∧ s.signaler = 4 := by
  let s1 : CVState := { ready := false, owner := some 1, waiter := CVPhase.running, signaler := 1 }
  let s2 : CVState := { ready := true, owner := some 1, waiter := CVPhase.running, signaler := 2 }
  let s3 : CVState := { ready := true, owner := some 1, waiter := CVPhase.running, signaler := 3 }
  let s4 : CVState := { ready := true, owner := none, waiter := CVPhase.running, signaler := 4 }
  let s5 : CVState := { ready := true, owner := none, waiter := CVPhase.waiting, signaler := 4 }
  have h1 : cvStep false cvInitial s1 = true := by decide
  have h2 : cvStep false s1 s2 = true := by decide
  have h3 : cvStep false s2 s3 = true := by decide
  have h4 : cvStep false s3 s4 = true := by decide
  have h5 : cvStep false s4 s5 = true := by decide
  have hr : CVReach false s5 :=
    CVReach.step
      (CVReach.step
        (CVReach.step
          (CVReach.step
            (CVReach.step CVReach.init h1) h2) h3) h4) h5
  refine ⟨s5, hr, ?_, rfl, rfl, rfl⟩
  unfold CVTerminal cvSucc cvUnguardedWaiterSucc cvSignalerSucc
  decide

/-- Guarded condition-variable protocol: every reachable terminal state has
    both threads completed. -/
theorem guarded_condvar_no_lost_wakeup :
    ∀ s : CVState, CVReach true s → CVTerminal true s → CVDone s := by
  intro s hs hterm
  have hclosed : cvClosedB true = true := by decide +kernel
  have hmem : member s (cvReachList true) = true := cvReach_mem true hclosed s hs
  have hsreach : s ∈ cvReachList true :=
    (member_eq_true_iff s (cvReachList true)).mp hmem
  have hsafe : cvSafeB true = true := by decide +kernel
  have hall := List.all_eq_true.mp hsafe s hsreach
  have htermEmpty : (cvSucc true s).isEmpty = true := by
    unfold CVTerminal at hterm
    simp [hterm]
  rw [htermEmpty] at hall
  simp at hall
  exact hall

/-! ### (B) Read-write lock: upgrade deadlock and exclusion invariant -/

inductive RWOp where
  | rlock
  | runlock
  | wlock
  | wunlock
  | upgrade
  deriving DecidableEq, Repr

structure RWState where
  readers : List Nat
  writer : Option Nat
  pcs : List Nat
  deriving DecidableEq, Repr

def rwInitial (n : Nat) : RWState :=
  { readers := [], writer := none, pcs := List.replicate n 0 }

def rwNextOp (progs : List (List RWOp)) (i : Nat) (s : RWState) : Option RWOp :=
  match progs[i]?, s.pcs[i]? with
  | some prog, some pc => prog[pc]?
  | _, _ => none

def rwStepThread (progs : List (List RWOp)) (i : Nat) (s : RWState) : Option RWState :=
  match rwNextOp progs i s with
  | none => none
  | some op =>
      let pc := s.pcs.getD i 0
      let pcs' := s.pcs.set i (pc + 1)
      match op with
      | RWOp.rlock =>
          if s.writer = none ∧ member i s.readers = false then
            some { s with readers := i :: s.readers, pcs := pcs' }
          else none
      | RWOp.runlock =>
          if member i s.readers = true then
            some { s with readers := s.readers.filter (fun x => decide (x ≠ i)), pcs := pcs' }
          else none
      | RWOp.wlock =>
          if s.writer = none ∧ s.readers = [] then
            some { s with writer := some i, pcs := pcs' }
          else none
      | RWOp.wunlock =>
          if s.writer = some i then
            some { s with writer := none, pcs := pcs' }
          else none
      | RWOp.upgrade =>
          if s.writer = none ∧ s.readers = [i] then
            some { s with readers := [], writer := some i, pcs := pcs' }
          else none

def rwSucc (progs : List (List RWOp)) (s : RWState) : List RWState :=
  (List.range progs.length).filterMap (fun i => rwStepThread progs i s)

def rwStep (progs : List (List RWOp)) (s t : RWState) : Bool :=
  member t (rwSucc progs s)

inductive RWReach (progs : List (List RWOp)) : RWState → Prop where
  | init : RWReach progs (rwInitial progs.length)
  | step {s t : RWState} :
      RWReach progs s → rwStep progs s t = true → RWReach progs t

def rwDone (progs : List (List RWOp)) (s : RWState) : Bool :=
  (List.range progs.length).all (fun i =>
    s.pcs.getD i 0 == (progs.getD i []).length)

def rwUnfinished (progs : List (List RWOp)) (s : RWState) : Bool :=
  !(rwDone progs s)

def rwReachList (progs : List (List RWOp)) : List RWState :=
  reachFix (rwSucc progs) 512 [rwInitial progs.length]

def rwClosedB (progs : List (List RWOp)) : Bool :=
  (rwReachList progs).all (fun s =>
    (rwSucc progs s).all (fun t => member t (rwReachList progs)))

def rwSafeB (progs : List (List RWOp)) : Bool :=
  (rwReachList progs).all (fun s =>
    !(s.writer.isSome && !s.readers.isEmpty) &&
    (!(rwSucc progs s).isEmpty ||
      (rwDone progs s && s.writer.isNone && s.readers.isEmpty)))

def RWExclusive (s : RWState) : Prop :=
  s.writer = none ∨ s.readers = []

theorem rwStepThread_preserves_exclusive (progs : List (List RWOp)) (i : Nat)
    (s t : RWState) (hstep : rwStepThread progs i s = some t)
    (hprev : RWExclusive s) : RWExclusive t := by
  unfold rwStepThread at hstep
  cases hnext : rwNextOp progs i s with
  | none => simp [hnext] at hstep
  | some op =>
      simp only [hnext] at hstep
      cases op with
      | rlock =>
          by_cases hc : s.writer = none ∧ member i s.readers = false
          · rw [ite_eq_left hc] at hstep
            have ht : { readers := i :: s.readers, writer := s.writer,
                        pcs := s.pcs.set i (s.pcs.getD i 0 + 1) } = t :=
              Option.some.inj hstep
            rw [← ht]
            exact Or.inl hc.1
          · rw [ite_eq_right hc] at hstep
            simp at hstep
      | runlock =>
          by_cases hc : member i s.readers = true
          · rw [ite_eq_left hc] at hstep
            have ht : { readers := s.readers.filter (fun x => decide (x ≠ i)),
                        writer := s.writer,
                        pcs := s.pcs.set i (s.pcs.getD i 0 + 1) } = t :=
              Option.some.inj hstep
            rw [← ht]
            cases hprev with
            | inl hw => exact Or.inl hw
            | inr hr => exact Or.inr (by simp [hr])
          · rw [ite_eq_right hc] at hstep
            simp at hstep
      | wlock =>
          by_cases hc : s.writer = none ∧ s.readers = []
          · rw [ite_eq_left hc] at hstep
            have ht : { readers := s.readers, writer := some i,
                        pcs := s.pcs.set i (s.pcs.getD i 0 + 1) } = t :=
              Option.some.inj hstep
            rw [← ht]
            exact Or.inr hc.2
          · rw [ite_eq_right hc] at hstep
            simp at hstep
      | wunlock =>
          by_cases hc : s.writer = some i
          · rw [ite_eq_left hc] at hstep
            have ht : { readers := s.readers, writer := none,
                        pcs := s.pcs.set i (s.pcs.getD i 0 + 1) } = t :=
              Option.some.inj hstep
            rw [← ht]
            exact Or.inl rfl
          · rw [ite_eq_right hc] at hstep
            simp at hstep
      | upgrade =>
          by_cases hc : s.writer = none ∧ s.readers = [i]
          · rw [ite_eq_left hc] at hstep
            have ht : { readers := [], writer := some i,
                        pcs := s.pcs.set i (s.pcs.getD i 0 + 1) } = t :=
              Option.some.inj hstep
            rw [← ht]
            exact Or.inr rfl
          · rw [ite_eq_right hc] at hstep
            simp at hstep

theorem rwReach_invariant (progs : List (List RWOp)) :
    ∀ s, RWReach progs s → RWExclusive s := by
  intro s hs
  induction hs with
  | init => exact Or.inl rfl
  | @step s t hprev hstep ih =>
      have hstepMember : t ∈ rwSucc progs s :=
        (member_eq_true_iff t (rwSucc progs s)).mp hstep
      unfold rwSucc at hstepMember
      rw [List.mem_filterMap] at hstepMember
      rcases hstepMember with ⟨i, hi, hstepThread⟩
      exact rwStepThread_preserves_exclusive progs i s t hstepThread ih

/-- Any reachable state with a writer has no readers, and there is at most
    one writer thread. -/
theorem rwlock_exclusive_no_concurrent_write (progs : List (List RWOp)) :
    (∀ s, RWReach progs s → ∀ tid, s.writer = some tid → s.readers = []) ∧
    (∀ s, RWReach progs s → ∀ a b, s.writer = some a → s.writer = some b → a = b) := by
  constructor
  · intro s hs tid hw
    have hinv := rwReach_invariant progs s hs
    cases hinv with
    | inl hn => rw [hw] at hn; cases hn
    | inr hr => exact hr
  · intro s hs a b ha hb
    rw [ha] at hb
    exact Option.some.inj hb

def upgradeProgram : List RWOp :=
  [RWOp.rlock, RWOp.upgrade, RWOp.wunlock]

def upgradeProgs : List (List RWOp) :=
  [upgradeProgram, upgradeProgram]

/-- Two threads that both acquire shared read locks and then attempt an
    upgrade reach a terminal deadlock state. -/
theorem rwlock_upgrade_deadlock_reachable :
    ∃ s : RWState,
      RWReach upgradeProgs s ∧ rwSucc upgradeProgs s = [] ∧
        rwUnfinished upgradeProgs s = true ∧
          s.readers = [1, 0] ∧ s.writer = none ∧ s.pcs = [1, 1] := by
  let s1 : RWState :=
    { readers := [0], writer := none, pcs := [1, 0] }
  let s2 : RWState :=
    { readers := [1, 0], writer := none, pcs := [1, 1] }
  have h1 : rwStep upgradeProgs (rwInitial upgradeProgs.length) s1 = true := by decide
  have h2 : rwStep upgradeProgs s1 s2 = true := by decide
  have hr : RWReach upgradeProgs s2 :=
    RWReach.step (RWReach.step RWReach.init h1) h2
  refine ⟨s2, hr, ?_, ?_, rfl, rfl, rfl⟩
  · decide
  · decide

/-! ### (C) Delivery guarantees: persistent deduplication vs eviction -/

inductive DedupOp where
  | deliver (id : Nat)
  | evict (id : Nat)
  deriving DecidableEq, Repr

structure DedupState where
  inbox : List Nat
  effects : List Nat
  deriving DecidableEq, Repr

def dedupInitial : DedupState :=
  { inbox := [], effects := [] }

def dedupStep (s : DedupState) (op : DedupOp) : DedupState :=
  match op with
  | DedupOp.deliver id =>
      if member id s.inbox then s
      else { inbox := id :: s.inbox, effects := id :: s.effects }
  | DedupOp.evict id =>
      { s with inbox := s.inbox.filter (fun x => decide (x ≠ id)) }

def runDedupFrom (s : DedupState) (ops : List DedupOp) : DedupState :=
  ops.foldl (fun st op => dedupStep st op) s

def runDedup (ops : List DedupOp) : DedupState :=
  runDedupFrom dedupInitial ops

def countId (id : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = id then 1 else 0) + countId id xs

def isDeliver : DedupOp → Bool
  | DedupOp.deliver _ => true
  | DedupOp.evict _ => false

abbrev DedupPersistent (ops : List DedupOp) : Prop :=
  ops.all isDeliver = true

def dedupAtMostOnceB (ops : List DedupOp) : Bool :=
  let s := runDedup ops
  s.effects.all (fun id => decide (countId id s.effects ≤ 1))

theorem dedupInitial_invariant :
    ∀ id : Nat,
      countId id dedupInitial.effects ≤ 1 ∧
        (id ∈ dedupInitial.inbox ↔ countId id dedupInitial.effects = 1) := by
  intro id
  simp [dedupInitial, countId]

theorem deliver_preserves_dedup_invariant (s : DedupState) (id : Nat)
    (hinv : ∀ x : Nat,
      countId x s.effects ≤ 1 ∧
        (x ∈ s.inbox ↔ countId x s.effects = 1)) :
    ∀ x : Nat,
      countId x (dedupStep s (DedupOp.deliver id)).effects ≤ 1 ∧
        (x ∈ (dedupStep s (DedupOp.deliver id)).inbox ↔
          countId x (dedupStep s (DedupOp.deliver id)).effects = 1) := by
  intro x
  by_cases hin : id ∈ s.inbox
  · have hmem : member id s.inbox = true := (member_eq_true_iff id s.inbox).mpr hin
    have hsame : dedupStep s (DedupOp.deliver id) = s := by
      simp [dedupStep, hmem]
    rw [hsame]
    exact hinv x
  · have hmem : member id s.inbox = false := by
      cases h : member id s.inbox with
      | false => rfl
      | true => exact absurd ((member_eq_true_iff id s.inbox).mp h) hin
    have hstep : dedupStep s (DedupOp.deliver id) =
        { inbox := id :: s.inbox, effects := id :: s.effects } := by
      simp [dedupStep, hmem]
    have hidZero : countId id s.effects = 0 := by
      have h := (hinv id).2
      have hnot1 : countId id s.effects ≠ 1 := by
        intro hc
        exact hin (h.mpr hc)
      have hle := (hinv id).1
      omega
    rw [hstep]
    by_cases hx : x = id
    · subst hx
      simp [countId, hidZero]
    · have hxne' : id ≠ x := Ne.symm hx
      have hcount : countId x (id :: s.effects) = countId x s.effects := by
        simp [countId, hxne']
      have hmem' : (x ∈ id :: s.inbox) ↔ x ∈ s.inbox := by
        simp [hx]
      rw [hcount, hmem']
      exact hinv x

theorem dedup_deliver_only_invariant (ops : List DedupOp)
    (hpers : DedupPersistent ops) :
    ∀ id : Nat,
      countId id (runDedup ops).effects ≤ 1 ∧
        (id ∈ (runDedup ops).inbox ↔ countId id (runDedup ops).effects = 1) := by
  have hfrom : ∀ (s : DedupState) (rest : List DedupOp),
      DedupPersistent rest →
      (∀ x : Nat,
        countId x s.effects ≤ 1 ∧
          (x ∈ s.inbox ↔ countId x s.effects = 1)) →
      ∀ x : Nat,
        countId x (runDedupFrom s rest).effects ≤ 1 ∧
          (x ∈ (runDedupFrom s rest).inbox ↔ countId x (runDedupFrom s rest).effects = 1) := by
    intro s rest
    induction rest generalizing s with
    | nil =>
        intro _ hinv
        exact hinv
    | cons op tail ih =>
        intro hrest hinv
        have hopDeliver : isDeliver op = true :=
          List.all_eq_true.mp hrest op (by simp)
        cases op with
        | evict id =>
            simp [isDeliver] at hopDeliver
        | deliver id =>
            have htail : DedupPersistent tail := by
              unfold DedupPersistent at hrest ⊢
              simp at hrest ⊢
              exact hrest.2
            have hinv' := deliver_preserves_dedup_invariant s id hinv
            have hstep : runDedupFrom s (DedupOp.deliver id :: tail) =
                runDedupFrom (dedupStep s (DedupOp.deliver id)) tail := by
              rfl
            rw [hstep]
            exact ih (dedupStep s (DedupOp.deliver id)) htail hinv'
  exact hfrom dedupInitial ops hpers dedupInitial_invariant

/-- Without eviction, persistent inbox deduplication executes each event at
    most once. -/
theorem persistent_dedup_at_most_once (ops : List DedupOp)
    (hpers : DedupPersistent ops) :
    ∀ id : Nat,
      countId id (runDedup ops).effects ≤ 1 ∧
        (id ∈ (runDedup ops).inbox ↔ countId id (runDedup ops).effects = 1) :=
  dedup_deliver_only_invariant ops hpers

/-- With eviction, replaying an evicted event duplicates its effect. -/
theorem evicted_dedup_allows_duplicate :
    let ops : List DedupOp :=
      [DedupOp.deliver 0, DedupOp.evict 0, DedupOp.deliver 0]
    countId 0 (runDedup ops).effects = 2 ∧
      dedupAtMostOnceB ops = false := by
  decide

end GenSync
