namespace Delivery

inductive Phase where
  | absent | callback | outbox | pending | ack | lost
  deriving BEq, DecidableEq

inductive Outcome where
  | ok | crash | retry | drop
  deriving BEq, DecidableEq

inductive Cmd where
  | sql (op : TraceWitness.Op)
  | enqueue (j : Nat) | recover (j : Nat)
  | publish (j : Nat) (choices : List Outcome)
  | once (j : Nat) (choices : List Outcome)
  | attempt (j : Nat) (choices : List Outcome)
  deriving BEq

structure State where
  todo : List (List Cmd)
  core : TraceWitness.State
  mode : Phase
  queue : List Phase
  effects : List Nat
  deltas : List (List Int) := []
  staged : List Nat := []
  saves : List (List Nat) := []

def initial (tasks : List (List Cmd)) (db : List Int) (mode : Phase) (jobs : Nat)
    (deltas : List (List Int) := []) : State :=
  { todo := tasks, mode := mode, queue := List.replicate jobs .absent, deltas := deltas,
    effects := List.replicate jobs 0,
    core := { (TraceWitness.initial (List.replicate tasks.length []) 0 []) with db := db } }

def put (q : List Phase) (j : Nat) (p : Phase) : Option (List Phase) := do
  guard (q[j]? == some .absent)
  return q.set j p

def effect (once : Bool) (count : Nat) (result : Outcome) : Nat :=
  if result == .ok || result == .crash then
    if once && count > 0 then count else count + 1
  else count

theorem onceBound (results : List Outcome) (n : Nat) (h : n <= 1) :
    results.foldl (effect true) n <= 1 := by
  induction results generalizing n with
  | nil => exact h
  | cons r rs ih =>
    apply ih
    cases n with
    | zero => cases r <;> decide
    | succ n => have : n = 0 := by omega
                subst n
                cases r <;> decide

def nextPhase (p : Phase) (r : Outcome) : Phase :=
  if p != .pending then p else
    if r == .ok then .ack else if r == .drop then .lost else .pending

-- One published job, with the same phase and effect functions as step.
-- Project a caught body exception onto the effect/acknowledgement model.
def bodyFailure (committed : Bool) : Outcome := if committed then .crash else .retry

theorem bodyFailureRetry (committed : Bool) :
    nextPhase .pending (bodyFailure committed) = .pending ∧
    effect true (effect true 0 (bodyFailure committed)) .ok = 1 ∧
    effect false (effect false 0 (bodyFailure committed)) .ok =
      (if committed then 2 else 1) := by
  cases committed <;> decide

def retryPrefix : Nat → List Outcome → List Outcome
  | 0, _ | _, [] => []
  | n+1, r :: rs => r :: (if r == .ok then [] else retryPrefix n rs)

theorem retryBound (fuel : Nat) (xs : List Outcome) :
    (retryPrefix fuel xs).length ≤ fuel := by
  induction fuel generalizing xs with
  | zero => simp [retryPrefix]
  | succ n ih =>
    cases xs with
    | nil => simp [retryPrefix]
    | cons r rs =>
      by_cases h : r == .ok
      · simp [retryPrefix, h]
      · simpa [retryPrefix, h] using ih rs

theorem retryResume (prior : List Bool) (fuel : Nat) (rest : List Outcome) :
    retryPrefix (prior.length + fuel) (prior.map bodyFailure ++ rest) =
      prior.map bodyFailure ++ retryPrefix fuel rest := by
  induction prior with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, List.map_cons, List.cons_append, retryPrefix]
    have ne : (bodyFailure b == .ok) = false := by cases b <;> rfl
    simp [ne, ih]

theorem resumedEffectBound (prior : List Bool) (fuel : Nat) (rest : List Outcome) :
    (retryPrefix fuel rest).foldl (effect true)
      ((prior.map bodyFailure).foldl (effect true) 0) ≤ 1 :=
  onceBound _ _ (onceBound _ _ (by decide))

-- Each flag denotes a transaction that commits (true) or rolls back (false).
-- Only a commit consumes the current retry and advances its attempt counter.
def retryStarts : List Bool → Nat → List Outcome → List Outcome
  | [], _, _ | _, 0, _ | _, _, [] => []
  | false :: ts, n+1, r :: rs => retryStarts ts (n+1) (r :: rs)
  | true :: ts, n+1, r :: rs =>
    r :: (if r == .ok then [] else retryStarts ts n rs)

theorem retryStartsAtomic (ts : List Bool) (fuel : Nat) (rs : List Outcome) :
    retryStarts ts fuel rs = retryPrefix (min fuel (ts.count true)) rs := by
  induction ts generalizing fuel rs with
  | nil => simp [retryStarts, retryPrefix]
  | cons b ts ih =>
    cases fuel with
    | zero => simp [retryStarts, retryPrefix]
    | succ n =>
      cases rs with
      | nil =>
        cases min (n+1) ((b :: ts).count true) <;> simp [retryStarts, retryPrefix]
      | cons r rs =>
        cases b
        · simp [retryStarts, ih]
        · simp [retryStarts, ih, Nat.succ_min_succ, retryPrefix]

-- One SQLite transaction commits both the effect and the delivery phase.
def commitAttempt (s : Phase × Nat) (r : Outcome) : Phase × Nat :=
  (nextPhase s.1 r, effect true s.2 r)

def interruptedDelivery : List Bool → Nat → List Outcome → Phase × Nat → Phase × Nat
  | [], _, _, s | _, 0, _, s | _, _, [], s => s
  | false :: ts, n+1, r :: rs, s => interruptedDelivery ts (n+1) (r :: rs) s
  | true :: ts, n+1, r :: rs, s =>
    let t := commitAttempt s r
    if r == .ok then t else interruptedDelivery ts n rs t

theorem interruptedDeliveryExact (ts : List Bool) (fuel : Nat) (rs : List Outcome)
    (s : Phase × Nat) :
    interruptedDelivery ts fuel rs s =
      (retryPrefix (min fuel (ts.count true)) rs).foldl commitAttempt s := by
  rw [← retryStartsAtomic]
  induction ts generalizing fuel rs s with
  | nil => simp [interruptedDelivery, retryStarts]
  | cons b ts ih =>
    cases fuel with
    | zero => simp [interruptedDelivery, retryStarts]
    | succ n =>
      cases rs with
      | nil => simp [interruptedDelivery, retryStarts]
      | cons r rs =>
        cases b
        · simp [interruptedDelivery, retryStarts, ih]
        · by_cases h : r == .ok <;> simp [interruptedDelivery, retryStarts, h, ih]

def retryProgram (limit : Nat) (plans : List (List Outcome)) : List Cmd :=
  (List.range plans.length).map Cmd.enqueue ++
    (List.range plans.length).flatMap fun j =>
      (retryPrefix (limit+1) (plans[j]?.getD [])).map fun r => Cmd.once j [r]

def stream (r : Nat -> Outcome) : Nat -> Prod Phase Nat
  | 0 => (.pending, 0)
  | n+1 =>
    let (p,c) := stream r n
    (nextPhase p (r n), if p == .pending then effect true c (r n) else c)

theorem beforeSuccess (r : Nat -> Outcome) (k : Nat)
    (h : forall i, i < k -> r i = .retry ∨ r i = .crash) :
    stream r k = (.pending,0) ∨ stream r k = (.pending,1) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    rcases prev with a | a <;> rcases h k (by omega) with b | b <;>
      (rw [stream, a, b]; decide)

theorem stableAck (r : Nat -> Outcome) (k : Nat)
    (h : forall i, i < k -> r i = .retry ∨ r i = .crash)
    (ok : r k = .ok) (n : Nat) (later : k < n) :
    stream r n = (.ack,1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = k
    . subst n
      rcases beforeSuccess r k h with a | a <;> (rw [stream, a, ok]; rfl)
    . rw [stream, ih (by omega)]; rfl

abbrev Tick := Option (Nat × Outcome)

def completionOrder : List Tick → List (Nat × Nat)
  | [] => []
  | some (a,.ok) :: some (b,.ok) :: rest => (b,2) :: (a,1) :: completionOrder rest
  | some (a,.ok) :: rest | some (a,.drop) :: rest => (a,1) :: completionOrder rest
  | _ :: rest => completionOrder rest

-- An idle tick is a stutter for the selected published job.
def localOutcome (job : Nat) (tick : Tick) : Outcome :=
  match tick with
  | some (j,r) => if job = j then r else .retry
  | none => .retry

def succeeds (events : Nat → Tick) (job : Nat) : Prop :=
  ∃ k, (∀ i, i < k → localOutcome job (events i) = .retry ∨
    localOutcome job (events i) = .crash) ∧ localOutcome job (events k) = .ok

theorem jointStableAck (events : Nat → Tick) (jobs : List Nat)
    (fair : ∀ j ∈ jobs, succeeds events j) :
    ∃ bound, ∀ n ≥ bound, ∀ j ∈ jobs,
      stream (fun i => localOutcome j (events i)) n = (.ack,1) := by
  induction jobs with
  | nil => exact ⟨0, by simp⟩
  | cons j js ih =>
    obtain ⟨k, before, success⟩ := fair j (by simp)
    obtain ⟨b, tail⟩ := ih (fun x hx => fair x (by simp [hx]))
    refine ⟨max (k+1) b, ?_⟩
    intro n hn x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact stableAck _ k before success n (by omega)
    · exact tail n (by omega) x mem

def rotation (plans : List (List Outcome)) (i : Nat) : Tick :=
  let j := i % plans.length
  let xs := plans[j]?.getD []
  xs[i / plans.length]?.map (fun r => (j,r))

theorem rotationService (plans : List (List Outcome)) (j k : Nat)
    (slot : j < plans.length) (r : Outcome)
    (available : (plans[j]?.getD [])[k]? = some r) :
    rotation plans (j + k * plans.length) = some (j,r) ∧
    j + k * plans.length < (k+1) * plans.length := by
  constructor
  · simp [rotation, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt slot,
      Nat.add_mul_div_right _ _ (show 0 < plans.length by omega),
      Nat.div_eq_of_lt slot, available]
  · rw [Nat.succ_mul]; omega

theorem rotationDeadline (plans : List (List Outcome)) (j k : Nat)
    (slot : j < plans.length)
    (prior : ∀ r < k, (plans[j]?.getD [])[r]? = some .retry ∨
      (plans[j]?.getD [])[r]? = some .crash)
    (ok : (plans[j]?.getD [])[k]? = some .ok)
    (n : Nat) (due : j + k * plans.length < n) :
    stream (fun i => localOutcome j (rotation plans i)) n = (.ack,1) := by
  apply stableAck _ (j + k * plans.length) _ _ n due
  · intro i lt
    by_cases hit : i % plans.length = j
    · have earlier : i / plans.length < k := by
        apply Nat.lt_of_not_ge
        intro h
        have ge := Nat.mul_le_mul_left plans.length h
        have eq := Nat.mod_add_div i plans.length
        rw [Nat.mul_comm k] at lt
        omega
      rcases prior _ earlier with a | a <;> simp [rotation, hit, a, localOutcome]
    · unfold rotation
      cases h : (plans[i % plans.length]?.getD [])[i / plans.length]? <;>
        simp [h, localOutcome, Ne.symm hit]
  · simp [(rotationService plans j k slot .ok ok).1, localOutcome]

abbrev Batch := List Nat × Outcome

def requeue (j : Nat) (r : Outcome) : List Nat :=
  if r == .retry || r == .crash then [j] else []

def fifoHeads : List Nat → List Batch → List Nat
  | _, [] => []
  | q, (arrivals,r) :: rest =>
    match q ++ arrivals with
    | [] => []
    | j :: tail => j :: fifoHeads (tail ++ requeue j r) rest

abbrev DiskQueue := Option Nat × List Nat

-- Per-job state after a successful deduplicated delivery.
def completeOnce (s : Nat → Phase × Nat) (j : Nat) : Nat → Phase × Nat :=
  fun i => if i = j ∧ (s i).1 = .pending then
    (nextPhase (s i).1 .ok, effect true (s i).2 .ok) else s i

theorem independentCompletions (s : Nat → Phase × Nat) (a b : Nat) (distinct : a ≠ b) :
    completeOnce (completeOnce s a) b = completeOnce (completeOnce s b) a := by
  funext i
  by_cases ha : i = a
  · subst i
    simp [completeOnce, distinct]
  · simp [completeOnce, ha]

abbrev Epochs := Nat → Nat

def supersede (epochs : Epochs) (slot : Nat) : Epochs :=
  fun s => if s = slot then epochs s + 1 else epochs s

def ownsClaim (epochs : Epochs) (claims : Nat → Option Nat)
    (slot token job : Nat) : Prop :=
  epochs slot = token ∧ claims slot = some job

theorem rejectStale (epochs : Epochs) (slot : Nat) (later : List Nat)
    (claims : Nat → Option Nat) (job : Nat) :
    ¬ ownsClaim (later.foldl supersede (supersede epochs slot)) claims slot (epochs slot) job := by
  have monotone (e : Epochs) (xs : List Nat) : e slot ≤ xs.foldl supersede e slot := by
    induction xs generalizing e with
    | nil => exact Nat.le_refl _
    | cons s rest ih =>
      apply Nat.le_trans _ (ih (supersede e s))
      simp [supersede]; split <;> omega
  have bound := monotone (supersede epochs slot) later
  simp only [supersede, ↓reduceIte] at bound
  intro h
  exact Nat.ne_of_gt bound h.1

theorem otherWorker (epochs : Epochs) (slot other : Nat) (distinct : other ≠ slot) :
    supersede epochs slot other = epochs other := by simp [supersede, distinct]

def restart : DiskQueue → DiskQueue
  | (none,q) => (none,q)
  | (some j,q) => (none,q ++ [j])

theorem restartTwice (s : DiskQueue) : restart (restart s) = restart s := by
  obtain ⟨claim,q⟩ := s
  cases claim <;> rfl

def afterDispatch (j : Nat) (q : List Nat) : Outcome → DiskQueue
  | .crash => (some j,q)
  | .retry => (none,q ++ [j])
  | _ => (none,q)

theorem restoredOrder (j : Nat) (q : List Nat) (r : Outcome) :
    restart (afterDispatch j q r) = (none,q ++ requeue j r) := by
  cases r <;> simp [afterDispatch, restart, requeue] <;> decide

def diskReplay : DiskQueue → List Batch → List Nat × List Nat
  | s, [] => ([],(restart s).2)
  | s, (arrivals,r) :: rest =>
    match (restart s).2 ++ arrivals with
    | [] => ([],[])
    | j :: tail =>
      let later := diskReplay (afterDispatch j tail r) rest
      (j :: later.1,later.2)

theorem restartPreservesHeads (s : DiskQueue) (xs : List Batch) :
    (diskReplay s xs).1 = fifoHeads (restart s).2 xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons batch rest ih =>
    obtain ⟨arrivals,r⟩ := batch
    rw [diskReplay, fifoHeads]
    cases h : (restart s).2 ++ arrivals <;> simp [ih, restoredOrder]

-- Later arrivals and retrying predecessors cannot move ahead of a queued job.
theorem fifoService (ahead behind : List Nat) (j : Nat) (batches : List Batch)
    (enough : ahead.length < batches.length) :
    (fifoHeads (ahead ++ j :: behind) batches)[ahead.length]? = some j := by
  induction ahead generalizing behind batches with
  | nil =>
    cases batches with
    | nil => simp at enough
    | cons batch rest => cases batch; rfl
  | cons a tail ih =>
    cases batches with
    | nil => simp at enough
    | cons batch rest =>
      obtain ⟨arrivals,r⟩ := batch
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at enough
      simpa [fifoHeads, List.append_assoc] using
        ih (behind ++ arrivals ++ requeue a r) rest enough

theorem fifoRetry (j : Nat) (tail arrivals : List Nat) (r : Outcome)
    (retry : r = .retry ∨ r = .crash) (rest : List Batch)
    (enough : (tail ++ arrivals).length < rest.length) :
    (fifoHeads (j :: tail) ((arrivals,r) :: rest))[(tail ++ arrivals).length+1]? = some j := by
  have back : requeue j r = [j] := by rcases retry with h | h <;> subst r <;> rfl
  simpa [fifoHeads, back] using fifoService (tail ++ arrivals) [] j rest enough

def fifoProgram (batches : List Batch) : List Cmd :=
  ((fifoHeads [] batches).zip batches).flatMap fun (j,arrivals,r) =>
    arrivals.map Cmd.enqueue ++ [.once j [r]]

inductive Budget where
  | waiting (failures idle : Nat)
  | settled
  | exceeded
  deriving DecidableEq

def charge (j w f : Nat) (b : Budget) (tick : Tick) : Budget :=
  match b with
  | .waiting failed idle =>
    if tick.map Prod.fst = some j then
      match localOutcome j tick with
      | .ok => .settled
      | .drop => .exceeded
      | _ => if failed < f then .waiting (failed+1) 0 else .exceeded
    else if idle + 1 < w then .waiting failed (idle+1) else .exceeded
  | _ => b

def monitor (events : Nat → Tick) (j w f : Nat) : Nat → Budget
  | 0 => .waiting 0 0
  | n+1 => charge j w f (monitor events j w f n) (events n)

theorem monitorInv (e : Nat → Tick) (j w f : Nat) (pos : 0 < w) (n : Nat) :
    match monitor e j w f n with
    | .waiting a b => a ≤ f ∧ b < w ∧ n ≤ a*w+b ∧
        ∀ i < n, localOutcome j (e i) = .retry ∨ localOutcome j (e i) = .crash
    | .settled => stream (fun i => localOutcome j (e i)) n = (.ack,1)
    | .exceeded => True := by
  induction n with
  | zero => simp [monitor, pos]
  | succ n ih =>
    rw [monitor]
    cases h : monitor e j w f n with
    | exceeded => trivial
    | settled =>
      rw [h] at ih
      change stream _ n = (.ack,1) at ih
      change stream _ (n+1) = (.ack,1)
      rw [stream, ih]; rfl
    | waiting a b =>
      rw [h] at ih
      obtain ⟨limit,gap,elapsed,prev⟩ := ih
      have extend (x : localOutcome j (e n) = .retry ∨ localOutcome j (e n) = .crash) :
          ∀ i < n+1, localOutcome j (e i) = .retry ∨ localOutcome j (e i) = .crash := by
        intro i lt
        by_cases eq : i = n
        · exact eq.symm ▸ x
        · exact prev i (by omega)
      simp only [charge]
      by_cases hit : (e n).map Prod.fst = some j
      · rw [ite_eq_left hit]
        cases r : localOutcome j (e n) with
        | ok => exact stableAck _ n prev r (n+1) (by omega)
        | drop => trivial
        | retry | crash =>
          by_cases room : a < f
          · simp only [ite_eq_left room]
            exact ⟨by omega,pos,by rw [Nat.succ_mul]; omega,extend (by simp [r])⟩
          · simp [room]
      · rw [ite_eq_right hit]
        have idle : localOutcome j (e n) = .retry := by
          cases he : e n with
          | none => rfl
          | some p =>
            simp [he] at hit
            simp [localOutcome, Ne.symm hit]
        by_cases room : b+1 < w
        · rw [ite_eq_left room]
          exact ⟨limit,room,by omega,extend (.inl idle)⟩
        · simp [room]

theorem deliveryDeadline (e : Nat → Tick) (j w f : Nat) (pos : 0 < w)
    (n : Nat) (due : (f+1)*w ≤ n) (within : monitor e j w f n ≠ .exceeded) :
    stream (fun i => localOutcome j (e i)) n = (.ack,1) := by
  have inv := monitorInv e j w f pos n
  cases h : monitor e j w f n with
  | exceeded => exact False.elim (within h)
  | settled => rw [h] at inv; exact inv
  | waiting a b =>
    rw [h] at inv
    obtain ⟨le,gap,elapsed,_⟩ := inv
    have := Nat.mul_le_mul_right w le
    rw [Nat.succ_mul] at due
    omega

theorem ackRequiresSuccess (r : Nat -> Outcome) (n : Nat)
    (ack : (stream r n).1 = .ack) : Exists fun i => i < n ∧ r i = .ok := by
  induction n with
  | zero => cases ack
  | succ n ih =>
    have prior : nextPhase (stream r n).1 (r n) = .ack := ack
    have stepAck : forall p x, nextPhase p x = .ack -> p = .ack ∨ x = .ok := by
      intro p x
      cases p <;> cases x <;> decide
    rcases stepAck _ _ prior with prev | ok
    . obtain ⟨i,lt,h⟩ := ih prev
      exact ⟨i, by omega, h⟩
    . exact ⟨n, by omega, ok⟩

theorem endlessRetry (n : Nat) : stream (fun _ => .retry) n = (.pending,0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stream, ih]; rfl

theorem endlessCrash (n : Nat) : stream (fun _ => .crash) (n+1) = (.pending,1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stream, ih]; rfl

theorem permanentDrop (r : Nat -> Outcome) (k : Nat)
    (h : forall i, i < k -> r i = .retry ∨ r i = .crash)
    (drop : r k = .drop) (n : Nat) (later : k < n) :
    (stream r n).1 = .lost := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : n = k
    . subst n
      rcases beforeSuccess r k h with a | a <;> (rw [stream, a, drop]; rfl)
    . have prev := ih (by omega)
      rw [stream]
      cases e : stream r n with
      | mk p c =>
        rw [e] at prev
        change p = .lost at prev
        subst p
        rfl

def post (db delta : List Int) := List.zipWith (· + ·) db delta

def fileView (file : Nat) : List Nat → List Int → List Int
  | p :: ps, v :: vs =>
    if p = file then v :: fileView file ps vs else fileView file ps vs
  | _, _ => []

theorem filePosting (file : Nat) (routes : List Nat) (db delta : List Int) :
    fileView file routes (post db delta) =
      post (fileView file routes db) (fileView file routes delta) := by
  induction routes generalizing db delta with
  | nil => rfl
  | cons p ps ih =>
    cases db <;> cases delta <;> by_cases h : p = file <;>
      simp [fileView, h, post, List.zipWith] <;> exact ih _ _

theorem postingsCommute (db a b : List Int) :
    post (post db a) b = post (post db b) a := by
  induction db generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    cases a <;> cases b <;> simp [post, List.zipWith, Int.add_right_comm]
    exact ih _ _

theorem postingPermutation (db : List Int) {xs ys : List (List Int)} (h : xs.Perm ys) :
    xs.foldl post db = ys.foldl post db := by
  induction h generalizing db with
  | nil => rfl
  | cons a _ ih => exact ih (post db a)
  | swap a b rest => simp only [List.foldl_cons]; rw [postingsCommute db b a]
  | trans _ _ ih₁ ih₂ => exact (ih₁ db).trans (ih₂ db)

theorem postingSum (db delta : List Int) (same : db.length = delta.length) :
    (post db delta).sum = db.sum + delta.sum := by
  induction db generalizing delta with
  | nil => cases delta <;> simp_all [post]
  | cons a xs ih =>
    cases delta with
    | nil => simp at same
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at same
      change ((a + b) :: post xs ys).sum = _
      rw [List.sum_cons, ih ys same, List.sum_cons, List.sum_cons]
      omega

def selectedSum (db : List Int) (cells : List Nat) : Int :=
  (cells.map fun i => db[i]?.getD 0).sum

theorem selectedPosting (db delta : List Int) (cells : List Nat)
    (same : db.length = delta.length) :
    selectedSum (post db delta) cells = selectedSum db cells + selectedSum delta cells := by
  have entry (i : Nat) : (post db delta)[i]?.getD 0 =
      db[i]?.getD 0 + delta[i]?.getD 0 := by
    induction db generalizing delta i with
    | nil => cases delta <;> simp_all [post]
    | cons x xs ih =>
      cases delta with
      | nil => simp at same
      | cons y ys =>
        cases i with
        | zero => rfl
        | succ i => exact ih ys (by simpa using same) i
  induction cells with
  | nil => simp [selectedSum]
  | cons i rest ih =>
    simp only [selectedSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [entry, ih]
    omega

theorem postingBalance (db : List Int) (allowed : List (List Int)) (cells : List Nat)
    (total : Int) (initialSum : selectedSum db cells = total)
    (safe : allowed.all (fun d => d.length == db.length && selectedSum d cells == 0) = true)
    (xs : List (List Int)) (valid : ∀ d ∈ xs, d ∈ allowed) (n : Nat) :
    selectedSum ((xs.take n).foldl post db) cells = total := by
  induction xs generalizing db n with
  | nil => simpa using initialSum
  | cons d ds ih =>
    cases n with
    | zero => simpa using initialSum
    | succ n =>
      have hd := List.all_eq_true.mp safe d (valid d (by simp))
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      have len : (post db d).length = db.length := by simp [post, hd.1]
      apply ih (post db d) _ _ (fun e he => valid e (by simp [he])) n
      · rw [selectedPosting _ _ _ hd.1.symm, initialSum, hd.2, Int.add_zero]
      · simpa only [len] using safe

def abortProducer (s : State) (i : Nat) (name : String) : State :=
  { s with todo := s.todo.set i [], core := TraceWitness.failWorker s.core i name,
           staged := if s.core.owner == some i then [] else s.staged,
           saves := if s.core.owner == some i then [] else s.saves }

theorem producerRollback (s : State) (i : Nat) (name : String) (h : s.core.owner = some i) :
    let t := abortProducer s i name
    t.staged = [] ∧ t.saves = [] ∧ t.queue = s.queue ∧ t.effects = s.effects ∧
      t.core.db = s.core.db ∧ t.core.owner = none := by
  simp [abortProducer, TraceWitness.failWorker, h]

theorem otherProducerFailure (s : State) (i : Nat) (name : String) (h : s.core.owner ≠ some i) :
    let t := abortProducer s i name
    t.staged = s.staged ∧ t.saves = s.saves ∧ t.core.pending = s.core.pending ∧
      t.core.owner = s.core.owner := by
  simp [abortProducer, TraceWitness.failWorker, h]

def step (s : State) (i : Nat) (out : Option Outcome) : Option State := do
  let cmd :: rest <- s.todo[i]? | none
  let t := {s with todo := s.todo.set i rest}
  match cmd with
  | .sql op =>
    guard out.isNone
    if let .fault name := op then return abortProducer s i name
    let core <- TraceWitness.step {s.core with todo := s.core.todo.set i [op]} i op
    let u := {t with core := core}
    match op with
    | .commit =>
      let q <- s.staged.foldlM (fun q j => put q j s.mode) s.queue
      return {u with staged := [], queue := q}
    | .rollback => return {u with staged := []}
    | .savepoint => return {u with saves := s.staged :: s.saves}
    | .release | .rollbackTo =>
      let saved :: tail := s.saves | none
      return {u with saves := tail, staged := if op == .release then s.staged else saved}
    | _ => return u
  | .enqueue j =>
    guard out.isNone
    if s.core.owner == some i then return {t with staged := j :: s.staged}
    guard s.core.owner.isNone
    let q <- put s.queue j .pending
    return {t with queue := q}
  | .recover j =>
    guard (out.isNone && s.queue[j]? == some .outbox)
    return {t with queue := s.queue.set j .pending}
  | .publish j choices =>
    let p <- s.queue[j]?
    guard (p != .absent)
    if p != s.mode then
      guard out.isNone
      return t
    let r <- out
    guard (choices.contains r)
    if r == .ok then return {t with queue := s.queue.set j .pending}
    guard (r == .crash)
    return {t with queue := s.queue.map (fun x => if x == .callback then .lost else x)}
  | .attempt j choices | .once j choices =>
    let p <- s.queue[j]?
    guard (p != .absent && p != .callback && p != .outbox)
    if p != .pending then
      guard out.isNone
      return t
    let r <- out
    guard (choices.contains r)
    let n <- s.effects[j]?
    let count := effect (cmd == .once j choices) n r
    let next := nextPhase p r
    let mut db := s.core.db
    if count > n && !s.deltas.isEmpty then
      let delta ← s.deltas[j]?
      guard (delta.length == db.length)
      db := post db delta
    return {t with queue := s.queue.set j next, effects := s.effects.set j count,
                   core := {s.core with db := db}}

def run : State -> List (Prod Nat (Option Outcome)) -> Option State
  | s, [] => some s
  | s, (i,r) :: rest => (step s i r).bind fun t => run t rest

def jobCmd : Cmd → Bool
  | .sql _ => false
  | _ => true

def jobOnly (s : State) := s.todo.all (fun ops => ops.all jobCmd)

theorem jobStep (s t : State) (i : Nat) (out : Option Outcome) (cells : List Nat)
    (jobs : jobOnly s = true)
    (safe : s.deltas.all (fun d => selectedSum d cells == 0) = true)
    (h : step s i out = some t) :
    jobOnly t = true ∧ t.deltas = s.deltas ∧ selectedSum t.core.db cells = selectedSum s.core.db cells := by
  cases hh : s.todo[i]? with
  | none => simp [step, hh] at h
  | some ops =>
    have good := List.all_eq_true.mp jobs ops (List.mem_of_getElem? hh)
    cases ops with
    | nil => simp [step, hh] at h
    | cons cmd rest =>
      simp only [List.all_cons, Bool.and_eq_true] at good
      have tail : (s.todo.set i rest).all (fun xs => xs.all jobCmd) = true := by
        apply List.all_eq_true.mpr
        intro xs hx
        rcases List.mem_or_eq_of_mem_set hx with old | eq
        case inl => exact List.all_eq_true.mp jobs xs old
        case inr => subst xs; exact good.2
      cases cmd <;> simp [jobCmd] at good
      all_goals
        simp [step, hh, Option.bind_eq_some_iff] at h
        repeat' first
          | (rcases h with ⟨a, h⟩)
          | split at h
          | simp [Option.bind_eq_some_iff] at h
        all_goals simp only [jobOnly, tail, true_and]
        all_goals
          rename_i d hd
          have zero := eq_of_beq (List.all_eq_true.mp safe d (List.mem_of_getElem? hd))
          have len : s.core.db.length = d.length := by
            by_cases he : d.length = s.core.db.length
            case pos => exact he.symm
            case neg => simp [guard, he] at a
          rw [selectedPosting _ _ _ len, zero, Int.add_zero]

theorem jobRunBalance (s t : State) (events : List (Nat × Option Outcome)) (cells : List Nat)
    (jobs : jobOnly s = true)
    (safe : s.deltas.all (fun d => selectedSum d cells == 0) = true)
    (h : run s events = some t) :
    selectedSum t.core.db cells = selectedSum s.core.db cells := by
  induction events generalizing s with
  | nil => simp [run] at h; subst t; rfl
  | cons event rest ih =>
    obtain ⟨i,r⟩ := event
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, ht⟩ := h
    obtain ⟨nextJobs, deltas, same⟩ := jobStep s u i r cells jobs safe hu
    exact (ih u nextJobs (by rw [deltas]; exact safe) ht).trans same

def outcomes : List (Option Outcome) := [none, some .ok, some .crash, some .retry, some .drop]

def everyNext (s : State) (check : State → Bool) : Bool :=
  (List.range s.todo.length).all fun i => outcomes.all fun r =>
    match step s i r with
    | none => true
    | some t => check t

theorem everyNext_sound {s t : State} {check : State → Bool} {i : Nat} {r : Option Outcome}
    (ok : everyNext s check = true) (h : step s i r = some t) : check t = true := by
  have bound : i < s.todo.length := by
    by_cases hi : i < s.todo.length
    · exact hi
    · have miss : s.todo[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hi)
      simp [step, miss] at h
  have mem : r ∈ outcomes := by
    cases r with
    | none => simp [outcomes]
    | some x => cases x <;> simp [outcomes]
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  simpa [h] using List.all_eq_true.mp row r mem

def allDeliveryStates (ok : State → Bool) : Nat → State → Bool
  | 0, s => ok s && everyNext s (fun _ => false)
  | n+1, s => ok s && everyNext s (allDeliveryStates ok n)

theorem deliveryRunSafe (ok : State → Bool) (fuel : Nat) (s t : State)
    (checked : allDeliveryStates ok fuel s = true)
    (events : List (Nat × Option Outcome)) (h : run s events = some t) : ok t = true := by
  induction events generalizing s fuel with
  | nil =>
    simp [run] at h
    subst t
    cases fuel <;> simp only [allDeliveryStates, Bool.and_eq_true] at checked <;> exact checked.1
  | cons event rest ih =>
    obtain ⟨i,r⟩ := event
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,ht⟩ := h
    cases fuel with
    | zero =>
      simp only [allDeliveryStates, Bool.and_eq_true] at checked
      have impossible : false = true := everyNext_sound checked.2 hu
      contradiction
    | succ n =>
      simp only [allDeliveryStates, Bool.and_eq_true] at checked
      exact ih n u (everyNext_sound checked.2 hu) ht

def settled (s : State) : Bool :=
  s.todo.all List.isEmpty && s.core.owner.isNone && s.core.failures.all Option.isNone &&
  s.staged.isEmpty && s.saves.isEmpty && s.queue.all (· == .ack) && s.effects.all (· == 1)

def deliveryProgress (s : State) : Bool :=
  s.effects.all (· ≤ 1) && (!everyNext s (fun _ => false) || settled s)

theorem runBound (ok : State → Bool) (fuel : Nat) (s t : State)
    (checked : allDeliveryStates ok fuel s = true)
    (events : List (Nat × Option Outcome)) (h : run s events = some t) :
    events.length ≤ fuel := by
  induction events generalizing s fuel with
  | nil => simp
  | cons event rest ih =>
    obtain ⟨i,r⟩ := event
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,ht⟩ := h
    cases fuel with
    | zero =>
      simp only [allDeliveryStates, Bool.and_eq_true] at checked
      have impossible : false = true := everyNext_sound checked.2 hu
      contradiction
    | succ n =>
      simp only [allDeliveryStates, Bool.and_eq_true] at checked
      exact Nat.succ_le_succ (ih n u (everyNext_sound checked.2 hu) ht)

theorem deliveryAtStop (fuel : Nat) (s t : State)
    (checked : allDeliveryStates deliveryProgress fuel s = true)
    (events : List (Nat × Option Outcome)) (h : run s events = some t)
    (stop : ∀ i r, step t i r = none) : settled t = true := by
  have terminal : everyNext t (fun _ => false) = true := by
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro r _
    simp [stop]
  have safe := deliveryRunSafe deliveryProgress fuel s t checked events h
  simp [deliveryProgress, terminal] at safe
  exact safe.2

theorem deliveryExtension (fuel : Nat) (s : State)
    (checked : allDeliveryStates deliveryProgress fuel s = true) :
    ∃ events t, run s events = some t ∧ settled t = true ∧ events.length ≤ fuel := by
  induction fuel generalizing s with
  | zero =>
    have terminal : ∀ i r, step s i r = none := by
      intro i r
      cases h : step s i r with
      | none => rfl
      | some u =>
        simp only [allDeliveryStates, Bool.and_eq_true] at checked
        have impossible : false = true := everyNext_sound checked.2 h
        contradiction
    exact ⟨[], s, rfl, deliveryAtStop 0 s s checked [] rfl terminal, Nat.le_refl _⟩
  | succ n ih =>
    by_cases terminal : ∀ i r, step s i r = none
    · exact ⟨[], s, rfl, deliveryAtStop (n+1) s s checked [] rfl terminal, Nat.zero_le _⟩
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp terminal
      obtain ⟨r,enabled⟩ := Classical.not_forall.mp hi
      cases h : step s i r with
      | none => contradiction
      | some u =>
        simp only [allDeliveryStates, Bool.and_eq_true] at checked
        obtain ⟨events,t,hr,done,bound⟩ := ih u (everyNext_sound checked.2 h)
        exact ⟨(i,r) :: events,t,by simp [run,h,hr],done,Nat.succ_le_succ bound⟩

def databasePrefixes : State → List (Nat × Option Outcome) → Option (List (List Int))
  | s, [] => some [s.core.db]
  | s, (i,r) :: rest => do
    let t ← step s i r
    let tail ← databasePrefixes t rest
    return s.core.db :: tail

def checkPrefixes (ok : State → Bool) : State → List (Nat × Option Outcome) → Bool
  | s, [] => ok s
  | s, (i,r) :: rest => ok s && match step s i r with
    | none => false
    | some t => checkPrefixes ok t rest

theorem checkedPrefix (ok : State → Bool) (s : State) (events : List (Nat × Option Outcome))
    (checked : checkPrefixes ok s events = true) (n : Nat) :
    (run s (events.take n)).map ok = some true := by
  induction events generalizing s n with
  | nil => simpa [run] using (show ok s = true from checked)
  | cons event rest ih =>
    obtain ⟨i,r⟩ := event
    simp only [checkPrefixes, Bool.and_eq_true] at checked
    cases n with
    | zero => simp [run, checked.1]
    | succ n =>
      cases h : step s i r with
      | none => simp [h] at checked
      | some t =>
        have tail : checkPrefixes ok t rest = true := by simpa [h] using checked.2
        simpa [run, h] using ih t tail n

-- Read job IDs from the selected program counters, never from an extra log.
def workerTicks : State → List (Nat × Option Outcome) → Option (List Tick)
  | _, [] => some []
  | s, (i,r) :: rest => do
    let cmd :: _ ← s.todo[i]? | none
    let t ← step s i r
    let tick ← match cmd with
      | .once j _ => some (r.map (fun x => (j,x)))
      | .attempt .. => none
      | _ => some none
    return tick :: (← workerTicks t rest)

def replayJob (ticks : List Tick) (j : Nat) : Phase × Nat :=
  stream (fun i => localOutcome j (ticks[i]?.getD none)) ticks.length

theorem stableExtension (ticks : List Tick) (j : Nat)
    (done : replayJob ticks j = (.ack,1)) (events : Nat → Tick)
    (prefixOK : ∀ i < ticks.length, events i = ticks[i]?.getD none)
    (n : Nat) (later : ticks.length ≤ n) :
    stream (fun i => localOutcome j (events i)) n = (.ack,1) := by
  have same (m : Nat) (le : m ≤ ticks.length) :
      stream (fun i => localOutcome j (events i)) m =
      stream (fun i => localOutcome j (ticks[i]?.getD none)) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [stream, stream, ih (by omega), prefixOK m (by omega)]
  obtain ⟨d, rfl⟩ := Nat.le.dest later
  clear later
  induction d with
  | zero => exact (same _ (Nat.le_refl _)).trans done
  | succ d ih => rw [Nat.add_succ, stream, ih]; rfl

end Delivery
