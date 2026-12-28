import Std

namespace GenPoolFence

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

/-! ### (A) Finite connection pool: exhaustion deadlock and conservation -/

inductive PoolOp where
  | checkout
  | checkin
  deriving DecidableEq, Repr

structure PoolState where
  capacity : Nat
  available : Nat
  held : List Nat
  pcs : List Nat
  deriving DecidableEq, Repr

def poolInitial (cap : Nat) (progs : List (List PoolOp)) : PoolState :=
  { capacity := cap, available := cap,
    held := List.replicate progs.length 0,
    pcs := List.replicate progs.length 0 }

def poolNextOp (progs : List (List PoolOp)) (i : Nat) (s : PoolState) : Option PoolOp :=
  match progs[i]?, s.pcs[i]? with
  | some prog, some pc => prog[pc]?
  | _, _ => none

def poolStepThread (progs : List (List PoolOp)) (i : Nat) (s : PoolState) : Option PoolState :=
  match poolNextOp progs i s with
  | none => none
  | some op =>
      let pc := s.pcs.getD i 0
      let pcs' := s.pcs.set i (pc + 1)
      let heldI := s.held.getD i 0
      match op with
      | PoolOp.checkout =>
          if s.available > 0 then
            some { s with available := s.available - 1,
                          held := s.held.set i (heldI + 1), pcs := pcs' }
          else none
      | PoolOp.checkin =>
          if heldI > 0 then
            some { s with available := s.available + 1,
                          held := s.held.set i (heldI - 1), pcs := pcs' }
          else none

def poolSucc (progs : List (List PoolOp)) (s : PoolState) : List PoolState :=
  (List.range progs.length).filterMap (fun i => poolStepThread progs i s)

def poolStep (progs : List (List PoolOp)) (s t : PoolState) : Bool :=
  member t (poolSucc progs s)

inductive PoolReach (cap : Nat) (progs : List (List PoolOp)) : PoolState → Prop where
  | init : PoolReach cap progs (poolInitial cap progs)
  | step {s t : PoolState} :
      PoolReach cap progs s → poolStep progs s t = true → PoolReach cap progs t

def poolDone (progs : List (List PoolOp)) (s : PoolState) : Bool :=
  (List.range progs.length).all (fun i =>
    s.pcs.getD i 0 == (progs.getD i []).length)

theorem sum_set_getD_add (l : List Nat) (i : Nat) (hi : i < l.length) :
    (l.set i (l.getD i 0 + 1)).sum = l.sum + 1 := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero =>
          simp [List.set_cons_zero, List.sum_cons]
          omega
      | succ j =>
          have hj : j < xs.length := by simp at hi; omega
          have hrec := ih j hj
          simp only [List.getD_cons_succ, List.set_cons_succ, List.sum_cons]
          rw [hrec]
          omega

theorem sum_set_getD_sub_add_one (l : List Nat) (i : Nat) (hi : i < l.length)
    (hpos : l.getD i 0 > 0) :
    (l.set i (l.getD i 0 - 1)).sum + 1 = l.sum := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero =>
          simp [List.set_cons_zero, List.sum_cons] at hpos ⊢
          omega
      | succ j =>
          have hj : j < xs.length := by simp at hi; omega
          have hposj : xs.getD j 0 > 0 := by
            simpa [List.getD_cons_succ] using hpos
          have hrec := ih j hj hposj
          simp only [List.getD_cons_succ, List.set_cons_succ, List.sum_cons]
          omega

theorem poolReach_invariant (cap : Nat) (progs : List (List PoolOp)) :
    ∀ s : PoolState, PoolReach cap progs s →
      s.available + s.held.sum = cap ∧
        s.held.length = progs.length ∧ s.pcs.length = progs.length := by
  intro s hs
  induction hs with
  | init =>
      simp [poolInitial]
  | @step s t hprev hstep ih =>
      have htmem : t ∈ poolSucc progs s :=
        (member_eq_true_iff t (poolSucc progs s)).mp hstep
      unfold poolSucc at htmem
      rw [List.mem_filterMap] at htmem
      rcases htmem with ⟨i, hi, hithread⟩
      have hirange : i < progs.length := List.mem_range.mp hi
      have hpcslt : i < s.pcs.length := by
        rw [ih.2.2]
        exact hirange
      have hheldlt : i < s.held.length := by
        rw [ih.2.1]
        exact hirange
      unfold poolStepThread at hithread
      cases hnext : poolNextOp progs i s with
      | none => simp [hnext] at hithread
      | some op =>
          simp only [hnext] at hithread
          cases op with
          | checkout =>
              by_cases hav : s.available > 0
              · simp only [hav, ↓reduceIte] at hithread
                have ht : ({ s with available := s.available - 1,
                                    held := s.held.set i (s.held.getD i 0 + 1),
                                    pcs := s.pcs.set i (s.pcs.getD i 0 + 1) } : PoolState) = t :=
                  Option.some.inj hithread
                rw [← ht]
                have hsum := sum_set_getD_add s.held i hheldlt
                simp only
                refine ⟨?_, ?_, ?_⟩
                · omega
                · simp [List.length_set, ih.2.1]
                · simp [List.length_set, ih.2.2]
              · simp only [hav, ↓reduceIte] at hithread
                cases hithread
          | checkin =>
              by_cases hpos : s.held.getD i 0 > 0
              · simp only [hpos, ↓reduceIte] at hithread
                have ht : ({ s with available := s.available + 1,
                                    held := s.held.set i (s.held.getD i 0 - 1),
                                    pcs := s.pcs.set i (s.pcs.getD i 0 + 1) } : PoolState) = t :=
                  Option.some.inj hithread
                rw [← ht]
                have hsum := sum_set_getD_sub_add_one s.held i hheldlt hpos
                simp only
                refine ⟨?_, ?_, ?_⟩
                · omega
                · simp [List.length_set, ih.2.1]
                · simp [List.length_set, ih.2.2]
              · simp only [hpos, ↓reduceIte] at hithread
                cases hithread

/-- Connection conservation: every reachable state keeps the total number
    of available plus held connections equal to the pool capacity. -/
theorem pool_conservation_invariant (cap : Nat) (progs : List (List PoolOp)) :
    ∀ s : PoolState, PoolReach cap progs s →
      s.available + s.held.sum = cap := by
  intro s hs
  exact (poolReach_invariant cap progs s hs).1

def nestedProgram : List PoolOp :=
  [PoolOp.checkout, PoolOp.checkout, PoolOp.checkin, PoolOp.checkin]

def nestedProgs : List (List PoolOp) := [nestedProgram, nestedProgram]

/-- Two nested checkout threads exhaust a capacity-2 pool and stop without
    any lock cycle: both wait for a second connection forever. -/
theorem pool_exhaustion_deadlock_reachable :
    ∃ s : PoolState,
      PoolReach 2 nestedProgs s ∧
        poolSucc nestedProgs s = [] ∧
        poolDone nestedProgs s = false ∧
        s.available = 0 ∧ s.held = [1, 1] ∧ s.pcs = [1, 1] := by
  let s1 : PoolState :=
    { capacity := 2, available := 1, held := [1, 0], pcs := [1, 0] }
  let s2 : PoolState :=
    { capacity := 2, available := 0, held := [1, 1], pcs := [1, 1] }
  have h1 : poolStep nestedProgs (poolInitial 2 nestedProgs) s1 = true := by decide
  have h2 : poolStep nestedProgs s1 s2 = true := by decide
  have hr : PoolReach 2 nestedProgs s2 :=
    PoolReach.step (PoolReach.step PoolReach.init h1) h2
  refine ⟨s2, hr, ?_, ?_, rfl, rfl, rfl⟩
  · decide
  · decide

def oneEachProgram : List PoolOp := [PoolOp.checkout, PoolOp.checkin]
def oneEachProgs : List (List PoolOp) := [oneEachProgram, oneEachProgram]

def poolReachList (cap : Nat) (progs : List (List PoolOp)) : List PoolState :=
  reachFix (poolSucc progs) 32 [poolInitial cap progs]

def poolClosedB (cap : Nat) (progs : List (List PoolOp)) : Bool :=
  (poolReachList cap progs).all (fun s =>
    (poolSucc progs s).all (fun t => member t (poolReachList cap progs)))

def poolSafeB (cap : Nat) (progs : List (List PoolOp)) : Bool :=
  (poolReachList cap progs).all (fun s =>
    !(poolSucc progs s).isEmpty ||
      (poolDone progs s && s.available == cap))

theorem poolReach_mem (cap : Nat) (progs : List (List PoolOp))
    (hclosed : poolClosedB cap progs = true) :
    ∀ s : PoolState, PoolReach cap progs s →
      member s (poolReachList cap progs) = true := by
  intro s hs
  induction hs with
  | init =>
      unfold poolReachList
      exact reachFix_mem_of_mem (poolSucc progs) 32
        [poolInitial cap progs] (poolInitial cap progs) (by simp [member])
  | @step s t hprev hstep ih =>
      have hall : ∀ x ∈ poolReachList cap progs,
          (poolSucc progs x).all (fun y => member y (poolReachList cap progs)) = true :=
        List.all_eq_true.mp hclosed
      have hsreach : s ∈ poolReachList cap progs :=
        (member_eq_true_iff s (poolReachList cap progs)).mp ih
      have h1 := hall s hsreach
      have h2 := List.all_eq_true.mp h1
      have htstep : t ∈ poolSucc progs s :=
        (member_eq_true_iff t (poolSucc progs s)).mp hstep
      exact h2 t htstep

theorem pool_closed_safe_no_deadlock (cap : Nat) (progs : List (List PoolOp))
    (hclosed : poolClosedB cap progs = true)
    (hsafe : poolSafeB cap progs = true) :
    ∀ s : PoolState, PoolReach cap progs s → poolSucc progs s = [] →
      poolDone progs s = true ∧ s.available = cap := by
  intro s hs hterm
  have hmem := poolReach_mem cap progs hclosed s hs
  have hsreach : s ∈ poolReachList cap progs :=
    (member_eq_true_iff s (poolReachList cap progs)).mp hmem
  have hall := List.all_eq_true.mp hsafe s hsreach
  have hempty : (poolSucc progs s).isEmpty = true := by simp [hterm]
  rw [hempty] at hall
  simpa [Bool.and_eq_true, beq_iff_eq] using hall

/-- With sufficient capacity, every reachable terminal state of the nested
    programs completes all threads and returns every connection. -/
theorem pool_capacity_sufficient_no_deadlock :
    (∀ s : PoolState, PoolReach 3 nestedProgs s → poolSucc nestedProgs s = [] →
        poolDone nestedProgs s = true ∧ s.available = 3) ∧
    (∀ s : PoolState, PoolReach 2 oneEachProgs s → poolSucc oneEachProgs s = [] →
        poolDone oneEachProgs s = true ∧ s.available = 2) := by
  constructor
  · have hc : poolClosedB 3 nestedProgs = true := by decide +kernel
    have hs : poolSafeB 3 nestedProgs = true := by decide +kernel
    exact pool_closed_safe_no_deadlock 3 nestedProgs hc hs
  · have hc : poolClosedB 2 oneEachProgs = true := by decide +kernel
    have hs : poolSafeB 2 oneEachProgs = true := by decide +kernel
    exact pool_closed_safe_no_deadlock 2 oneEachProgs hc hs

/-! ### (B) Lease timeout and fencing tokens -/

structure StorageState where
  maxToken : Nat
  value : Int
  rejected : Nat
  deriving DecidableEq, Repr

def unfencedWrite (val : Int) (st : StorageState) : StorageState :=
  { st with value := val }

def fencedWrite (token : Nat) (val : Int) (st : StorageState) : StorageState :=
  if token ≥ st.maxToken then
    { maxToken := token, value := val, rejected := st.rejected }
  else
    { st with rejected := st.rejected + 1 }

/-- Worker 1 writes with token 1, then pauses after lease expiry. Worker 2
    writes with token 2. When the stale worker 1 resumes, an unfenced write
    still overwrites the newer value 200 with 100. -/
theorem unfenced_stale_worker_overwrites :
    let st0 : StorageState := { maxToken := 0, value := 0, rejected := 0 }
    let st1 := fencedWrite 1 100 st0
    let st2 := fencedWrite 2 200 st1
    let st3 := unfencedWrite 100 st2
    st2.value = 200 ∧ st3.value = 100 ∧ st2.maxToken = 2 := by
  decide

/-- Any stale write (token < maxToken) is rejected without changing the
    stored value or the maximum token, incrementing rejected by one. -/
theorem fenced_storage_rejects_stale_write (st : StorageState) (token : Nat) (val : Int)
    (hstale : token < st.maxToken) :
    (fencedWrite token val st).value = st.value ∧
      (fencedWrite token val st).maxToken = st.maxToken ∧
      (fencedWrite token val st).rejected = st.rejected + 1 := by
  unfold fencedWrite
  have hnot : ¬ (token ≥ st.maxToken) := by omega
  simp [hnot]

def runFenced (st : StorageState) : List (Nat × Int) → StorageState
  | [] => st
  | (token, val) :: rest => runFenced (fencedWrite token val st) rest

theorem fencedWrite_monotonic (token : Nat) (val : Int) (st : StorageState) :
    st.maxToken ≤ (fencedWrite token val st).maxToken := by
  unfold fencedWrite
  by_cases h : token ≥ st.maxToken
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact Nat.le_refl st.maxToken

theorem runFenced_maxToken_monotonic (st : StorageState) (ops : List (Nat × Int)) :
    st.maxToken ≤ (runFenced st ops).maxToken := by
  induction ops generalizing st with
  | nil => exact Nat.le_refl st.maxToken
  | cons p rest ih =>
      rcases p with ⟨token, val⟩
      have h1 := fencedWrite_monotonic token val st
      have h2 := ih (fencedWrite token val st)
      exact Nat.le_trans h1 h2

theorem runFenced_stale_preserves (st : StorageState) (k : Nat) (rest : List (Nat × Int))
    (hle : k ≤ st.maxToken)
    (hstale : ∀ p ∈ rest, p.1 < k) :
    (runFenced st rest).value = st.value ∧
      (runFenced st rest).maxToken = st.maxToken := by
  induction rest generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons p tail ih =>
      rcases p with ⟨token, val⟩
      have htok : token < k := hstale (token, val) (by simp)
      have hst : token < st.maxToken := Nat.lt_of_lt_of_le htok hle
      have hrej := fenced_storage_rejects_stale_write st token val hst
      have htail : ∀ q ∈ tail, q.1 < k := fun q hq => hstale q (by simp [hq])
      have hle' : k ≤ (fencedWrite token val st).maxToken := by
        rw [hrej.2.1]
        exact hle
      have hih := ih (fencedWrite token val st) hle' htail
      change (runFenced (fencedWrite token val st) tail).value = st.value ∧
        (runFenced (fencedWrite token val st) tail).maxToken = st.maxToken
      rw [hih.1, hrej.1, hih.2, hrej.2.1]
      exact ⟨rfl, rfl⟩

/-- Fencing tokens never move backwards. Moreover, once a token `k` has
    been accepted (`st.maxToken ≥ k`), any subsequent sequence of writes with
    tokens `< k` is rejected and cannot overwrite the stored value. -/
theorem fenced_sequence_monotonic (st : StorageState) (ops : List (Nat × Int)) :
    st.maxToken ≤ (runFenced st ops).maxToken ∧
      (∀ (k : Nat) (rest : List (Nat × Int)),
        (∀ p ∈ rest, p.1 < k) → k ≤ st.maxToken →
          (runFenced st rest).value = st.value ∧
            (runFenced st rest).maxToken = st.maxToken) := by
  constructor
  · exact runFenced_maxToken_monotonic st ops
  · intro k rest hstale hle
    exact runFenced_stale_preserves st k rest hle hstale

end GenPoolFence
