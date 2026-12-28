import Std
namespace GenWal

abbrev State := Nat → Int
abbrev Tx := List (Nat × Int)

def write (s : State) (k : Nat) (d : Int) : State :=
  fun j => s j + (if j = k then d else 0)

def execute (s : State) : Tx → State
  | [] => s
  | (k,d) :: rest => execute (write s k d) rest

class TotalKey (alpha : Type) where
  slot : alpha -> Nat
  coefficient : alpha -> Int

instance : TotalKey Nat where
  slot := id
  coefficient := fun _ => 1

instance : TotalKey (Prod Nat Int) where
  slot := Prod.fst
  coefficient := Prod.snd

def total {alpha : Type} [TotalKey alpha] (keys : List alpha) (s : State) :=
  (keys.map (fun k => TotalKey.coefficient k * s (TotalKey.slot k))).sum

theorem total_unit_weights (keys : List Nat) (s : State) :
    total (keys.map (fun k => (k, (1 : Int)))) s = total keys s ∧
    total keys s = (keys.map s).sum := by
  change ((keys.map (fun k => (k, (1 : Int)))).map (fun p => p.2 * s p.1)).sum =
    (keys.map (fun k => (1 : Int) * s k)).sum ∧
    (keys.map (fun k => (1 : Int) * s k)).sum = (keys.map s).sum
  simp [List.map_map, Function.comp_def]

theorem linear (s : State) (tx : Tx) (j : Nat) :
    execute s tx j = s j + execute (fun _ => 0) tx j := by
  induction tx generalizing s with
  | nil => simp [execute]
  | cons a rest ih =>
    obtain ⟨k,d⟩ := a
    rw [execute, execute, ih (write s k d), ih (write (fun _ => 0) k d)]
    simp [write, Int.add_assoc]

theorem total_change {alpha : Type} [TotalKey alpha] (keys : List alpha) (s : State) (tx : Tx) :
    total keys (execute s tx) = total keys s + total keys (execute (fun _ => 0) tx) := by
  induction keys with
  | nil => simp [total]
  | cons j rest ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [linear s tx (TotalKey.slot j), Int.mul_add, ih]
    omega

def commit (current snapshot : Nat) (s : State) (tx : Tx) : Option State :=
  if current = snapshot then some (execute s tx) else none

theorem stale_retry (v : Nat) (s : State) (a b : Tx) :
    commit (v+1) v (execute s a) b = none ∧
    commit (v+1) (v+1) (execute s a) b = some (execute (execute s a) b) := by
  simp [commit]

theorem both_commits {alpha : Type} [TotalKey alpha] (keys : List alpha) (s : State) (a b : Tx)
    (ha : total keys (execute (fun _ => 0) a) = 0)
    (hb : total keys (execute (fun _ => 0) b) = 0) :
    total keys (execute s a) = total keys s ∧
    total keys (execute (execute s a) b) = total keys s := by
  rw [total_change keys (execute s a) b, total_change keys s a, ha, hb]
  simp

-- Every committed prefix, including histories with repeated writes to a key.
def history (s : State) : List Tx → List State
  | [] => [s]
  | tx :: txs => s :: history (execute s tx) txs

theorem all_commits {alpha : Type} [TotalKey alpha] (keys : List alpha) (s : State) (txs : List Tx)
    (balanced : ∀ tx ∈ txs, total keys (execute (fun _ => 0) tx) = 0) :
    ∀ state ∈ history s txs, total keys state = total keys s := by
  induction txs generalizing s with
  | nil => simp [history]
  | cons tx rest ih =>
    intro state h
    rw [history, List.mem_cons] at h
    rcases h with rfl | later
    · rfl
    · have tail : ∀ t ∈ rest, total keys (execute (fun _ => 0) t) = 0 :=
        fun t ht => balanced t (List.mem_cons_of_mem _ ht)
      rw [ih (execute s tx) tail state later, total_change, balanced tx (by simp), Int.add_zero]

def finish (s : State) : List Tx → State
  | [] => s
  | tx :: rest => finish (execute s tx) rest

def delta (k : Nat) (tx : Tx) := execute (fun _ => 0) tx k
def sumBy {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | tx :: rest => f tx + sumBy f rest

theorem sum_perm {α : Type} (f : α → Int) {xs ys : List α} (p : xs.Perm ys) :
    sumBy f xs = sumBy f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [sumBy, ih]
  | swap => simp only [sumBy]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem finish_eq (s : State) (xs : List Tx) (k : Nat) :
    finish s xs k = s k + sumBy (delta k) xs := by
  induction xs generalizing s with
  | nil => simp [finish,sumBy]
  | cons tx rest ih =>
    rw [finish, ih, linear s tx k, sumBy]
    simp [delta, Int.add_assoc]

def down (k : Nat) (tx : Tx) := min 0 (delta k tx)
def up (k : Nat) (tx : Tx) := max 0 (delta k tx)

theorem prefix_range (k : Nat) (xs ys : List Tx) :
    sumBy (down k) (xs ++ ys) ≤ sumBy (delta k) xs ∧
    sumBy (delta k) xs ≤ sumBy (up k) (xs ++ ys) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp [sumBy]
    | cons tx rest ih =>
      simp only [List.nil_append, sumBy, down, up] at ih ⊢
      omega
  | cons tx rest ih =>
    simp only [List.cons_append, sumBy, down, up] at ih ⊢
    omega

theorem any_order (s : State) (xs : List Tx) (k : Nat) (lo hi : Int)
    (lower : lo ≤ s k + sumBy (down k) xs)
    (upper : s k + sumBy (up k) xs ≤ hi)
    (pre post : List Tx) (p : xs.Perm (pre ++ post)) :
    lo ≤ finish s pre k ∧ finish s pre k ≤ hi := by
  rw [sum_perm _ p] at lower upper
  rw [finish_eq]
  have h := prefix_range k pre post
  omega

def selectTx (test : State → Bool) (tx : Tx) (s : State) : Tx :=
  if test s then tx else []

def guarded (test : State → Bool) (tx : Tx) (s : State) : State :=
  execute s (selectTx test tx s)

theorem guarded_retry (v : Nat) (old now : State) (test : State → Bool) (tx : Tx) :
    commit (v+1) v now (selectTx test tx old) = none ∧
    commit (v+1) (v+1) now (selectTx test tx now) = some (guarded test tx now) := by
  simp [commit, guarded]

theorem guarded_total {alpha : Type} [TotalKey alpha] (keys : List alpha) (test : State → Bool) (tx : Tx)
    (h : total keys (execute (fun _ => 0) tx) = 0) (s : State) :
    total keys (guarded test tx s) = total keys s := by
  unfold guarded selectTx
  split
  · rw [total_change, h, Int.add_zero]
  · rfl

theorem guarded_debit (s : State) (k : Nat) (amount : Int) (tx : Tx)
    (funded : 0 ≤ s k) (debit : delta k tx = -amount) :
    0 ≤ guarded (fun r => decide (amount ≤ r k)) tx s k := by
  unfold guarded selectTx
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    rw [linear s tx k]
    unfold delta at debit
    omega
  · exact funded

theorem funded_guard (s : State) (test : State → Bool) (k : Nat) (tx : Tx)
    (h : 0 ≤ s k) (covers : test s = true → -delta k tx ≤ s k) :
    0 ≤ guarded test tx s k := by
  unfold guarded selectTx
  split
  · rename_i enabled
    have bound := covers enabled
    rw [linear s tx k]
    unfold delta at bound
    omega
  · exact h

inductive Plan where
  | batch (tx : Tx)
  | seq (first second : Plan)
  | branch (test : State → Bool) (yes no : Plan)

def runPlan : Plan → State → State × List Bool
  | .batch tx, s => (execute s tx, [])
  | .seq a b, s =>
    let x := runPlan a s
    let y := runPlan b x.1
    (y.1, x.2 ++ y.2)
  | .branch test yes no, s =>
    let b := test s
    let x := if b then runPlan yes s else runPlan no s
    (x.1, b :: x.2)

/- Extremes are combined before allowing a whole transaction to be skipped. -/
def planLow (k : Nat) : Plan → Int
  | .batch tx => delta k tx
  | .seq a b => planLow k a + planLow k b
  | .branch _ a b => min (planLow k a) (planLow k b)

def planHigh (k : Nat) : Plan → Int
  | .batch tx => delta k tx
  | .seq a b => planHigh k a + planHigh k b
  | .branch _ a b => max (planHigh k a) (planHigh k b)

theorem plan_range (k : Nat) (p : Plan) (s : State) :
    s k + planLow k p ≤ (runPlan p s).1 k ∧
    (runPlan p s).1 k ≤ s k + planHigh k p := by
  induction p generalizing s with
  | batch tx =>
    simp only [planLow, planHigh, runPlan, delta]
    rw [linear s tx k]
    omega
  | seq a b ha hb =>
    have h := ha s
    have g := hb (runPlan a s).1
    simp only [planLow, planHigh, runPlan]
    omega
  | branch test a b ha hb =>
    have h := ha s
    have g := hb s
    cases e : test s <;> simp [planLow, planHigh, runPlan, e] <;> omega

def runPlans (s : State) : List Plan → State
  | [] => s
  | p :: ps => runPlans (runPlan p s).1 ps

def loss (k : Nat) (p : Plan) := min 0 (planLow k p)
def gain (k : Nat) (p : Plan) := max 0 (planHigh k p)

theorem plan_prefix_range (k : Nat) (s : State) (pre post : List Plan) :
    s k + sumBy (loss k) (pre ++ post) ≤ runPlans s pre k ∧
    runPlans s pre k ≤ s k + sumBy (gain k) (pre ++ post) := by
  induction pre generalizing s with
  | nil =>
    induction post with
    | nil => simp [runPlans, sumBy]
    | cons p ps ih =>
      simp only [List.nil_append, runPlans, sumBy, loss, gain] at ih ⊢
      omega
  | cons p ps ih =>
    have h := plan_range k p s
    have g := ih (runPlan p s).1
    simp only [List.cons_append, sumBy, loss, gain, runPlans]
    omega

theorem any_plan_order (s : State) (ps : List Plan) (k : Nat) (lo hi : Int)
    (lower : lo ≤ s k + sumBy (loss k) ps)
    (upper : s k + sumBy (gain k) ps ≤ hi)
    (pre post : List Plan) (h : ps.Perm (pre ++ post)) :
    lo ≤ runPlans s pre k ∧ runPlans s pre k ≤ hi := by
  rw [sum_perm _ h] at lower upper
  have bounds := plan_prefix_range k s pre post
  omega

theorem property_plan_schedule (s : State) (ps : List Plan) (P : State → Prop)
    (start : P s) (step : ∀ p ∈ ps, ∀ x, P x → P (runPlan p x).1)
    (pre : List Plan) (allowed : ∀ p ∈ pre, p ∈ ps) : P (runPlans s pre) := by
  induction pre generalizing s with
  | nil => exact start
  | cons p rest ih =>
    exact ih _ (step p (allowed p (by simp)) s start)
      (fun a ha => allowed a (List.mem_cons_of_mem _ ha))

theorem property_plan_order (s : State) (ps : List Plan) (P : State → Prop)
    (start : P s) (step : ∀ p ∈ ps, ∀ x, P x → P (runPlan p x).1)
    (pre post : List Plan) (h : ps.Perm (pre ++ post)) : P (runPlans s pre) :=
  property_plan_schedule s ps P start step pre
    (fun p hp => h.mem_iff.mpr (List.mem_append_left _ hp))

theorem invariant_plan_order (s : State) (ps : List Plan) (k : Nat) (lo hi : Int)
    (start : lo ≤ s k ∧ s k ≤ hi)
    (step : ∀ p ∈ ps, ∀ x : State, lo ≤ x k ∧ x k ≤ hi →
      lo ≤ (runPlan p x).1 k ∧ (runPlan p x).1 k ≤ hi)
    (pre post : List Plan) (h : ps.Perm (pre ++ post)) :
    lo ≤ runPlans s pre k ∧ runPlans s pre k ≤ hi := by
  exact property_plan_order s ps (fun x => lo ≤ x k ∧ x k ≤ hi) start step pre post h

def balancedPlan {alpha : Type} [TotalKey alpha] (keys : List alpha) : Plan → Bool
  | .batch tx => decide (total keys (execute (fun _ => 0) tx) = 0)
  | .seq a b | .branch _ a b => balancedPlan keys a && balancedPlan keys b

theorem plan_preserves {alpha : Type} [TotalKey alpha] (keys : List alpha) (p : Plan) (ok : balancedPlan keys p = true)
    (s : State) : total keys (runPlan p s).1 = total keys s := by
  induction p generalizing s with
  | batch tx =>
    simp only [balancedPlan, decide_eq_true_eq] at ok
    simp only [runPlan, total_change keys s tx, ok, Int.add_zero]
  | seq a b ha hb =>
    simp only [balancedPlan, Bool.and_eq_true] at ok
    simp only [runPlan, hb ok.2, ha ok.1]
  | branch test yes no hy hn =>
    simp only [balancedPlan, Bool.and_eq_true] at ok
    cases h : test s <;> simp [runPlan, h, hy ok.1, hn ok.2]

theorem total_plan_schedule {α : Type} [TotalKey α] (keys : List α)
    (s : State) (ps : List Plan) (ok : ps.all (balancedPlan keys) = true)
    (pre : List Plan) (allowed : ∀ p ∈ pre, p ∈ ps) :
    total keys (runPlans s pre) = total keys s := by
  apply property_plan_schedule s ps (fun x => total keys x = total keys s) rfl _ pre allowed
  intro p hp x hx
  exact (plan_preserves keys p (List.all_eq_true.mp ok p hp) x).trans hx

/-- Balanced plans preserve the weighted total at every permutation prefix. -/
theorem total_plan_order {α : Type} [TotalKey α] (keys : List α)
    (s : State) (ps : List Plan) (ok : ps.all (balancedPlan keys) = true)
    (pre post : List Plan) (h : ps.Perm (pre ++ post)) :
    total keys (runPlans s pre) = total keys s :=
  total_plan_schedule keys s ps ok pre (fun p hp => h.mem_iff.mpr (List.mem_append_left _ hp))

/-- Every prefix of any schedule drawn from the approved actions preserves
    the total, including repeated requests and guard rejections. -/
theorem schedule_preserves {alpha : Type} [TotalKey alpha] (keys : List alpha) (actions : List (State → State × List Bool))
    (safe : ∀ f ∈ actions, ∀ s, total keys (f s).1 = total keys s)
    (schedule : List (State → State × List Bool)) (allowed : ∀ f ∈ schedule, f ∈ actions)
    (n : Nat) (s : State) :
    total keys ((schedule.take n).foldl (fun a f => (f a).1) s) = total keys s := by
  induction schedule generalizing n s with
  | nil => simp
  | cons f rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons, List.foldl_cons]
      exact (ih (fun g hg => allowed g (List.mem_cons_of_mem _ hg)) n (f s).1).trans
        (safe f (allowed f (by simp)) s)

def tryPlan (current snapshot : Nat) (test : State → Bool) (p : Plan) (s : State) :=
  if current = snapshot then some (if test s then runPlan p s else (s, [])) else none

theorem plan_retry (v : Nat) (test : State → Bool) (p : Plan) (s : State) :
    tryPlan (v+1) v test p s = none ∧
    tryPlan (v+1) (v+1) test p s = some (if test s then runPlan p s else (s, [])) := by
  simp [tryPlan]

def writes : Plan → State → Tx
  | .batch tx, _ => tx
  | .seq a b, s => writes a s ++ writes b (runPlan a s).1
  | .branch test yes no, s => if test s then writes yes s else writes no s

theorem execute_append (s : State) (a b : Tx) :
    execute s (a ++ b) = execute (execute s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons pair rest ih =>
    cases pair
    simp only [List.cons_append, execute, ih]

theorem writes_correct (p : Plan) (s : State) :
    execute s (writes p s) = (runPlan p s).1 := by
  induction p generalizing s with
  | batch => rfl
  | seq a b ha hb => simp only [writes, execute_append, ha, hb, runPlan]
  | branch test yes no hy hn =>
    cases h : test s <;> simp [writes, runPlan, h, hy, hn]

/- Include the empty prefix and every intermediate SQL update. -/
def batchPeaks (k : Nat) : Tx → Int × Int
  | [] => (0,0)
  | (j,d) :: rest =>
    let change := if k = j then d else 0
    let r := batchPeaks k rest
    (min 0 (change + r.1), max 0 (change + r.2))

theorem batch_peaks (k : Nat) (tx : Tx) (s : State) (n : Nat) :
    s k + (batchPeaks k tx).1 ≤ execute s (tx.take n) k ∧
    execute s (tx.take n) k ≤ s k + (batchPeaks k tx).2 := by
  induction tx generalizing n s with
  | nil => simp [batchPeaks, execute]
  | cons pair rest ih =>
    obtain ⟨j,d⟩ := pair
    cases n with
    | zero => simp [batchPeaks, execute] <;> omega
    | succ n =>
      have h := ih (write s j d) n
      simp only [List.take_succ_cons, execute, batchPeaks, write] at h ⊢
      omega

def planPeaks (k : Nat) : Plan → Int × Int
  | .batch tx => batchPeaks k tx
  | .seq a b =>
    let x := planPeaks k a
    let y := planPeaks k b
    (min x.1 (planLow k a + y.1), max x.2 (planHigh k a + y.2))
  | .branch _ a b =>
    let x := planPeaks k a
    let y := planPeaks k b
    (min x.1 y.1, max x.2 y.2)

theorem plan_peaks (k : Nat) (p : Plan) (s : State) (n : Nat) :
    s k + (planPeaks k p).1 ≤ execute s ((writes p s).take n) k ∧
    execute s ((writes p s).take n) k ≤ s k + (planPeaks k p).2 := by
  induction p generalizing s n with
  | batch tx => exact batch_peaks k tx s n
  | branch test a b ha hb =>
    have x := ha s n
    have y := hb s n
    cases e : test s <;> simp [writes, planPeaks, e] <;> omega
  | seq a b ha hb =>
    simp only [writes, planPeaks]
    by_cases h : n ≤ (writes a s).length
    · rw [List.take_append_of_le_length h]
      have x := ha s n
      omega
    · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge h),
          execute_append, writes_correct]
      have x := plan_range k a s
      have y := hb (runPlan a s).1 (n - (writes a s).length)
      omega

def fitsInt64 (s : State) (ps : List Plan) (k : Nat) : Bool :=
  let low := s k + sumBy (loss k) ps
  let high := s k + sumBy (gain k) ps
  ps.all fun p => decide
    (-(2^63 : Int) ≤ low - loss k p + (planPeaks k p).1 ∧
      high - gain k p + (planPeaks k p).2 < (2^63 : Int))

theorem any_order_int64 (s : State) (ps : List Plan) (k : Nat)
    (ok : fitsInt64 s ps k = true) (pre post : List Plan) (p : Plan)
    (h : ps.Perm (pre ++ p :: post)) (n : Nat) :
    let before := runPlans s pre
    let value := execute before ((writes p before).take n) k
    (-(2^63 : Int)) ≤ value ∧ value < (2^63 : Int) := by
  have perm := h.trans List.perm_middle
  have member : p ∈ ps := perm.mem_iff.mpr (by simp)
  unfold fitsInt64 at ok
  have limits := of_decide_eq_true (List.all_eq_true.mp ok p member)
  rw [sum_perm _ perm, sum_perm (gain k) perm, sumBy, sumBy] at limits
  have initial := plan_prefix_range k s pre post
  have peak := plan_peaks k p (runPlans s pre) n
  dsimp only
  omega

def signed64 (v : Int) : Prop := -(2^63 : Int) ≤ v ∧ v < (2^63 : Int)

theorem runPlans_snoc (s : State) (xs : List Plan) (p : Plan) :
    runPlans s (xs ++ [p]) = (runPlan p (runPlans s xs)).1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (runPlan a s).1

/- A guard can use both the possible preceding commits and the fact that
   previous writes stayed in range. Establish that fact by prefix induction. -/
theorem guarded_order_int64 (s : State) (ps : List Plan) (k : Nat)
    (initial : signed64 (s k))
    (step : ∀ p ∈ ps, ∀ x : State, signed64 (x k) →
      s k + sumBy (loss k) ps - loss k p ≤ x k →
      x k ≤ s k + sumBy (gain k) ps - gain k p →
      ∀ n, signed64 (execute x ((writes p x).take n) k))
    (pre post : List Plan) (p : Plan)
    (h : ps.Perm (pre ++ p :: post)) (n : Nat) :
    let x := runPlans s pre
    signed64 (execute x ((writes p x).take n) k) := by
  have advance : ∀ (xs ys : List Plan) (q : Plan), ps.Perm (xs ++ q :: ys) →
      signed64 (runPlans s xs k) → ∀ m,
      signed64 (execute (runPlans s xs) ((writes q (runPlans s xs)).take m) k) := by
    intro xs ys q order safe
    have perm := order.trans List.perm_middle
    have bounds := plan_prefix_range k s xs ys
    apply step q (perm.mem_iff.mpr (by simp)) _ safe
    · rw [sum_perm _ perm, sumBy]
      omega
    · rw [sum_perm _ perm, sumBy]
      omega
  have prior : ∀ (rev rest : List Plan), ps.Perm (rev.reverse ++ rest) →
      signed64 (runPlans s rev.reverse k) := by
    intro rev
    induction rev with
    | nil => exact fun _ _ => initial
    | cons a tail ih =>
      intro rest order
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at order
      have ok := advance tail.reverse rest a order (ih _ order)
        (writes a (runPlans s tail.reverse)).length
      rw [List.take_length, writes_correct] at ok
      rw [List.reverse_cons, runPlans_snoc]
      exact ok
  apply advance pre post p h _ n
  simpa using prior pre.reverse (p :: post) (by simpa using h)

-- Only a commit publishes the private state in this transaction model.
def publish (committed : Bool) (base pending : State) := if committed then pending else base

theorem crash_retry (p : Plan) (s : State) (n : Nat) :
    let recovered := publish false s (execute s ((writes p s).take n))
    publish true recovered (execute recovered (writes p recovered)) = (runPlan p s).1 := by
  simp [publish, writes_correct]

abbrev Reply := List Int × Bool × List Bool

structure Journal where
  rows : State
  revision : Nat
  receipts : Nat → Option (Nat × Reply)

def arrive (key tag : Nat) (action : State → State × Reply) (j : Journal) :
    Journal × Option Reply :=
  match j.receipts key with
  | some (old, reply) => (j, if tag = old then some reply else none)
  | none =>
    let (s,reply) := action j.rows
    (⟨s, j.revision + 1, fun k => if k = key then some (tag,reply) else j.receipts k⟩, some reply)

theorem duplicate (j : Journal) (key tag : Nat) (act : State → State × Reply)
    (response : Reply) (h : j.receipts key = some (tag,response)) :
    arrive key tag act j = (j, some response) := by
  simp [arrive, h]

theorem different_payload (j : Journal) (key tag old : Nat) (act : State → State × Reply)
    (response : Reply) (h : j.receipts key = some (old,response)) (hne : tag ≠ old) :
    arrive key tag act j = (j, none) := by
  simp [arrive, h, hne]

theorem other_key (j : Journal) (key other tag : Nat) (act : State → State × Reply)
    (hne : key ≠ other) :
    (arrive other tag act j).1.receipts key = j.receipts key := by
  unfold arrive
  split <;> simp [hne]

theorem lost_ack (j : Journal) (key tag : Nat) (act : State → State × Reply)
    (fresh : j.receipts key = none) :
    arrive key tag act (arrive key tag act j).1 = arrive key tag act j := by
  simp [arrive, fresh]

structure Receiver where
  viewRows : List Int
  effects : Nat
  received : Nat
  inbox : Nat → Option Reply

def receive (key : Nat) (msg : Reply) (r : Receiver) : Receiver :=
  match r.inbox key with
  | some _ => r
  | none => ⟨msg.1, r.effects + (if msg.2.1 then 1 else 0), r.received + 1,
             fun k => if k = key then some msg else r.inbox k⟩

def redeliver (key : Nat) (msg : Reply) (r : Receiver) : Nat → Receiver
  | 0 => r
  | n+1 => receive key msg (redeliver key msg r n)

theorem receive_twice (key : Nat) (msg : Reply) (r : Receiver) :
    receive key msg (receive key msg r) = receive key msg r := by
  cases h : r.inbox key <;> simp [receive, h]

theorem repeat_delivery (key : Nat) (msg : Reply) (r : Receiver) (n : Nat) :
    redeliver key msg r (n+1) = receive key msg r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [redeliver, ih, receive_twice]

abbrev Pending := Nat → Bool

def acknowledge (key : Nat) (msg : Reply) (r : Receiver) (pending : Pending) : Pending :=
  fun i => if i = key ∧ r.inbox key = some msg then false else pending i

theorem ack_twice (key : Nat) (msg : Reply) (r : Receiver) (pending : Pending) :
    acknowledge key msg r (acknowledge key msg r pending) = acknowledge key msg r pending := by
  funext i
  unfold acknowledge
  split <;> rfl

theorem ack_other (key other : Nat) (msg : Reply) (r : Receiver) (pending : Pending)
    (h : other ≠ key) : acknowledge key msg r pending other = pending other := by
  simp [acknowledge, h]

theorem retry_ack (key : Nat) (msg : Reply) (r : Receiver) (n : Nat) (pending : Pending)
    (fresh : r.inbox key = none) :
    acknowledge key msg (redeliver key msg r (n+1)) pending key = false := by
  rw [repeat_delivery]
  simp [acknowledge, receive, fresh]

abbrev Snapshot := Nat × List Int

def advance (s incoming : Snapshot) : Snapshot :=
  if s.1 < incoming.1 then incoming else s

theorem no_regression (s incoming : Snapshot) :
    s.1 ≤ (advance s incoming).1 := by
  unfold advance
  split <;> omega

-- A revision identifies one immutable full snapshot within the stream.
def project (data : Nat → List Int) : List Nat → Snapshot
  | [] => (0, data 0)
  | v :: rest => advance (project data rest) (v, data v)

def latest : List Nat → Nat
  | [] => 0
  | v :: rest => max v (latest rest)

theorem projection (data : Nat → List Int) (xs : List Nat) :
    project data xs = (latest xs, data (latest xs)) := by
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    rw [project, ih, latest]
    by_cases h : latest rest < v
    · simp [advance, h, Nat.max_eq_left (Nat.le_of_lt h)]
    · simp [advance, h, Nat.max_eq_right (Nat.le_of_not_gt h)]

theorem latest_perm {xs ys : List Nat} (h : xs.Perm ys) : latest xs = latest ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [latest, ih]
  | swap => simp only [latest]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem projection_perm (data : Nat → List Int) {xs ys : List Nat} (h : xs.Perm ys) :
    project data xs = project data ys := by
  rw [projection, projection, latest_perm h]

abbrev Change := Nat × Tx × Bool

-- The sender log is in revision order. A missing revision stops the scan.
def ready (seen : List Nat) : List Change → List Change
  | [] => []
  | e :: rest => if e.1 ∈ seen then e :: ready seen rest else []

theorem ready_same {a b : List Nat} (same : ∀ v, v ∈ a ↔ v ∈ b) (log : List Change) :
    ready a log = ready b log := by
  induction log with
  | nil => rfl
  | cons e rest ih => simp only [ready, same, ih]

theorem ready_complete (seen : List Nat) (log : List Change)
    (allSeen : ∀ e ∈ log, e.1 ∈ seen) : ready seen log = log := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    rw [ready, ite_eq_left (allSeen e (by simp)), ih]
    exact fun x hx => allSeen x (List.mem_cons_of_mem _ hx)

def replayDelta (s : State) (seen : List Nat) (log : List Change) :=
  let xs := ready seen log
  (finish s (xs.map fun e => e.2.1), xs.length, (xs.filter fun e => e.2.2).length)

theorem replay_complete (s : State) (seen : List Nat) (log : List Change)
    (allSeen : ∀ e ∈ log, e.1 ∈ seen) :
    replayDelta s seen log =
      (finish s (log.map fun e => e.2.1), log.length, (log.filter fun e => e.2.2).length) := by
  simp only [replayDelta, ready_complete seen log allSeen]

theorem delta_perm (s : State) (log : List Change) {a b : List Nat} (p : a.Perm b) :
    replayDelta s a log = replayDelta s b log := by
  unfold replayDelta
  rw [ready_same (fun _ => p.mem_iff) log]

theorem delta_duplicate (s : State) (log : List Change) (seen : List Nat) (v : Nat) :
    replayDelta s (v :: v :: seen) log = replayDelta s (v :: seen) log := by
  have h : ∀ k, k ∈ v :: v :: seen ↔ k ∈ v :: seen := by simp
  unfold replayDelta
  rw [ready_same h log]

inductive Attempt where
  | drop | lost | ok
  deriving DecidableEq

abbrev Transit := List Nat × List Nat

def tick (q : Transit) (a : Attempt) : Transit :=
  match q.1, a with
  | [], _ => q
  | _, .drop => q
  | v :: _, .lost => (q.1, v :: q.2)
  | v :: vs, .ok => (vs, v :: q.2)

theorem retry_length (q : Transit) (xs : List Attempt) :
    (xs.foldl tick q).1.length = q.1.length - xs.count .ok := by
  induction xs generalizing q with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    rcases q with ⟨qs, seen⟩
    cases qs <;> cases a <;> simp [tick] <;> omega

theorem retry_keeps (v : Nat) (q : Transit) (xs : List Attempt)
    (h : v ∈ q.1 ∨ v ∈ q.2) :
    v ∈ (xs.foldl tick q).1 ∨ v ∈ (xs.foldl tick q).2 := by
  induction xs generalizing q with
  | nil => exact h
  | cons a xs ih =>
    apply ih
    rcases q with ⟨qs, seen⟩
    cases qs <;> cases a <;> simp [tick] at h ⊢ <;> grind

theorem retry_delivers (queue : List Nat) (xs : List Attempt)
    (enough : queue.length ≤ xs.count .ok) :
    (xs.foldl tick (queue, [])).1 = [] ∧
    ∀ v ∈ queue, v ∈ (xs.foldl tick (queue, [])).2 := by
  have done : (xs.foldl tick (queue, [])).1 = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [retry_length]
    exact Nat.sub_eq_zero_of_le enough
  refine ⟨done, fun v hv => ?_⟩
  have h := retry_keeps v (queue, []) xs (.inl hv)
  simpa [done] using h

def attemptsUntil (f : Nat → Attempt) : Nat → List Attempt
  | 0 => []
  | n+1 => attemptsUntil f n ++ [f n]

theorem retry_eventually (f : Nat → Attempt)
    (fair : ∀ n, ∃ m ≥ n, f m = .ok) (queue : List Nat) :
    ∃ n, ∀ t ≥ n, ((attemptsUntil f t).foldl tick (queue, [])).1 = [] ∧
      ∀ v ∈ queue, v ∈ ((attemptsUntil f t).foldl tick (queue, [])).2 := by
  have mono : ∀ a b : Nat, a ≤ b →
      (attemptsUntil f a).count .ok ≤ (attemptsUntil f b).count .ok := by
    intro a b h
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih =>
      rw [attemptsUntil, List.count_append]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  have enough : ∀ k : Nat, ∃ n, k ≤ (attemptsUntil f n).count .ok := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, delivered⟩ := fair n
      refine ⟨m+1, ?_⟩
      rw [attemptsUntil, List.count_append, delivered]
      simpa using Nat.succ_le_succ (Nat.le_trans hn (mono n m hm))
  obtain ⟨n, hn⟩ := enough queue.length
  exact ⟨n, fun t ht => retry_delivers queue _ (Nat.le_trans hn (mono n t ht))⟩

theorem retry_converges (f : Nat → Attempt)
    (fair : ∀ n, ∃ m ≥ n, f m = .ok) (s : State) (log : List Change) :
    ∃ n, ∀ t ≥ n,
      let q := (attemptsUntil f t).foldl tick ((log.map Prod.fst).reverse, [])
      q.1 = [] ∧ replayDelta s q.2 log =
        (finish s (log.map fun e => e.2.1), log.length, (log.filter fun e => e.2.2).length) := by
  obtain ⟨n, hn⟩ := retry_eventually f fair (log.map Prod.fst).reverse
  refine ⟨n, fun t ht => ⟨(hn t ht).1, replay_complete s _ log ?_⟩⟩
  intro e he
  apply (hn t ht).2
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)

-- Move the selected pending revision to the front without reordering the rest.
def prioritize (queue : List Nat) (rank : Nat) : List Nat :=
  let i := rank % queue.length
  match queue.drop i with
  | [] => queue
  | v :: tail => v :: (queue.take i ++ tail)

theorem prioritize_perm (queue : List Nat) (rank : Nat) :
    queue.Perm (prioritize queue rank) := by
  unfold prioritize
  dsimp only
  split
  · exact List.Perm.refl _
  · rename_i v tail h
    have e := List.take_append_drop (rank % queue.length) queue
    rw [h] at e
    have perm := List.perm_middle (l₁ := queue.take (rank % queue.length)) (a := v) (l₂ := tail)
    rw [e] at perm
    exact perm

abbrev RankedAttempt := Nat × Attempt

def tickAt (q : Transit) (a : RankedAttempt) : Transit :=
  let next := tick (prioritize q.1 a.1, q.2) a.2
  (if a.2 = .ok then next.1 else q.1, next.2)

theorem ranked_length (q : Transit) (xs : List RankedAttempt) :
    (xs.foldl tickAt q).1.length = q.1.length - (xs.map Prod.snd).count .ok := by
  induction xs generalizing q with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    have step := retry_length (prioritize q.1 a.1, q.2) [a.2]
    simp only [List.foldl_cons, List.foldl_nil, ← (prioritize_perm q.1 a.1).length_eq] at step
    rcases a with ⟨r,act⟩
    cases act <;> simp [tickAt] at step ⊢ <;> omega

theorem ranked_keeps (v : Nat) (q : Transit) (xs : List RankedAttempt)
    (h : v ∈ q.1 ∨ v ∈ q.2) :
    v ∈ (xs.foldl tickAt q).1 ∨ v ∈ (xs.foldl tickAt q).2 := by
  induction xs generalizing q with
  | nil => exact h
  | cons a rest ih =>
    apply ih
    have perm := (prioritize_perm q.1 a.1).mem_iff (a := v)
    have step := retry_keeps v (prioritize q.1 a.1, q.2) [a.2] (h.imp_left perm.mp)
    simp only [List.foldl_cons, List.foldl_nil] at step
    unfold tickAt
    dsimp only
    split
    · exact step
    · rcases step with hv | hv
      · left
        apply perm.mpr
        cases ha : a.2 <;> cases he : prioritize q.1 a.1 <;> simp_all [tick]
      · exact Or.inr hv

theorem ranked_converges (s : State) (log : List Change) (xs : List RankedAttempt)
    (enough : log.length ≤ (xs.map Prod.snd).count .ok) :
    let q := xs.foldl tickAt ((log.map Prod.fst).reverse, [])
    q.1 = [] ∧ replayDelta s q.2 log =
      (finish s (log.map fun e => e.2.1), log.length, (log.filter fun e => e.2.2).length) := by
  intro q
  have done : q.1 = [] := by
    apply List.eq_nil_of_length_eq_zero
    unfold q
    rw [ranked_length]
    simpa using Nat.sub_eq_zero_of_le enough
  refine ⟨done, replay_complete s _ log ?_⟩
  intro e he
  have h : e.1 ∈ q.1 ∨ e.1 ∈ q.2 :=
    ranked_keeps e.1 _ xs (.inl (List.mem_reverse.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)))
  simpa [done] using h

def rankedUntil (rank : Nat → Nat) (f : Nat → Attempt) : Nat → List RankedAttempt
  | 0 => []
  | n+1 => rankedUntil rank f n ++ [(rank n, f n)]

theorem ranked_outcomes (rank : Nat → Nat) (f : Nat → Attempt) (n : Nat) :
    (rankedUntil rank f n).map Prod.snd = attemptsUntil f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rankedUntil, attemptsUntil, ih]

theorem ranked_eventually (rank : Nat → Nat) (f : Nat → Attempt)
    (fair : ∀ n, ∃ m ≥ n, f m = .ok) (s : State) (log : List Change) :
    ∃ n, ∀ t ≥ n,
      let q := (rankedUntil rank f t).foldl tickAt ((log.map Prod.fst).reverse, [])
      q.1 = [] ∧ replayDelta s q.2 log =
        (finish s (log.map fun e => e.2.1), log.length, (log.filter fun e => e.2.2).length) := by
  obtain ⟨n, hn⟩ := retry_eventually f fair (log.map Prod.fst).reverse
  refine ⟨n, fun t ht => ranked_converges s log _ ?_⟩
  rw [ranked_outcomes]
  have h := congrArg List.length (hn t ht).1
  rw [retry_length] at h
  simp at h
  omega

end GenWal
