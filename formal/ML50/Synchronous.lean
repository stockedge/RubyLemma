import ML50.Core

namespace ML50.Synchronous

structure Input where
  reset : Bool
  enable : Bool
  data : Bool
  deriving DecidableEq, Repr

structure State where
  first : Bool := false
  second : Bool := false
  age : Nat := 0
  lamp : Bool := false
  deriving DecidableEq, Repr

def valid (s : State) : Prop := s.age ≤ 2 ∧ (s.lamp = true ↔ s.age = 2)

def advance (s : State) (i : Input) : Nat :=
  if i.data then min (s.age + 1) 2 else 0

-- The two registers read the same pre-edge image.
def tick (s : State) (i : Input) : State :=
  if i.reset then {}
  else if i.enable then ⟨i.data, s.first, advance s i, decide (advance s i = 2)⟩
  else s

structure Scan where
  sample : Input
  work : State
  published : State

def compute (s : State) (image : Input) : State :=
  if image.reset then { lamp := s.lamp }
  else if image.enable then { tick s image with lamp := s.lamp }
  else s

def publish (w : State) : State := { w with lamp := decide (w.age = 2) }

def scan (s : State) (image _late : Input) : Scan :=
  let w := compute s image
  ⟨image, w, publish w⟩

theorem reset_priority (s : State) (en d : Bool) : tick s ⟨true,en,d⟩ = {} := rfl

theorem disabled_holds (s : State) (d : Bool) : tick s ⟨false,false,d⟩ = s := rfl

theorem pipeline (s : State) (d : Bool) : (tick s ⟨false,true,d⟩).second = s.first := rfl

theorem late_ignored (s : State) (i a b : Input) : scan s i a = scan s i b := rfl

theorem initial_valid : valid {} := by simp [valid]

theorem output_held (s : State) (i : Input) : (compute s i).lamp = s.lamp := by
  unfold compute
  split <;> simp
  split <;> rfl

theorem invariant (s : State) (i : Input) (h : valid s) : valid (tick s i) := by
  unfold tick
  split
  · exact initial_valid
  split
  · simp [valid, advance]; split <;> simp [Nat.min_le_right]
  · exact h

theorem scan_tick (s : State) (i late : Input) (h : valid s) :
    (scan s i late).published = tick s i := by
  change publish (compute s i) = tick s i
  have eq : decide (s.age = 2) = s.lamp := by
    cases hl : s.lamp <;> simp_all [valid]
  unfold compute
  split
  next hr => simp [publish, tick, hr]
  next hr =>
    split
    next he => simp [publish, tick, hr, he]
    next he => simp [publish, tick, hr, he, eq]

theorem trace_valid (xs : List Input) (s : State) (h : valid s) :
    valid (xs.foldl tick s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (invariant s i h)

def states : List State :=
  [{}, ⟨true,false,1,false⟩, ⟨false,true,0,false⟩, ⟨true,true,2,true⟩]

theorem closed (s : State) (i : Input) (h : s ∈ states) : tick s i ∈ states := by
  simp only [states, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    obtain ⟨r,e,d⟩ := i <;> cases r <;> cases e <;> cases d <;> decide

theorem reachable_subset (xs : List Input) (s : State) (h : s ∈ states) :
    xs.foldl tick s ∈ states := by
  induction xs generalizing s with
  | nil => exact h
  | cons i rest ih => exact ih _ (closed s i h)

end ML50.Synchronous
