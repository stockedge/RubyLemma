import ML50.ExtendedIR

namespace ML50.Synchronous.PLCopen

structure Sample where
  start : Bool
  cancel : Bool
  deriving Repr, DecidableEq

structure State where
  latched : Bool := false
  elapsed : Nat := 0
  granted : Bool := false
  deriving Repr, DecidableEq

def rung (s : State) (i : Sample) : Bool :=
  (i.start || s.latched) && !i.cancel

def scan (s : State) (i : Sample) : State :=
  let latch := rung s i
  let et := if latch && s.latched then min 20 (s.elapsed + 10) else 0
  ⟨latch, et, latch && decide (20 ≤ et)⟩

def invariant (s : State) : Prop :=
  s.elapsed ≤ 20 ∧ (s.latched = false → s.elapsed = 0) ∧
  (s.granted = true ↔ s.latched = true ∧ s.elapsed = 20)

theorem preserved (s : State) (i : Sample) : invariant (scan s i) := by
  cases h : rung s i <;> cases k : s.latched <;> simp [scan,invariant,h,k] <;> omega

theorem all_scans (xs : List Sample) : invariant (xs.foldl scan {}) := by
  have aux (s : State) (h : invariant s) : invariant (xs.foldl scan s) := by
    induction xs generalizing s with
    | nil => exact h
    | cons i rest ih => exact ih _ (preserved s i)
  exact aux {} (by simp [invariant])

theorem cancelPriority (s : State) (b : Bool) : scan s ⟨b,true⟩ = {} := by
  simp [scan,rung]

theorem noEarlyGrant (s : State) (i : Sample) (h : (scan s i).granted = true) :
    s.latched = true ∧ 10 ≤ s.elapsed ∧ i.cancel = false := by
  cases a : s.latched <;> cases b : i.cancel <;> simp [scan,rung,a,b] at * <;> omega

theorem firstGrant :
    let start : Sample := ⟨true,false⟩
    let hold : Sample := ⟨false,false⟩
    scan (scan (scan {} start) hold) hold = ⟨true,20,true⟩ := rfl

structure Image where
  memory : State
  sampled : Sample
  live : Sample

def publish (image : Image) : State := scan image.memory image.sampled

theorem isolated (s : State) (i a b : Sample) :
    publish ⟨s,i,a⟩ = publish ⟨s,i,b⟩ := rfl

end ML50.Synchronous.PLCopen
