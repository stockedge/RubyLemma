import ML50.ExtendedIR

namespace ML50.ExtendedIR.LabVIEW

structure Cluster where
  status : Bool
  code : Int32
  source : String
  deriving DecidableEq, Repr

structure Sample where
  value : Int32
  low : Int32
  high : Int32
  previous : Bool
  errorIn : Cluster

inductive Wire where
  | i32 (n : Int32)
  | bit (b : Bool)
  | cluster (c : Cluster)

def decode : List Wire → Option Sample
  | [.i32 x, .i32 lo, .i32 hi, .bit prev, .cluster e] =>
    if lo < hi then some ⟨x, lo, hi, prev, e⟩ else none
  | _ => none

theorem illTyped (b : Bool) (tail : List Wire) : decode (.bit b :: tail) = none := rfl

theorem invalidBand (x lo hi : Int32) (p : Bool) (e : Cluster) (h : hi ≤ lo) :
    decode [.i32 x, .i32 lo, .i32 hi, .bit p, .cluster e] = none := by
  simp [decode, h]

structure Frame where
  rising : Option Bool := none
  falling : Option Bool := none
  deriving DecidableEq

inductive Node where
  | upper
  | lower

def fire (s : Sample) (f : Frame) : Node → Option Frame
  | .upper => if f.rising.isSome then none else
      some { f with rising := some (decide (s.high ≤ s.value)) }
  | .lower => if f.falling.isSome then none else
      some { f with falling := some (decide (s.value ≤ s.low)) }

theorem once (s : Sample) (n : Node) (f : Frame) :
    (fire s f n).bind (fun g => fire s g n) = none := by
  cases n <;> simp [fire] <;> split <;> rfl

theorem commute (s : Sample) (f : Frame) :
    (fire s f .upper).bind (fun g => fire s g .lower) =
    (fire s f .lower).bind (fun g => fire s g .upper) := by
  obtain ⟨a,b⟩ := f
  cases a <;> cases b <;> rfl

def joinFrame (s : Sample) (f : Frame) : Option (Bool × Cluster) := do
  let up ← f.rising
  let down ← f.falling
  return (if s.errorIn.status then s.previous else up || (s.previous && !down), s.errorIn)

theorem waitBoth (s : Sample) (n : Node) :
    (fire s {} n).bind (joinFrame s) = none := by cases n <;> rfl

def run (s : Sample) (order : List Node) : Option (Bool × Cluster) := do
  let f ← order.foldlM (fire s) {}
  joinFrame s f

def spec (s : Sample) : Bool × Cluster :=
  (if s.errorIn.status then s.previous else
    if s.value ≤ s.low then false else
    if s.high ≤ s.value then true else s.previous, s.errorIn)

theorem correct (s : Sample) (h : s.low < s.high) :
    run s [.upper,.lower] = some (spec s) := by
  change some (if s.errorIn.status then s.previous else
    decide (s.high ≤ s.value) || (s.previous && !decide (s.value ≤ s.low)), s.errorIn) = _
  by_cases l : s.value ≤ s.low
  · have u : ¬ s.high ≤ s.value := by
      simp only [Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt] at *
      omega
    cases e : s.errorIn.status <;> simp [spec, l, u, e]
  · by_cases u : s.high ≤ s.value <;> simp [spec, l, u]

theorem reverseCorrect (s : Sample) (h : s.low < s.high) :
    run s [.lower,.upper] = some (spec s) := correct s h

end ML50.ExtendedIR.LabVIEW
