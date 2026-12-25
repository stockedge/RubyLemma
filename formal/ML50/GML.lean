import ML50.ExtendedIR

namespace ML50.ExtendedIR.GML

/-- Scores are exact half points, represented by twice their value. -/
inductive Target where
  | missing
  | nobody
  | live
  deriving DecidableEq, Repr

inductive Phase where
  | beginStep
  | step
  | endStep
  deriving DecidableEq, Repr

inductive Status where
  | waiting
  | absent
  | playing
  | won
  deriving DecidableEq, Repr

structure Actor where
  target : Target
  score : Int
  bonus : Int
  pending : Int := 0
  status : Status := .waiting
  deriving DecidableEq, Repr

def tick (goal : Int) (a : Actor) : Phase → Actor
  | .beginStep =>
    { a with pending := if a.target == .live then a.bonus else 0 }
  | .step => { a with score := a.score + a.pending }
  | .endStep =>
    let result := match a.target with
      | .missing => Status.waiting
      | .nobody => Status.absent
      | .live => if goal ≤ a.score then Status.won else Status.playing
    { a with status := result, pending := 0 }

def frame (g : Int) (a : Actor) : Actor :=
  [Phase.beginStep, .step, .endStep].foldl (tick g) a

def spec (g : Int) (a : Actor) : Actor :=
  match a.target with
  | .missing => { a with pending := 0, status := .waiting }
  | .nobody => { a with pending := 0, status := .absent }
  | .live => { a with score := a.score + a.bonus, pending := 0,
                       status := if a.score + a.bonus < g then .playing else .won }

theorem frame_correct (g : Int) (a : Actor) : frame g a = spec g a := by
  obtain ⟨t,s,b,p,r⟩ := a
  cases t <;> simp [frame, tick, spec]
  split <;> split <;> first | rfl | omega

abbrev World := Actor × Actor

def dispatch (g : Int) (p : Phase) (first : Bool) (w : World) : World :=
  if first then (tick g w.1 p, w.2) else (w.1, tick g w.2 p)

theorem isolated (g : Int) (p : Phase) (w : World) :
    (dispatch g p true w).2 = w.2 ∧ (dispatch g p false w).1 = w.1 := by
  exact ⟨rfl,rfl⟩

def both (g : Int) (p : Phase) (first : Bool) (w : World) : World :=
  dispatch g p (!first) (dispatch g p first w)

theorem independent (g : Int) (p : Phase) (x : Bool) (w : World) :
    both g p x w = (tick g w.1 p, tick g w.2 p) := by cases x <;> rfl

theorem all_orders (g : Int) (w : World) (x y z : Bool) :
    both g .endStep z (both g .step y (both g .beginStep x w)) =
      (spec g w.1, spec g w.2) := by
  simp only [independent, ← frame_correct]
  rfl

theorem badOrder :
    let a : Actor := ⟨.live, 19, 1, 0, .waiting⟩
    ([Phase.step, .beginStep, .endStep].foldl (tick 20) a).status ≠
      (frame 20 a).status := by decide

end ML50.ExtendedIR.GML
