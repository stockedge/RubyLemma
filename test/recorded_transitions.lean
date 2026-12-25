import Rails.RecordedTransitions

open Rails.RecordedTransitions

def charges : List (Entry Int Int Int) :=
  [((10, 2), (8, 8)), ((8, 2), (6, 6)), ((6, 1), (5, 5))]

example : run (step charges) 10 [2, 2, 1] = some ([8, 6, 5], 5) := by decide
example : run (step charges) 10 [2, 1] = none := by decide
example : run (step charges) 8 [2] ≠ some ([8], 8) := by decide
example : Trace (step charges) 10 [2, 2, 1] [8, 6, 5] 5 := by
  rw [← run_iff_trace]
  decide
example : ¬ Trace (step charges) 10 [2, 1] [8, 7] 7 := by
  rw [← run_iff_trace]
  decide
