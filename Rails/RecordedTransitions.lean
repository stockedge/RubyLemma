namespace Rails.RecordedTransitions

abbrev Entry (State Arg Result : Type) := (State × Arg) × (Result × State)

variable {State Arg Result : Type}

def step [DecidableEq State] [DecidableEq Arg] (table : List (Entry State Arg Result))
    (s : State) (a : Arg) : Option (Result × State) :=
  (table.find? (fun row => decide (row.1 = (s, a)))).map Prod.snd

variable (next : State → Arg → Option (Result × State))

def run (s : State) : List Arg → Option (List Result × State)
  | [] => some ([], s)
  | a :: rest => do
    let (r, mid) ← next s a
    let (rs, last) ← run mid rest
    return (r :: rs, last)

inductive Trace : State → List Arg → List Result → State → Prop where
  | nil (s : State) : Trace s [] [] s
  | cons {s mid last : State} {a : Arg} {as : List Arg} {r : Result} {rs : List Result}
      (hit : next s a = some (r, mid)) (tail : Trace mid as rs last) :
      Trace s (a :: as) (r :: rs) last

theorem run_iff_trace (s : State) (args : List Arg) (results : List Result) (last : State) :
    run next s args = some (results, last) ↔ Trace next s args results last := by
  constructor
  · induction args generalizing s results with
    | nil =>
      intro h
      cases Option.some.inj h
      exact .nil _
    | cons a rest ih =>
      intro h
      cases hit : next s a with
      | none => simp [run, hit] at h
      | some pair =>
        obtain ⟨r, mid⟩ := pair
        cases tail : run next mid rest with
        | none => simp [run, hit, tail] at h
        | some pair =>
          obtain ⟨rs, finalState⟩ := pair
          simp [run, hit, tail] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .cons hit (ih mid rs tail)
  · intro trace
    induction trace with
    | nil => rfl
    | cons hit _ ih => simp [run, hit, ih]

theorem missing_step (s : State) (a : Arg) (args : List Arg)
    (miss : next s a = none) : run next s (a :: args) = none := by
  simp [run, miss]

theorem trace_unique {s last₁ last₂ : State} {args : List Arg} {rs₁ rs₂ : List Result}
    (a : Trace next s args rs₁ last₁) (b : Trace next s args rs₂ last₂) :
    rs₁ = rs₂ ∧ last₁ = last₂ := by
  rw [← run_iff_trace] at a b
  simpa using a.symm.trans b

end Rails.RecordedTransitions
