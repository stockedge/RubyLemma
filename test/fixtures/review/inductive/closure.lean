theorem inductive_closure (used next : Nat) (h : used <= 2)
    (step : Or (And (used + 1 <= 2) (next = used + 1)) (next = used)) : next <= 2 := by
  omega

#print axioms inductive_closure
