import ML50.Policy

#print axioms ML50.Policy.correct
#print axioms ML50.Policy.payment_bound
#print axioms ML50.Policy.boundary

def main : IO Unit := do
  for r in [:5] do
    for a in [:1003] do
      IO.println (ML50.Policy.render (Int.ofNat r - 1) (Int.ofNat a - 1))
