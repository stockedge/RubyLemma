theorem approved_used_le_total (used requested total : Nat)
    (h : used + requested <= total) : used <= total := by
  omega
