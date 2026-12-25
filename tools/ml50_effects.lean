import ML50.Effects
open ML50.ExtendedIR.Effects

#print axioms pure_frame
#print axioms insert_pure
#print axioms effect_order
#print axioms trace_order
#print axioms trace_finish
#print axioms rollback_empty
#print axioms partial_visible
#print axioms http_after_commit
#print axioms queue_after_http
#print axioms atomic_prefix_safety
#print axioms ordered_delivery

#check pure_frame
#check insert_pure
#check effect_order
#check trace_order
#check trace_finish
#check rollback_empty
#check partial_visible
#check http_after_commit
#check queue_after_http
#check atomic_prefix_safety
#check ordered_delivery

def main : IO Unit := do
  for atomic in [true, false] do
    for (index, fault) in [(0, Fault.none), (1, .secondWrite), (2, .http), (3, .queue)] do
      for (event, w) in trace atomic {} (schedule atomic fault) do
        IO.println s!"{atomic},{index},{label event},{w.durable},{w.pending},{w.http},{w.queued}"
