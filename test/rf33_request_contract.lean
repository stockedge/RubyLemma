import Rails.RequestCreation

open Examples.Authorization Rails.RequestCreation

-- Check the exact authorized retry and conflict conclusions, independently of proof bodies.
example (c : Config) (s : State) (id : Nat) (k : String) (r : RequestRow)
    (auth : authorizeLeave c.actor .request c.owner = true)
    (found : findByKey k s.rows = some r)
    (sameId : r.id = id) (sameDays : r.requestedDays = c.requestDays) :
    (create c id k s).1 = s ∧ (create c id k s).2 = .replayed :=
  retry_does_not_add_row c s id k r auth found sameId sameDays

example (c : Config) (s : State) (id : Nat) (k : String) (r : RequestRow)
    (auth : authorizeLeave c.actor .request c.owner = true)
    (found : findByKey k s.rows = some r)
    (different : r.id ≠ id ∨ r.requestedDays ≠ c.requestDays) :
    (create c id k s).1 = s ∧ (create c id k s).2 = .conflict :=
  payload_conflict_preserves_existing_rows c s id k r auth found different

#print axioms Rails.RequestCreation.retry_does_not_add_row
#print axioms Rails.RequestCreation.payload_conflict_preserves_existing_rows
