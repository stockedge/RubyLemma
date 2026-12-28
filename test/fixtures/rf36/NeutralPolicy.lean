namespace Rf36NeutralPolicy

-- Non-integers are represented by none. Invalid inputs precede authorization.
def decideLeave (role actorTenant requestTenant : String)
    (actor requester total used requested : Option Int) : Option Bool :=
  match actor, requester, total, used, requested with
  | some a, some r, some t, some u, some q =>
    if t < 0 ∨ u < 0 ∨ u > t ∨ q ≤ 0 then none
    else some (decide (role = "manager" ∧ actorTenant = requestTenant ∧ a ≠ r ∧ q ≤ t - u))
  | _, _, _, _, _ => none

theorem approval_iff (role x y : String) (a r t u q : Int) :
    decideLeave role x y (some a) (some r) (some t) (some u) (some q) = some true ↔
      role = "manager" ∧ x = y ∧ a ≠ r ∧ 0 ≤ u ∧ 0 < q ∧ u + q ≤ t := by
  simp only [decideLeave]
  split <;> simp_all <;> omega

theorem invalid_iff (role x y : String) (a r t u q : Int) :
    decideLeave role x y (some a) (some r) (some t) (some u) (some q) = none ↔
      u < 0 ∨ t < u ∨ q ≤ 0 := by
  simp only [decideLeave]
  split <;> simp_all <;> omega

theorem noninteger_request (role x y : String) (a r t u : Option Int) :
    decideLeave role x y a r t u none = none := by
  cases a <;> cases r <;> cases t <;> cases u <;> rfl

#print axioms approval_iff
#print axioms invalid_iff
#print axioms noninteger_request

end Rf36NeutralPolicy
