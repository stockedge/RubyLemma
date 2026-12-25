import Rails.LeaveApprovalRefinement

namespace Rails.LeaveApprovalRefinement

open Rails.TraceRefinement

/-- Empty application state at the request boundary. The concrete transaction
store and raw log are erased by 'relates'. HTTP statuses are observed on
visible events, not by reading the lastStatus field after an internal step. -/
def initialConcrete (totalDays : Nat) : ConcreteState totalDays where
  world := ⟨0, [], []⟩
  transactionStore := 0
  effectLog := []
  lastStatus := 200
  withinTotal := Nat.zero_le _
  positiveRequests := by simp

def initialAbstract : Rails.ApplicationWorld.State := ⟨0, [], []⟩

theorem initial_related (totalDays : Nat) :
    relates totalDays (initialConcrete totalDays) initialAbstract := rfl

/-- Conditional trace theorem for the application-world Quint template.
It does not assert that the scalar rails_core.qnt covers arbitrary request IDs. -/
theorem from_initial_preserves_observations_and_safety
    (totalDays : Nat) {events : List (TraceEvent VisibleEvent)}
    {finalState : ConcreteState totalDays}
    (run : Executes (concreteSystem totalDays) events (initialConcrete totalDays) finalState) :
    Executes (quintSystem totalDays) (visibleTrace events) initialAbstract finalState.world ∧
    finalState.world.usedDays ≤ totalDays ∧
    visibleEventsTransactionSafe (visibleTrace events) := by
  obtain ⟨bound, after, steps, same⟩ := railsConcrete_preserves_within_balance totalDays run
  exact ⟨same.symm ▸ steps, bound, railsConcrete_preserves_visible_trace_safety totalDays run⟩

end Rails.LeaveApprovalRefinement
