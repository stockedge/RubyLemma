-- Neutral proof fixture, not an imported project theorem.
theorem within_balance_fixture : forall used total : Nat, used <= total -> used <= total := by
  intro used total h
  exact h
