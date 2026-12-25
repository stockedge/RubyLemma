-- Neutral proof fixture; it is not imported into the project theorem audit.
theorem rule_evidence_graph_within_balance :
    forall used total : Nat, used <= total -> used <= total := by
  intro used total h
  exact h
