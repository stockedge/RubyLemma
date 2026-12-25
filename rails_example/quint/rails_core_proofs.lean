module

public import Quint

set_option veil.smt.trust false

quint_module "./rails_core.qnt" (main := rails_core)
  (invariants := [within_balance, approvals_match_usage, transactions_closed, approved_has_request_row])

#check_invariants
#gen_theorems

theorem within_balance_holds : holds% within_balance := by
  holds_by_invariants

theorem approvals_match_usage_holds : holds% approvals_match_usage := by
  holds_by_invariants

theorem transactions_closed_holds : holds% transactions_closed := by
  holds_by_invariants

theorem approved_has_request_row_holds : holds% approved_has_request_row := by
  holds_by_invariants

end rails_core
