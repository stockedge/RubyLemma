module leave_effects {
  pure def plan(approved: bool): List[str] = {
    val reads = ["request_read", "employee_read"]
    if (approved)
      reads.append("request_update").append("audit_insert").append("transaction_commit")
    else
      reads.append("audit_insert").append("transaction_rollback")
  }

  var outcomes: List[List[str]]
  action init = outcomes' = [plan(true), plan(false)]
  action step = outcomes' = outcomes
}
