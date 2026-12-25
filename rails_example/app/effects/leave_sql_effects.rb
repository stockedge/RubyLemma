# frozen_string_literal: true

module LeaveSqlWorkflow
  def self.request_eligible?(total_days, used_days, requested_days, tenure_months, min_tenure)
    requested_days > 0 && tenure_months >= min_tenure && used_days + requested_days <= total_days
  end

  def self.create_request_tx(emp_id, total_days, used_days, requested_days, tenure_months, min_tenure, req_key)
    ok = self.request_eligible?(total_days, used_days, requested_days, tenure_months, min_tenure)
    LeanRuby::Effects.transaction do
      existing = LeanRuby::Effects.db_read("REQ_BY_KEY|" + emp_id.to_s + "|" + req_key)
      return "replayed" if existing != nil
      raise "rejected_policy" unless ok

      LeanRuby::Effects.db_execute("INSERT_REQ|" + emp_id.to_s + "|" + requested_days.to_s + "|" + req_key)
      LeanRuby::Effects.db_execute("INSERT_AUDIT|leave_requested|" + emp_id.to_s + "|" + emp_id.to_s)
      "created"
    end
  end

  def self.approve_request_tx(authorized, actor_id, emp_id, req_id, total_days, used_days, requested_days, tenure_months, min_tenure, already_approved)
    return "forbidden" unless authorized

    LeanRuby::Effects.transaction do
      return "replayed" if already_approved
      ok = self.request_eligible?(total_days, used_days, requested_days, tenure_months, min_tenure)
      raise "rejected_balance" unless ok

      LeanRuby::Effects.db_execute("CONSUME_BALANCE|" + emp_id.to_s + "|" + requested_days.to_s)
      LeanRuby::Effects.db_execute("MARK_APPROVED|" + req_id.to_s + "|" + actor_id.to_s)
      LeanRuby::Effects.db_execute("INSERT_AUDIT|leave_approved|" + actor_id.to_s + "|" + emp_id.to_s)
      "approved"
    end
  end
end
