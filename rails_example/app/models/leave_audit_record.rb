# frozen_string_literal: true

class LeaveAuditRecord < ActiveRecord::Base
  self.table_name = "leave_audit_logs"
end
