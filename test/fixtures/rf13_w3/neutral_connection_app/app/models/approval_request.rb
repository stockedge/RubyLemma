# frozen_string_literal: true

class ApprovalRequest
  self.table_name = "approval_requests"

  def pending?
    status == "pending"
  end
end
