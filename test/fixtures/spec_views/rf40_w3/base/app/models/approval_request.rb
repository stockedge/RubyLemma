# frozen_string_literal: true

class ApprovalRequest < ApplicationRecord
  self.table_name = "approval_requests"

  def fee_within_limit?(amount)
    amount <= 100
  end
end
