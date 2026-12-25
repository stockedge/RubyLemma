# frozen_string_literal: true

class ApprovalRequest < ApplicationRecord
  self.table_name = "approval_requests"
  STATUSES = %w[pending approved].freeze

  def pending?
    status == "pending"
  end

  def approved?
    status == "approved"
  end
end
