# frozen_string_literal: true

module AuditCallback
  def self.before_approval(record)
    record.audit_approval!
  end
end
