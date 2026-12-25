# frozen_string_literal: true

# Test-only runtime support for the neutral fixture inside the isolated real
# Rails replay. It does not modify target files or business guards.
Rails.application.config.to_prepare do
  unless LeaveRequest.reflect_on_association(:owner)
    LeaveRequest.belongs_to :owner, class_name: "Employee", foreign_key: :employee_id, optional: true
  end
  LeaveRequest.class_eval do
    unless method_defined?(:audit_approval!)
      define_method(:audit_approval!) do
        ($rf03_replay_effects ||= []) << {
          "kind" => "audit_write",
          "operation" => "record.audit_approval!"
        }
        true
      end
    end
  end
end

module ExternalGateway
  def self.quote(amount)
    ($rf03_replay_effects ||= []) << {
      "kind" => "external_api",
      "operation" => "ExternalGateway.quote"
    }
    1000 + amount
  end
end
