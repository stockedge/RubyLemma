# frozen_string_literal: true

# Neutral authorization fixture for the evaluation matrix. It is deliberately
# small: the matrix evaluates verification methods, not this policy's product
# choices. No customer, tenant, or proprietary rule is encoded here.
module NeutralAuthorization
  def self.decide(role:, own_department:, resource_department:, archived:, action:)
    return false if archived && action != :read

    case role
    when :admin then true
    when :manager then own_department == resource_department
    when :member then own_department == resource_department && action == :read
    else false
    end
  end
end
