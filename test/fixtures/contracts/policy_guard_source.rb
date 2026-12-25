# frozen_string_literal: true

# Neutral pure-Ruby dependency fixture for the contract registry.
module PolicyGuard
  # Public entry point: PolicyGuard.check?
  module_function

  def call?(actor_role:, required_role:)
    raise ArgumentError, "role is required" if actor_role.to_s.empty?

    actor_role == required_role
  end

  def check?(actor_role:, required_role:)
    call?(actor_role: actor_role, required_role: required_role)
  end
end
