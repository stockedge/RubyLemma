# frozen_string_literal: true

# Independent, hand-written Ruby reference for the neutral authorization core.
# It is the compiler-free side of the dual-path check: no Lean or generated
# code is involved. The reduced business spec is the source of truth for the
# expected decisions; this file must not import the generated module.
module NeutralAuthorizationReference
  def self.authorize(role:, action:, resource:)
    department = role[:department]
    same_department = !department.nil? && department == resource.fetch(:department)
    archived = resource.fetch(:archived)

    case [role.fetch(:kind).to_sym, action.fetch(:kind).to_sym]
    when [:admin, :read] then true
    when [:admin, :approve], [:admin, :delete] then !archived
    when [:manager, :read] then same_department
    when [:manager, :approve]
      same_department && !archived && action.fetch(:amount) <= resource.fetch(:approval_limit)
    when [:manager, :delete] then false
    when [:member, :read] then same_department && !archived
    when [:member, :approve], [:member, :delete] then false
    else false
    end
  end

  def self.authorize_leave(actor:, action:, owner:)
    same_person = actor.fetch(:employee_id) == owner.fetch(:employee_id)
    case action.fetch(:kind).to_sym
    when :view then same_person || supervises(actor.fetch(:role), owner.fetch(:role))
    when :request then same_person
    when :approve then !same_person && supervises(actor.fetch(:role), owner.fetch(:role))
    else false
    end
  end

  def self.supervises(supervisor, subordinate)
    case supervisor.fetch(:kind).to_sym
    when :admin then true
    when :manager
      subordinate.fetch(:kind).to_sym == :member &&
        supervisor.fetch(:department) == subordinate.fetch(:department)
    else false
    end
  end
end
