# frozen_string_literal: true

# Independent, hand-written Ruby reference for the limited create/approve
# policy decision. It is the compiler-free side of the dual-path check: no Lean
# and no generated code are involved. The reduced spec is the source of truth.

module CreateApproveReference
  FAILED = 422
  CREATED = 201
  OK = 200

  def self.create_decision(total, used, days)
    return [FAILED, used] unless days.is_a?(Integer) && days.positive?
    return [CREATED, used] if used + days <= total

    [FAILED, used]
  end

  def self.approve_decision(total, used, days, already_approved)
    return [OK, used] if already_approved == true
    return [OK, used + days] if used + days <= total

    [FAILED, used]
  end
end
