# frozen_string_literal: true

# Neutral business-rule oracle used to exercise witness -> runtime -> resynthesis.
class AdminPolicy
  def self.allowed?(admin, _active)
    admin
  end
end

class AdminAndActivePolicy
  def self.allowed?(admin, active, _enabled = nil)
    admin && active
  end
end

class RaisingAdminPolicy
  def self.allowed?(_admin, active)
    raise "oracle error" unless active

    true
  end
end
