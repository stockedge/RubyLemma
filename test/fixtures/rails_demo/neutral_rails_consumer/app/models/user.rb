# frozen_string_literal: true

class User < ApplicationRecord
  self.table_name = "users"
  ROLES = %w[member manager].freeze

  def member?
    role == "member"
  end

  def manager?
    role == "manager"
  end
end
