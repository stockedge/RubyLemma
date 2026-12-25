# frozen_string_literal: true

class Tenant < ApplicationRecord
  self.table_name = "tenants"

  def self.find_by_key(key)
    find_by(key: key)
  end
end
