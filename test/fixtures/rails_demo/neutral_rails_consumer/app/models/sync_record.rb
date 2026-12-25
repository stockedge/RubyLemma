# frozen_string_literal: true

class SyncRecord < ApplicationRecord
  self.table_name = "sync_records"

  def synced?
    status == "synced"
  end
end
