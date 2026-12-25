# frozen_string_literal: true

# SAMPLE ONLY: append-only in-memory log, lost on restart and invisible to other processes.
# Replace with an insert-only table (no UPDATE/DELETE grant for the app role) or an external
# audit sink.
module LeaveAuditLog
  Entry = Data.define(:sequence, :event, :actor_id, :employee_id, :request_id, :detail, :recorded_at)

  @entries = []
  @mutex = Mutex.new

  class << self
    # Deliberately no update/delete/reset: tests compare against `entries.size` taken beforehand.
    def append(event:, actor_id:, employee_id:, request_id: nil, detail: nil)
      @mutex.synchronize do
        entry = Entry.new(
          sequence: @entries.size + 1, event: event, actor_id: actor_id, employee_id: employee_id,
          # Data.define does not freeze its members, so a caller could rewrite a stored detail or
          # timestamp in place.
          request_id: request_id, detail: detail&.dup&.freeze, recorded_at: Time.now.utc.freeze
        )
        @entries << entry
        # Not the result of `<<`: that is the live backing array.
        entry
      end
    end

    def entries
      @mutex.synchronize { @entries.dup.freeze }
    end
  end
end
