# frozen_string_literal: true

require_relative "rails_effect_contract"

# Runtime adapter for the deliberately finite Rails effect alphabet represented in Quint.
module LeaveEffects
  EFFECTS = RailsEffectContract::ALPHABET
  INTERNAL_TABLES = %w[ar_internal_metadata schema_migrations].freeze
  Event = Data.define(:kind, :table, :operation, :name)
  module_function

  # This observer accepts only SQL statements in the finite classified subset.
  # Its output is an observed SQL trace; it does not establish equivalence with
  # arbitrary Rails callbacks, external effects, or database isolation behavior.
  def classify(sql)
    statement = sql.to_s.strip
    return nil if statement.empty?
    raise "multi-statement SQL is unsupported: #{statement}" if statement.include?(";")

    if statement.match?(/\ABEGIN(?:\s+(?:DEFERRED|IMMEDIATE|EXCLUSIVE))?(?:\s+TRANSACTION)?\s*\z/i)
      return ["transaction_begin", nil, "begin"]
    end

    if (match = statement.match(/\A(COMMIT|ROLLBACK)(?:\s+TRANSACTION)?\s*\z/i))
      operation = match[1].downcase
      kind = { "commit" => "transaction_commit", "rollback" => "transaction_rollback" }.fetch(operation)
      return [kind, nil, operation]
    end

    operation = case statement
                when /\ASELECT\b/i then "select"
                when /\AINSERT\b/i then "insert"
                when /\AUPDATE\b/i then "update"
                else
                  raise "unsupported SQL effect: #{statement}"
                end
    table_match = if operation == "insert"
                    statement.match(/\AINSERT\s+INTO\s+["`]?([a-z_][a-z_0-9]*)/i)
                  elsif operation == "update"
                    statement.match(/\AUPDATE\s+["`]?([a-z_][a-z_0-9]*)/i)
                  else
                    statement.match(/\bFROM\s+["`]?([a-z_][a-z_0-9]*)/i)
                  end
    raise "cannot identify SQL table for supported effect: #{statement}" unless table_match

    references = statement.scan(/\b(?:FROM|JOIN)\s+["`]?([a-z_][a-z_0-9]*)/i).flatten
    if operation == "select"
      raise "joined or multi-table reads are unsupported: #{statement}" unless references.length == 1
    elsif statement.match?(/\b(?:FROM|JOIN|SELECT)\b/i)
      raise "write statements with subqueries are unsupported: #{statement}"
    end

    table = table_match[1].downcase
    return nil if INTERNAL_TABLES.include?(table)

    kind = case [operation, table]
           in ["select", "employees"] then "employee_read"
           in ["select", "leave_requests"] then "request_read"
           in ["select", "leave_audit_logs"] then "audit_read"
           in ["insert", "leave_requests"] then "request_insert"
           in ["insert", "leave_audit_logs"] then "audit_insert"
           in ["update", "employees"] then "employee_update"
           in ["update", "leave_requests"] then "request_update"
           else raise "unsupported SQL effect on #{table}: #{operation}"
           end
    [kind, table, operation]
  end

  # Writes are only accepted inside a single explicit transaction. Reads may
  # happen before or after it; savepoints and nested transactions are rejected.
  # Rollback is recorded by the classifier but is deliberately not accepted by
  # the successful-operation trace contract.
  def validate!(events)
    in_transaction = false
    events.each do |event|
      case event.kind
      when "transaction_begin"
        raise "nested transaction effects are unsupported" if in_transaction

        in_transaction = true
      when "transaction_rollback"
        raise "rollback effects are outside the verified Rails subset"
      when "transaction_commit"
        raise "transaction close without begin" unless in_transaction

        in_transaction = false
      when "request_insert", "employee_update", "request_update", "audit_insert"
        raise "write effect outside a transaction: #{event.kind}" unless in_transaction
      end
    end
    raise "effect trace ends inside a transaction" if in_transaction

    true
  end

  def subscribe
    events = []
    callback = lambda do |_name, _started, _finished, _id, payload|
      sql = payload.fetch(:sql, "")
      next if payload[:name].to_s == "SCHEMA"

      classified = classify(sql)
      next unless classified

      kind, table, operation = classified
      raise "unmodeled effect kind: #{kind}" unless EFFECTS.include?(kind)

      events << Event.new(kind, table, operation, payload[:name])
    end
    result = ActiveSupport::Notifications.subscribed(callback, "sql.active_record") { yield }
    validate!(events)
    [result, events]
  end
end
