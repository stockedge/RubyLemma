require_relative "gen_db_delta"

module RailsFormal
  module GenTransactionObservation
    module_function

    def compare(unit, entry, doc)
      unknown = { "status" => "unknown" }

      return unknown unless Hash === unit && Hash === entry && Hash === doc
      return unknown unless doc["truncated"] == false && doc["errors"] == 0
      return unknown unless Hash === doc["example_sites"] && Hash === doc["examples"]

      matches = doc["example_sites"].select do |_id, site|
        Array === site && site == [unit["path"], entry["line"], unit["sha256"]]
      end
      return unknown unless matches.size == 1

      example_id = matches.keys.first
      return unknown unless doc["examples"][example_id] == "passed"

      threads = unit.fetch("thread_models")
      return unknown unless threads.count { |item| item["line"] == entry["line"] } == 1 && threads.include?(entry)

      scoped = doc.fetch("events").select { |e| e["example"] == example_id && e["event"] == "sql.active_record" }
      return unknown unless scoped.all? { |e| e["exception"] == false }

      scoped.reject! { |e| e["operation"] == "SELECT" }

      thread_ids = scoped.map { |event| event["thread"] }.uniq
      connections = scoped.map { |event| event["connection"] }.uniq
      return unknown unless thread_ids.size == 1 && !thread_ids.first.nil?
      return unknown unless connections.size == 1 && !connections.first.nil?

      model = entry["model"]
      return unknown unless Hash === model && Hash === model["db"] && Array === model["threads"] && model["threads"].size == 1

      groups = {}
      model["db"].each_key do |key|
        return unknown unless String === key
        parts = key.split(".", 2)
        return unknown unless parts.size == 2 && !parts[0].empty? && !parts[1].empty?
        groups[parts[0]] ||= []
        groups[parts[0]] << key
      end

      cursor = 0
      row_digests = {}
      groups.each do |_table, columns|
        begin_event = scoped[cursor]
        insert_event = scoped[cursor + 1]
        commit_event = scoped[cursor + 2]
        return unknown unless begin_event && insert_event && commit_event
        return unknown unless begin_event["operation"] == "BEGIN"
        return unknown unless insert_event["operation"] == "INSERT" && insert_event["affected_rows"] == 1
        return unknown unless commit_event["operation"] == "COMMIT"

        columns.each do |column|
          attribute = column.split(".", 2).last
          pair = insert_event.fetch("insert_fields").fetch(attribute)
          return unknown unless Array === pair && pair.size == 2
          initial_digest = GenDbDelta.digest(model["db"].fetch(column))
          row_digest = pair[1]
          return unknown unless pair[0] == initial_digest
          return unknown unless String === row_digest && row_digest.match?(/\A[0-9a-f]{64}\z/)
          return unknown if row_digests.key?(column)
          row_digests[column] = row_digest
        end

        cursor += 3
      end
      return unknown unless row_digests.values.uniq.size == row_digests.size

      ops = model["threads"].fetch(0, nil)
      return unknown unless Array === ops

      updates = 0
      savepoints = []

      ops.each do |op|
        event = scoped[cursor]
        return unknown unless Array === op && event

        case op[0]
        when "begin"
          return unknown unless event["operation"] == "BEGIN"
        when "commit"
          return unknown unless event["operation"] == "COMMIT"
        when "savepoint"
          return unknown unless event["operation"] == "SAVEPOINT"
          digest = event["savepoint_digest"]
          return unknown if digest.nil?
          savepoints << digest
        when "release"
          return unknown unless event["operation"] == "RELEASE"
          digest = event["savepoint_digest"]
          return unknown unless !digest.nil? && savepoints.last == digest
          savepoints.pop
        when "db_add"
          key = op[1]
          row_digest = row_digests[key]
          return unknown unless row_digest
          delta = op[2]
          return unknown unless Integer === delta
          return unknown unless event["operation"] == "UPDATE"
          return unknown unless event["row_digest"] == row_digest
          return unknown unless event["delta_digest"] == GenDbDelta.digest(delta)
          return unknown unless event["affected_rows"] == 1
          updates += 1
        else
          return unknown
        end

        cursor += 1
      end

      return unknown unless cursor == scoped.length && savepoints.empty?

      { "status" => "observed", "scope" => "sql_sequence", "example" => example_id, "updates" => updates }
    rescue StandardError
      { "status" => "unknown" }
    end
  end
end
