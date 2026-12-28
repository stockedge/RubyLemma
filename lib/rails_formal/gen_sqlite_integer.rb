# frozen_string_literal: true

require_relative "gen_transaction_agreement"

module RailsFormal
  module GenSqliteInteger
    module_function

    INT64 = (-(2**63)..(2**63 - 1)).freeze

    def check(dir, model)
      guard = catch(:unsupported) { GenTransactionAgreement.program(model) }
      return { "status" => "unknown" } unless guard

      db = model["db"]
      final_db = model.dig("final", "db")
      valid_db = db.is_a?(Hash) && !db.empty? && db.values.all? { |value| value.is_a?(Integer) }
      valid_final = final_db.is_a?(Hash) &&
                    final_db.keys.all? { |key| db.key?(key) } &&
                    final_db.values.all? { |value| value.is_a?(Integer) }
      return { "status" => "unknown" } unless valid_db && valid_final

      result = replay(model)
      return result unless result["status"] == "observed"

      bounds = GenAudit.verify(dir, "sqlite_integer.lean", certificate(model))
      result.merge(
        "bounds" => bounds,
        "status" => bounds["status"] == "proved" ? "observed" : bounds["status"]
      )
    rescue LoadError
      { "status" => "blocked", "reason" => "sqlite3" }
    rescue StandardError
      { "status" => "unknown" }
    end

    def replay(model)
      require "sqlite3"

      expected = model.fetch("db").dup
      db = SQLite3::Database.new(":memory:")

      begin
        db.execute("CREATE TABLE cells(id INTEGER PRIMARY KEY, value INTEGER NOT NULL)")

        fields = model.fetch("db").keys
        fields.each_with_index do |field, index|
          value = expected.fetch(field)
          unless value.is_a?(Integer) && INT64.cover?(value)
            return { "status" => "unknown", "reason" => "initial_range", "field" => field }
          end

          db.execute("INSERT INTO cells(id, value) VALUES (?, ?)", [index, value])
        end

        model.fetch("threads").first.each_with_index do |command, step|
          case command.first
          when "begin"
            db.execute("BEGIN")
          when "commit"
            db.execute("COMMIT")
          when "savepoint"
            db.execute("SAVEPOINT replay")
          when "release"
            db.execute("RELEASE SAVEPOINT replay")
          when "db_add"
            field = command[1]
            delta = command[2]

            unless INT64.cover?(delta)
              return { "status" => "unknown", "reason" => "delta_range", "step" => step }
            end

            index = fields.index(field)
            expected[field] += delta
            db.execute("UPDATE cells SET value = value + ? WHERE id = ?", [delta, index])
            actual, storage = db.get_first_row("SELECT value, typeof(value) FROM cells WHERE id = ?", [index])

            unless actual.eql?(expected[field]) && storage.eql?("integer")
              return {
                "status" => "unknown",
                "reason" => storage == "real" ? "sqlite_promotion" : "value_mismatch",
                "step" => step,
                "field" => field,
                "storage" => storage,
                "expected" => expected[field]
              }
            end
          end
        end

        model.fetch("final").fetch("db").each do |field, value|
          return { "status" => "unknown", "reason" => "final_mismatch", "field" => field } unless expected[field].eql?(value)
        end

        { "status" => "observed", "db" => expected }
      ensure
        db.close
      end
    end

    def certificate(model)
      current = model.fetch("db").transform_values { |v| "(#{v} : Int)" }
      expressions = current.values
      model.fetch("threads").first.each do |op, field, n|
        next unless op == "db_add"
        delta = "(#{n} : Int)"
        current[field] = "(#{current.fetch(field)} + #{delta})"
        expressions << delta << current[field]
      end
      lean_expressions = expressions.join(", ")
      <<~LEAN.strip
        import Std

        def fits64 (x : Int) : Prop :=
          -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807

        instance (x : Int) : Decidable (fits64 x) := by
          unfold fits64
          infer_instance

        theorem sqliteIntegerBounds :
            [#{lean_expressions}].all (fun x => decide (fits64 x)) = true := by
          decide
      LEAN
    end
  end
end
