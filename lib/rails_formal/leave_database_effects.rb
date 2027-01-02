# frozen_string_literal: true

require_relative "leave_replay"

module RailsFormal
  module LeaveDatabaseEffects
    PROBE = File.expand_path("../../test/fixtures/rf36/database_probe.rb", __dir__)
    DATABASE_EXPECTATION = File.expand_path("../../test/fixtures/rf36/database_expectation.json", __dir__)
    DATABASE_EXPECTATION_SHA256 = "e6a2b5551aee8b4855587ee6cc96c30d722f31ecbabb76b5e6ff16d321a7fde0".freeze
    FRAME_ORDER = %w[approved approved_other approved_17_43 approved_18_42
                     rejected rejected_other rejected_17_43 rejected_18_42].freeze
    DATABASE_SCHEMA = { "leave_requests" => %w[id approved], "employees" => %w[id],
                        "audits" => %w[request_id approved] }.freeze
    EXPECTED_CROSSED_INPUTS = [[17, 42], [17, 43], [18, 42], [18, 43]].flat_map do |request, employee|
      [true, false].map { |input| [request, employee, input] }
    end.freeze

    def self.valid_snapshot?(snapshot)
      return false unless snapshot.is_a?(Hash) && snapshot.keys.sort == %w[audits employees requests]

      requests = snapshot.fetch("requests")
      employees = snapshot.fetch("employees")
      audits = snapshot.fetch("audits")
      return false unless requests.instance_of?(Array) && employees.instance_of?(Array) && audits.instance_of?(Array)
      return false unless requests.all? do |row|
                       row.instance_of?(Array) && row.size == 2 && row[0].instance_of?(Integer) && row[0].positive? &&
                         row[1].instance_of?(Integer) && [0, 1].include?(row[1])
                     end
      return false unless employees.all? do |row|
                       row.instance_of?(Array) && row.size == 1 && row[0].instance_of?(Integer) && row[0].positive?
                     end
      return false unless audits.all? do |row|
                       row.instance_of?(Array) && row.size == 2 && row[0].instance_of?(Integer) && row[0].positive? &&
                         row[1].instance_of?(Integer) && [0, 1].include?(row[1])
                     end

      requests.map(&:first).uniq.size == requests.size && employees.map(&:first).uniq.size == employees.size
    end

    def self.load_database_expectation(path = DATABASE_EXPECTATION)
      bytes = File.binread(path)
      unless Digest::SHA256.hexdigest(bytes) == DATABASE_EXPECTATION_SHA256
        raise "independent database expectation digest mismatch"
      end
      expectation = JSON.parse(bytes, allow_duplicate_key: false)
      unless expectation.keys.sort == %w[cases initial_snapshot kind schema schema_version scope] &&
             expectation.fetch("schema_version").instance_of?(Integer) && expectation.fetch("schema_version") == 1 &&
             expectation.fetch("kind") == "rf36_synthetic_installed_database_expectation" &&
             expectation.fetch("schema") == DATABASE_SCHEMA
        raise "invalid independent database expectation identity or schema"
      end
      initial = expectation.fetch("initial_snapshot")
      cases = expectation.fetch("cases")
      unless valid_snapshot?(initial) && cases.is_a?(Array) && cases.size == 8
        raise "incomplete independent database expectation"
      end
      unless cases.all? do |entry|
               entry.keys.sort == %w[before changes durable employee_id frame request_id service_input] &&
                 entry.fetch("request_id").instance_of?(Integer) && entry.fetch("request_id").positive? &&
                 entry.fetch("employee_id").instance_of?(Integer) && entry.fetch("employee_id").positive? &&
                 entry.fetch("frame").instance_of?(String) &&
                 (entry.fetch("service_input").equal?(true) || entry.fetch("service_input").equal?(false)) &&
                 valid_snapshot?(entry.fetch("before")) && entry.fetch("before").eql?(initial) &&
                 valid_snapshot?(entry.fetch("durable")) && entry.fetch("changes").instance_of?(Integer)
             end
        raise "invalid independent database snapshot case"
      end
      frame_names = cases.map { |entry| entry.fetch("frame") }
      unless frame_names.uniq == frame_names && frame_names.sort == FRAME_ORDER.sort
        raise "database expectation has missing or duplicate frames"
      end
      inputs = cases.map do |entry|
        unless entry.fetch("service_input").equal?(true) || entry.fetch("service_input").equal?(false)
          raise "database expectation has a non-boolean service input"
        end
        [*entry.fetch_values("request_id", "employee_id"), entry.fetch("service_input")]
      end
      normalized_inputs = inputs.map { |request, employee, input| [request, employee, input ? 1 : 0] }.sort
      expected_inputs = EXPECTED_CROSSED_INPUTS.map { |request, employee, input| [request, employee, input ? 1 : 0] }.sort
      unless normalized_inputs == expected_inputs
        raise "database expectation does not cover every crossed input"
      end
      cases.each do |entry|
        request_id = entry.fetch("request_id")
        expected_durable = if entry.fetch("service_input")
                             requests = initial.fetch("requests").map do |id, approved|
                               [id, id == request_id ? 1 : approved]
                             end
                             initial.merge("requests" => requests,
                                           "audits" => initial.fetch("audits") + [[request_id, 1]])
                           else
                             initial
                           end
        expected_changes = entry.fetch("service_input") ? 2 : 1
        unless entry.fetch("durable").eql?(expected_durable) && entry.fetch("changes") == expected_changes
          raise "database expectation violates the independently checked transition for #{entry.fetch('frame')}"
        end
      end
      expectation
    end

    # Deliberately narrow SQL vocabulary. Never discard an unrecognized statement.
    def self.events(frame, approved, request, employee)
      sql = frame.fetch("statements").map { |line| line.strip.gsub(/\s+/, " ").downcase }
      raise "missing transaction begin" unless sql.shift&.match?(/\Abegin(?: immediate)?(?: transaction)?\z/)

      sql.map do |line|
        case line
        when "select * from leave_requests where id = #{request}" then "request_read"
        when "select * from employees where id = #{employee}" then "employee_read"
        when /\Aupdate leave_requests set approved = [01] where id = #{request}\z/ then "request_update"
        when "insert into audits (request_id, approved) values (#{request}, #{approved ? 1 : 0})" then "audit_insert"
        when "commit", "commit transaction" then "transaction_commit"
        when "rollback", "rollback transaction" then "transaction_rollback"
        else raise "unsupported statement: #{line}"
        end
      end
    end

    def self.matches_frame?(frame, case_expectation, expected_events)
      return false unless frame.fetch_values("request_id", "employee_id").eql?(
                          case_expectation.fetch_values("request_id", "employee_id")
      )
      service_input = case_expectation.fetch("service_input")
      observed = frame["events"] = events(frame, service_input, *case_expectation.fetch_values("request_id", "employee_id"))
      return false unless frame.fetch("before").eql?(case_expectation.fetch("before")) &&
                          frame.fetch("durable").eql?(case_expectation.fetch("durable")) &&
                          frame.fetch("changes").eql?(case_expectation.fetch("changes"))

      observed.eql?(expected_events.fetch(service_input ? "approved" : "rejected"))
    rescue KeyError
      false
    end

    def self.matches_no_call_frame?(frame, initial, request_id, employee_id)
      frame["events"] = []
      frame.fetch_values("request_id", "employee_id").eql?([request_id, employee_id]) &&
        frame.fetch("before").eql?(initial) && frame.fetch("durable").eql?(initial) &&
        frame.fetch("statements").empty? && frame.fetch("changes").zero?
    rescue KeyError
      false
    end

    def self.run(output, source, expected, policy, controls, minimum: nil)
      row = { "status" => "incomplete", "service_sha256" => Digest::SHA256.hexdigest(source),
              "source_sha256" => Digest::SHA256.file(PROBE).hexdigest,
              "database_expectation_sha256" => Digest::SHA256.file(DATABASE_EXPECTATION).hexdigest,
              "argv" => [RbConfig.ruby, "database_probe.rb"] }
      database_expectation = load_database_expectation
      raise "incomplete fixed controls" unless controls.size == 13 && !controls.key?("minimum")
      if minimum
        raise "unconfirmed minimum" unless minimum.fetch("status") == "reproduced"
        row["minimum_sha256"] = minimum.fetch("minimum_sha256")
        allowed = { "allow" => true, "deny" => false }.fetch(minimum.fetch("rust"))
        control = { "call" => minimum.fetch("call"), "expected" => { "allowed" => allowed } }
        controls = { "minimum" => control }.merge(controls)
      end
      Dir.mktmpdir("leave-db") do |dir|
        FileUtils.cp(PROBE, dir)
        File.binwrite(File.join(dir, "service.rb"), source)
        inputs = JSON.generate(controls.values.map { |control| control.fetch("call") })
        File.binwrite(File.join(dir, "calls.json"), inputs)
        File.binwrite(File.join(dir, "policy.rb"), policy)
        out, err, code = RailsFormalCLI.capture(row.fetch("argv"), chdir: dir, timeout: 120)
        log = out + "\n" + err
        File.binwrite(File.join(output, "database.log"), log)
        row.merge!("exit" => code, "log_sha256" => Digest::SHA256.hexdigest(log))
        raise "database execution failed" unless code == 0

        data = JSON.parse(out)
        raise "service changed" unless data.fetch("service_sha256") == row.fetch("service_sha256")
        raise "policy changed" unless data.fetch("policy_sha256") == Digest::SHA256.hexdigest(policy)
        raise "inputs changed" unless data.fetch("inputs_sha256") == Digest::SHA256.hexdigest(inputs)
        frames = data.fetch("cases")
        raise "incomplete policy observations" unless frames.is_a?(Array) && frames.size == controls.size

        row.merge!(data.slice("frames", "sqlite", "active_record", "policy_sha256", "inputs_sha256"))
        row["cases"] = controls.keys.zip(frames).to_h
        observed = row["observations"] = {}
        differences = row["differences"] = []
        expectations = database_expectation.fetch("cases").to_h { |entry| [entry.fetch("frame"), entry] }
        unless row.fetch("frames").keys.sort == expectations.keys.sort
          raise "database probe frame set differs from independent expectation"
        end
        FRAME_ORDER.each do |name|
          case_expectation = expectations.fetch(name)
          frame = row.fetch("frames").fetch(name)
          differences << name unless matches_frame?(frame, case_expectation, expected)
          observed[name] = frame.fetch("events", [])
        end
        linked = row["policy_differences"] = []
        controls.each_with_index do |(id, control), index|
          frame = row.fetch("cases").fetch(id)
          digest = Digest::SHA256.hexdigest(JSON.generate(control.fetch("call")))
          raise "unexpected policy input" unless frame.fetch_values("index", "call_sha256") == [index, digest]

          frame["call"] = control.fetch("call")
          frame["expected"] = control.fetch("expected")
          decision = frame.fetch("decision")
          call_case = if decision.key?("allowed")
                        expected_frame = decision.fetch("allowed") ? "approved" : "rejected"
                        expectations.fetch(expected_frame)
                      end
          valid = if call_case
                    matches_frame?(frame, call_case, expected)
                  else
                    matches_no_call_frame?(frame, database_expectation.fetch("initial_snapshot"), 17, 42)
                  end
          linked << id unless valid && decision.eql?(frame.fetch("expected"))
        end
        row["status"] = differences.empty? && linked.empty? ? "matched" : "mismatch"
      end
      row
    rescue StandardError => e
      row.merge("error" => e.message)
    end
  end
end
