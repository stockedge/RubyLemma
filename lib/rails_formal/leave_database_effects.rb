# frozen_string_literal: true

require_relative "leave_replay"

module RailsFormal
  module LeaveDatabaseEffects
    PROBE = File.expand_path("../../test/fixtures/rf36/database_probe.rb", __dir__)
    INITIAL = { "requests" => [[17, 0], [18, 0]], "employees" => [[42], [43]], "audits" => [] }.freeze
    PAIRS = { "" => [17, 42], "_other" => [18, 43],
              "_17_43" => [17, 43], "_18_42" => [18, 42] }.freeze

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

    def self.matches_frame?(frame, approved, expected, request, employee)
      raise "unexpected initial state" unless frame.fetch("before").eql?(INITIAL)
      raise "unexpected inputs" unless frame.fetch_values("request_id", "employee_id") == [request, employee]

      if approved.nil?
        frame["events"] = []
        return frame.fetch("statements").empty? && frame.fetch("changes").zero? && frame.fetch("durable").eql?(INITIAL)
      end

      observed = frame["events"] = events(frame, approved, request, employee)
      durable = INITIAL
      if approved
        requests = INITIAL.fetch("requests").map { |id, _| [id, id == request ? 1 : 0] }
        durable = INITIAL.merge("requests" => requests, "audits" => [[request, 1]])
      end
      observed == expected.fetch(approved ? "approved" : "rejected") && frame.fetch("durable").eql?(durable) &&
        frame.fetch("changes") == (approved ? 2 : 1)
    end

    def self.run(output, source, expected, policy, controls, minimum: nil)
      row = { "status" => "incomplete", "service_sha256" => Digest::SHA256.hexdigest(source),
              "source_sha256" => Digest::SHA256.file(PROBE).hexdigest, "argv" => [RbConfig.ruby, "database_probe.rb"] }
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
        %w[approved rejected].each do |name|
          approved = name == "approved"
          PAIRS.each do |suffix, (request, employee)|
            key = name + suffix
            frame = row.fetch("frames").fetch(key)
            differences << key unless matches_frame?(frame, approved, expected, request, employee)
            observed[key] = frame.fetch("events")
          end
        end
        linked = row["policy_differences"] = []
        controls.each_with_index do |(id, control), index|
          frame = row.fetch("cases").fetch(id)
          digest = Digest::SHA256.hexdigest(JSON.generate(control.fetch("call")))
          raise "unexpected policy input" unless frame.fetch_values("index", "call_sha256") == [index, digest]

          frame["call"] = control.fetch("call")
          frame["expected"] = control.fetch("expected")
          decision = frame.fetch("decision")
          valid = matches_frame?(frame, decision["allowed"], expected, 17, 42)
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
