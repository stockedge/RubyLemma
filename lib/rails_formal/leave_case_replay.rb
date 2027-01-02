# frozen_string_literal: true

require_relative "leave_database_effects"

module RailsFormal
  # Diagnostic replay only. Preserve the original verdict even when the
  # observed failure depends on earlier requests or cannot be reproduced.
  module LeaveCaseReplay
    module_function

    def run(database, sources, output)
      attempts = []
      result = { status: "incomplete", attempts: attempts, scope: "first_difference_contiguous_suffix" }
      return result if database.fetch("status") == "incomplete"

      id = database.fetch("policy_differences").first
      return result.merge(status: "not_applicable") unless id

      cases = database.fetch("cases")
      original = cases.fetch(id)
      result.merge!(case_id: id, expected: original.fetch("expected"))
      prefix = cases.keys.take(cases.keys.index(id) + 1)
      1.upto(prefix.size) do |size|
        ids = prefix.last(size)
        calls = ids.map { |key| cases.fetch(key).fetch("call") }
        attempt = { case_ids: ids, argv: database.fetch("argv") }
        attempts << attempt
        observed = replay(database, sources, output, calls, attempt)
        attempt[:same_observation] = observed.eql?(original.except("index", "call", "expected", "events"))
        next unless attempt[:same_observation]

        return result.merge(status: "reproduced", case_ids: ids, calls: calls, observed: observed)
      end
      result.merge(status: "not_reproduced")
    rescue StandardError => error
      result.merge(error: error.message)
    end

    def single_frame(database, sources, output)
      result = { status: "incomplete", scope: "first_direct_service_difference" }
      key = database.fetch("differences").first
      original = database.fetch("frames").fetch(key).except("events")
      expectation = LeaveDatabaseEffects.load_database_expectation.fetch("cases").find do |entry|
        entry.fetch("frame") == key
      end
      raise "missing independent database expectation for #{key}" unless expectation

      input = [expectation.fetch("service_input"), expectation.fetch("request_id"), expectation.fetch("employee_id")]
      result.merge!(frame: key, input: input, argv: database.fetch("argv") + ["--one-frame"])
      observed = replay(database, sources, output, [key, *input], result, frame: key)
      result.merge(status: observed.eql?(original) ? "reproduced" : "not_reproduced", observed: observed)
    rescue StandardError => error
      result.merge(error: error.message)
    end

    def replay(database, sources, output, calls, attempt, frame: nil)
      Dir.mktmpdir("rf36-counterexample") do |dir|
        probe = LeaveDatabaseEffects::PROBE
        raise "probe changed" unless Digest::SHA256.file(probe).hexdigest == database.fetch("source_sha256")
        expectation = LeaveDatabaseEffects::DATABASE_EXPECTATION
        unless Digest::SHA256.file(expectation).hexdigest == database.fetch("database_expectation_sha256")
          raise "database expectation changed"
        end

        FileUtils.cp(probe, dir)
        sources.each { |name, bytes| File.binwrite(File.join(dir, "#{name}.rb"), bytes) }
        inputs = JSON.generate(calls)
        File.binwrite(File.join(dir, "calls.json"), inputs)
        attempt[:inputs_sha256] = Digest::SHA256.hexdigest(inputs)
        argv = [RbConfig.ruby, "database_probe.rb"]
        argv << "--one-frame" if frame
        out, err, code = RailsFormalCLI.capture(argv, chdir: dir, timeout: 120)
        log = out + "\n" + err
        name = frame ? "counterexample-frame.log" : "counterexample-#{calls.size}.log"
        File.open(File.join(output, name), "wbx") { |file| file.write(log) }
        attempt.merge!(exit: code, log: name, log_sha256: Digest::SHA256.hexdigest(log))
        raise "database replay failed" unless code == 0

        data = JSON.parse(out)
        %w[policy_sha256 service_sha256 active_record sqlite].each do |key|
          raise "changed #{key}" unless data.fetch(key) == database.fetch(key)
        end
        raise "changed inputs" unless data.fetch("inputs_sha256") == attempt[:inputs_sha256]
        if frame
          raise "unexpected frame set" unless data.fetch("frames").keys == [frame]

          return data.fetch("frames").fetch(frame)
        end
        rows = data.fetch("cases")
        raise "incomplete replay" unless rows.is_a?(Array) && rows.size == calls.size
        rows.each_with_index do |row, index|
          digest = Digest::SHA256.hexdigest(JSON.generate(calls.fetch(index)))
          raise "changed call order" unless row.fetch_values("index", "call_sha256") == [index, digest]
        end
        rows.last.except("index")
      end
    end
  end
end
