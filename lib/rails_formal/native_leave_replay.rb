# frozen_string_literal: true

require "tmpdir"
require_relative "leave_replay"
require_relative "leave_rspec_replay"

module RailsFormal
  module NativeLeaveReplay
    ROOT = File.expand_path("../..", __dir__)

    RESPONSES = { "allow" => [200, { "allowed" => true }], "deny" => [200, { "allowed" => false }],
                  "invalid" => [422, { "error_class" => "ArgumentError" }] }.freeze

    FIELDS = %w[role actor_tenant request_tenant actor_id requester_id total used requested].freeze

    def self.decisions_for(calls, reference)
      decisions = reference.fetch("decisions")
      raise "incomplete reference" unless !calls.empty? && calls.size == decisions.size

      input = calls.map do |call|
        values = call.fetch_values(*FIELDS)
        (values.take(3) + values.drop(3).map { |value| JSON.generate(value) }).join("\t")
      end.join("\n")
      raise "Rust input sequence changed" unless Digest::SHA256.hexdigest(input) == reference.fetch("input_sha256")

      decisions
    end

    def self.compare(dir, report, source, revision)
      calls = report.fetch("shared").fetch("controls").transform_values { |row| row.fetch("call") }
      samples = report.fetch("trace").fetch("observations").map { |row| row.fetch("call") }
      fixed = decisions_for(calls.values, report.fetch("fixed"))
      sampled = decisions_for(samples, report.fetch("sampled"))
      samples.each_with_index { |call, index| calls["sample:#{index}"] = call }
      decisions = fixed + sampled
      raise "duplicate reference IDs" unless calls.size == decisions.size

      data = probe(dir, calls, source)
      responses = data.fetch("responses")
      differences = calls.keys.each_with_index.filter_map do |id, index|
        decision = decisions.fetch(index)
        response = responses.fetch(id)
        next if RESPONSES.fetch(decision).eql?(response)

        { id: id, call: calls.fetch(id), rust: decision, rails: response }
      end
      data.merge("target_commit" => revision, "differences" => differences)
    end

    def self.probe(dir, calls, source)
      # The child receives only calls and the supplied implementation.
      target = File.join(dir, "policy.rb")
      File.binwrite(target, source)
      File.binwrite(File.join(dir, "calls.json"), JSON.generate(calls))
      probe = File.join(ROOT, "test/fixtures/rf36/rails_probe.rb")
      args = [RbConfig.ruby, "-e", 'STDIN.reopen("calls.json", "rb"); load ARGV.shift', probe, target]
      out, err, code = RailsFormalCLI.capture(args, chdir: dir, timeout: 180)
      raise "Rails probe exit #{code}: #{err}" unless code == 0

      data = JSON.parse(out)
      responses = data.fetch("responses")
      raise "different target" unless data.fetch("target_sha256") == Digest::SHA256.hexdigest(source)
      raise "incomplete response sequence" unless responses.keys == calls.keys

      data
    end

    def self.target_pbt(output, source)
      Dir.mktmpdir("leave-target-pbt") do |dir|
        fixture = File.join(dir, LeaveReplay::FIXTURE)
        FileUtils.mkdir_p(fixture)
        %w[run_pbt.rb trace_calls.rb pbt_contract.json find_minimum.rb leave_policy.qnt NeutralPolicy.lean].each do |name|
          FileUtils.cp(File.join(ROOT, LeaveReplay::FIXTURE, name), fixture)
        end
        lib = File.join(dir, "lib/rails_formal")
        FileUtils.mkdir_p(lib)
        portfolio = File.join(ROOT, "lib/rails_formal/verification_portfolio.rb")
        File.write(File.join(lib, "verification_portfolio.rb"), "require #{portfolio.inspect}\n")
        run = LeaveReplay.rerun_pbt(dir, output, source, trace_calls: true)
        trace = File.join(fixture, "pbt-calls.json")
        if File.file?(trace)
          bytes = File.binread(trace)
          File.open(File.join(output, "pbt-calls.json"), "wbx") { |file| file.write(bytes) }
          run[:files]["pbt-calls.json"] = Digest::SHA256.hexdigest(bytes)
        end
        run
      end
    rescue StandardError => e
      { error: e.message, files: {} }
    end

    def self.compare_calls(output, run, expected)
      result = { "status" => "incomplete" }
      bytes = File.binread(File.join(output, "pbt-calls.json"))
      raise "PBT trace changed" unless Digest::SHA256.hexdigest(bytes) == run.dig(:files, "pbt-calls.json")

      rows = JSON.parse(bytes)
      raise "incomplete PBT trace" unless rows.is_a?(Array) && !rows.empty? && rows.size == expected.size

      failed = []
      rows.each_with_index do |row, index|
        reference = expected.fetch(index)
        unless row.fetch("call").eql?(reference.fetch("call"))
          return result.merge("index" => index, "error" => "PBT input sequence changed")
        end
        value = row.fetch("result")
        raise "missing boolean decision" unless [true, false].include?(value)
        failed << index unless value.eql?(reference.fetch("result"))
      end
      { "status" => failed.empty? ? "matched" : "mismatch", "count" => rows.size, "failed_indices" => failed }
    rescue StandardError => e
      result.merge("error" => e.message)
    end

    def self.pbt_status(output, source, run, baseline)
      return "incomplete" if run[:error] || !run.dig(:files, "pbt.json")

      bytes = File.binread(File.join(output, "pbt.json"))
      return "incomplete" unless Digest::SHA256.hexdigest(bytes) == run.dig(:files, "pbt.json")

      data = JSON.parse(bytes)
      return "incomplete" unless data.fetch("target_sha256") == Digest::SHA256.hexdigest(source)
      common = %w[property seed trials min_tested spec_sha256 generator_sha256 generator_source_sha256]
      return "incomplete" unless data.fetch_values(*common).eql?(baseline.fetch_values(*common))

      failures = data.fetch("failures")
      if run[:exit] == 1 && data["status"] == "failed" && data["counterexample_status"] == "confirmed" &&
         failures.is_a?(Array) && !failures.empty?
        return "failed"
      end

      coverage = %w[attempted tested discarded accepted rejected distribution]
      return "incomplete" unless data.fetch_values(*coverage).eql?(baseline.fetch_values(*coverage))
      return "incomplete" unless data["tested"] >= data["min_tested"] && data["attempted"] == data["trials"]
      return "incomplete" unless data["tested"] + data["discarded"] == data["attempted"]
      return "incomplete" unless run[:exit] == 0 && data["status"] == "passed" && failures == [] &&
                                data["counterexample_status"] == "none"

      "passed"
    rescue SystemCallError, JSON::ParserError, KeyError, TypeError, ArgumentError, NoMethodError
      "incomplete"
    end

    def self.minimum_replay(output, source, reference_sha, rerun = target_pbt(output, source))
      evidence = { "status" => "incomplete", "pbt" => rerun }
      Dir.mktmpdir("leave-minimum") do |dir|
        unless rerun.dig(:files, "minimum.json")
          return evidence.merge("error" => rerun[:error] || "no confirmed PBT postcondition minimum")
        end

        bytes = File.binread(File.join(output, "minimum.json"))
        digest = evidence["minimum_sha256"] = Digest::SHA256.hexdigest(bytes)
        raise "minimum changed" unless digest == rerun.dig(:files, "minimum.json")
        witness = JSON.parse(bytes)
        call = evidence["call"] = witness.fetch("args")
        raise "different minimum target" unless witness.fetch("target_sha256") == Digest::SHA256.hexdigest(source)

        rust = File.join(ROOT, LeaveReplay::FIXTURE, "reference.rs")
        raise "different Rust source" unless Digest::SHA256.file(rust).hexdigest == reference_sha
        binary = File.join(dir, Gem.win_platform? ? "reference.exe" : "reference")
        cmd = [ENV.fetch("RUSTC", "rustc"), "--edition=2021", "-Dwarnings", rust, "-o", binary]
        _, err, code = RailsFormalCLI.capture(cmd, chdir: dir, timeout: 60)
        raise "reference build failed: #{err}" unless code == 0

        evidence["binary_sha256"] = Digest::SHA256.file(binary).hexdigest
        input = call.fetch_values(*FIELDS).join("\t")
        out, err, status = Open3.capture3(binary, stdin_data: input)
        raise "reference replay failed: #{err}" unless status.success? && %w[allow deny].include?(out.chomp)
        decision = evidence["rust"] = out.chomp
        Dir.mktmpdir("leave-isolated") do |child|
          data = probe(child, { "minimum" => call }, source)
          evidence["rails"] = data.fetch("responses").fetch("minimum")
        end
        rspec = LeaveRSpecReplay.run(output, "minimum-rspec", source, [call], [decision])
        evidence["rspec"] = rspec
        models = rerun.fetch(:minimum_models)
        raise "model witness changed" unless models.fetch("minimum_sha256") == digest
        %w[lean quint].each do |name|
          raise "#{name} missing or disagrees with Rust" unless models.dig(name, "decision") == decision
        end

        actual = RESPONSES.fetch({ true => "allow", false => "deny" }.fetch(witness.fetch("result")))
        raise "isolated Rails result differs from Ruby" unless evidence["rails"].eql?(actual)
        raise "isolated Rails result agrees with Rust" if actual.eql?(RESPONSES.fetch(decision))

        unless rspec["status"] == "mismatch" && rspec["decisions"] == [witness.fetch("result")]
          raise "isolated RSpec mismatch not confirmed"
        end

        evidence["status"] = "reproduced"
      end
      evidence
    rescue StandardError => e # Optional replay must preserve the original differences.
      evidence.merge("error" => e.message)
    end

    def self.database_replay(output, service, source, report, minimum)
      require_relative "leave_database_effects"
      bytes = File.binread(File.join(ROOT, LeaveReplay::FIXTURE, "independent_expectation.json"))
      digest = Digest::SHA256.hexdigest(bytes)
      raise "reference controls changed" unless report.fetch("shared").fetch("expectation_sha256") == digest

      expectation = JSON.parse(bytes).fetch("expectation")
      controls = expectation.fetch("policy_cases")
      raise "different fixed calls" unless controls.eql?(report.fetch("shared").fetch("controls"))

      confirmed = minimum if minimum && minimum["status"] == "reproduced"
      row = LeaveDatabaseEffects.run(output, service, expectation.fetch("effects"), source, controls, minimum: confirmed)
      row["expectation_sha256"] = digest
      row["minimum_status"] = confirmed ? "included" : (minimum ? "incomplete" : "not_requested")
      row["status"] = "incomplete" if minimum && !confirmed && row["status"] == "matched"
      row
    rescue StandardError => e
      { "status" => "incomplete", "error" => e.message }
    end

    def self.run(output, policy: nil, service: nil)
      if service
        raise ArgumentError, "service requires a policy" unless policy
        service_bytes = File.binread(service)
        service_revision = LeaveReplay.source_revision(service, service_bytes)
      end
      if policy
        source = File.binread(policy)
        revision = LeaveReplay.source_revision(policy, source)
      end
      output = File.expand_path(output)
      raise ArgumentError, "expected a new directory" if File.exist?(output) || File.symlink?(output)

      Dir.mkdir(output, 0o700)
      Dir.mktmpdir("native-leave") do |dir|
        pending = File.join(dir, "observations.json")
        env = { "RF36_NATIVE_REPORT" => pending, "MT_CPU" => "1", "MT_NO_PLUGINS" => "1",
                "QUINT_BIN" => ENV.fetch("QUINT_BIN", "quint") }
        args = [RbConfig.ruby, "test/rf36_native_test.rb", "--seed", "36"]
        begin
          out, err, code = RailsFormalCLI.capture(args, chdir: ROOT, env: env, timeout: 240)
        rescue Timeout::Error, SystemCallError => e
          out, err, code = "", e.message, nil
        end
        File.binwrite(File.join(output, "native.log"), out + "\n" + err)
        return unless code == 0 && out.match?(/^2 runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips$/)
        return unless File.size?(pending)

        path = File.join(output, "report.json")
        unless policy
          File.open(path, "wbx") { |file| IO.copy_stream(pending, file) }
          return [path, true]
        end

        begin
          report = JSON.parse(File.binread(pending))
          external = Dir.mktmpdir("leave-target") do |probe_dir|
            compare(probe_dir, report, source, revision)
          end
        rescue Timeout::Error, SystemCallError, JSON::ParserError, KeyError, RuntimeError, TypeError => e
          File.open(File.join(output, "native.log"), "ab") { |file| file.puts e.message }
          return
        end
        calls = report.fetch("trace").fetch("observations").map { |row| row.fetch("call") }
        decisions = report.fetch("sampled").fetch("decisions")
        rspec = external["rspec"] = LeaveRSpecReplay.run(output, "external-rspec", source, calls, decisions)
        run = target_pbt(output, source)
        status = pbt_status(output, source, run, report.fetch("trace").fetch("pbt"))
        ordered = compare_calls(output, run, report.fetch("trace").fetch("observations"))
        status = "incomplete" if status == "passed" && ordered.fetch("status") != "matched"
        external["pbt"] = run.merge(status: status, ordered_calls: ordered)
        if external.fetch("differences").any? || rspec["status"] == "mismatch" || status == "failed"
          external["minimum_replay"] = minimum_replay(output, source, report.fetch("source_sha256"), run)
        end
        if service
          database = database_replay(output, service_bytes, source, report, external["minimum_replay"])
          database["service_commit"] = service_revision
          external["database"] = database
        end
        report["external_policy"] = external
        File.open(path, "wbx") { |file| file.write(JSON.generate(report)) }
        matched = external.fetch("differences").empty? && rspec["status"] == "matched" && status == "passed"
        [path, matched && (!service || database.fetch("status") == "matched")]
      end
    end
  end
end
