# frozen_string_literal: true

require "tmpdir"
require "securerandom"
require_relative "leave_replay"
require_relative "leave_rspec_replay"
require_relative "leave_regression"

module RailsFormal
  module NativeLeaveReplay
    ROOT = File.expand_path("../..", __dir__)

    RESPONSES = { "allow" => [200, { "allowed" => true }], "deny" => [200, { "allowed" => false }],
                  "invalid" => [422, { "error_class" => "ArgumentError" }] }.freeze

    FIELDS = %w[role actor_tenant request_tenant actor_id requester_id total used requested].freeze

    MUTATION_SOURCE_EDITS = {
      "manager_same_tenant_exact_balance" => ["spent > budget", "spent >= budget"],
      "other_tenant_manager_denied" => [" || owner != tenant", " || (owner != tenant && false)"],
      "member_same_tenant_denied" => [' || role != "manager"', ""],
      "self_approval_denied" => ["actor_id == requester_id", "(actor_id == requester_id && false)"]
    }.freeze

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

    class UniqueFields < Hash
      def []=(key, value)
        raise JSON::ParserError, "duplicate native evidence field" if key?(key)

        super
      end
    end

    def self.checked_decisions(calls, reference)
      values = decisions_for(calls, reference)
      raise "invalid Rust result" unless reference["exit"].eql?(0) && values.all? { |v| RESPONSES.key?(v) }
      digest = Digest::SHA256.hexdigest(values.join("\n") + "\n")
      raise "Rust output changed" unless digest == reference["stdout_sha256"]

      values
    end

    def self.check_report(bytes, stdout, run_id)
      receipts = stdout.lines.map(&:strip).grep(/\ARF36_NATIVE_SHA256=/)
      raise "native receipt mismatch" unless receipts == ["RF36_NATIVE_SHA256=#{Digest::SHA256.hexdigest(bytes)}"]

      report = JSON.parse(bytes, object_class: UniqueFields, allow_duplicate_key: false)
      fields = %w[compiler flags normative_approved source_sha256 binary_sha256 fixed sampled
                  shared_error_witnesses mutant common_errors shared trace run_id]
      raise "unexpected native report" unless report.is_a?(Hash) && report.keys.sort == fields.sort
      raise "missing compiler evidence" unless report["compiler"].is_a?(String) &&
        !report["compiler"].strip.empty? && report["flags"] == %w[--edition=2021 -Dwarnings]
      raise "wrong native run" unless report.fetch("run_id") == run_id && report["normative_approved"] == false

      fixture = File.join(ROOT, LeaveReplay::FIXTURE)
      digest = ->(name) { Digest::SHA256.file(File.join(fixture, name)).hexdigest }
      raise "different Rust reference" unless report["source_sha256"] == digest.call("reference.rs")
      shared = report.fetch("shared")
      file = "independent_expectation.json"
      controls = JSON.parse(File.binread(File.join(fixture, file))).fetch("expectation").fetch("policy_cases")
      raise "different controls" unless shared["normative_approved"] == false &&
        shared["expectation_sha256"] == digest.call(file) && controls.eql?(shared["controls"]) && controls.size == 13
      raise "changed control order" unless controls.keys == shared.fetch("controls").keys
      calls = controls.values.map { |row| row.fetch("call") }
      fixed = checked_decisions(calls, report.fetch("fixed"))
      controls.values.zip(fixed).each do |row, decision|
        raise "fixed decision mismatch" unless RESPONSES.fetch(decision).last.eql?(row.fetch("expected"))
      end
      check_mutations(report, controls, calls, fixed)

      trace = report.fetch("trace")
      rows = trace.fetch("observations")
      pbt = trace.fetch("pbt")
      raise "incomplete generated cases" unless rows.size >= 1800 &&
        pbt.values_at("status", "seed", "attempted", "tested", "discarded", "failures")
           .eql?(["passed", 36, 4096, rows.size, 4096 - rows.size, []]) && rows.size <= 4096
      samples = rows.map { |row| row.fetch("call") }
      summary = trace.fetch("rspec")
      raise "incomplete RSpec evidence" unless
        summary.values_at("execution_complete", "exit", "example_count", "failure_count", "pending_count",
                          "failed_indices", "target_sha256", "input_sha256").eql?(
          [true, 0, rows.size, 0, 0, [], digest.call("neutral_policy.rb"), Digest::SHA256.hexdigest(JSON.generate(samples))]
        )
      checked_decisions(samples, report.fetch("sampled")).each_with_index do |decision, index|
        expected = [index, decision, decision, decision == "allow", decision == "allow"]
        raise "observation mismatch at #{index}" unless decision != "invalid" &&
          rows.fetch(index).fetch_values("index", "lean", "quint", "result", "rspec").eql?(expected)
      end
      report
    end

    def self.check_mutations(report, controls, calls, fixed)
      witnesses = [%w[manager_same_tenant_exact_balance], %w[other_tenant_manager_denied],
                   %w[member_same_tenant_denied unknown_role_denied], %w[self_approval_denied]]
      faults = report.fetch("common_errors")
      check_mutation_sources(faults)
      runs = report.fetch("shared").fetch("runs")
      raise "missing shared error" unless faults.keys.sort == witnesses.map(&:first).sort &&
        report["shared_error_witnesses"] == [[]] + witnesses && runs.map { |r| r.fetch("differences") } == [[]] + witnesses &&
        report["mutant"].eql?(faults.fetch(witnesses.first.first))
      hashes = [report, *faults.values].map { |r| r.fetch("binary_sha256") }
      raise "missing or reused Rust binary" unless hashes.uniq.size == hashes.size &&
        hashes.all? { |h| h.is_a?(String) && h.match?(/\A[0-9a-f]{64}\z/) }
      runs.each_with_index do |run, i|
        ids = run.fetch("differences")
        result = i.zero? ? fixed : checked_decisions(calls, faults.fetch(ids.first))
        differences = controls.keys.zip(fixed, result).filter_map { |id, a, b| id unless a == b }
        raise "wrong mutant witnesses" unless differences == ids &&
          (i.zero? || faults.fetch(ids.first).fetch("differences") == ids)
        expected = controls.keys.zip(result.map { |v| RESPONSES.fetch(v) }).to_h
        raise "shared Rails result mismatch" unless expected.eql?(run.fetch("responses"))
        ir = expected.reject { |_, (code, _)| code == 422 }.transform_values { |_, body| body.fetch("allowed") }
        solver = run.fetch("comparison")
        indices = ids.map { |id| ir.keys.index(id) }
        raise "shared IR or solver mismatch" unless run["ir"].eql?(ir) && run["z3_exit"].eql?(0) &&
          run.fetch("z3_stdout").lines(chomp: true) == ir.values.map(&:to_s) &&
          solver.values_at("status", "executed_rows", "results", "disagreements")
                .eql?([i.zero? ? "consistent" : "disagree", ir.size, ir.values, indices])
      end
    end

    def self.check_mutation_sources(faults)
      source = File.binread(File.join(ROOT, LeaveReplay::FIXTURE, "reference.rs"))
      raise "unexpected mutation set" unless faults.keys.sort == MUTATION_SOURCE_EDITS.keys.sort

      MUTATION_SOURCE_EDITS.each do |id, (before, after)|
        raise "ambiguous common error mutation" unless source.scan(before).size == 1

        expected = Digest::SHA256.hexdigest(source.sub(before, after))
        raise "common error source mismatch: #{id}" unless faults.fetch(id).fetch("source_sha256") == expected
      end
      true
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
      timeout = LeaveReplay.minimum_replay_timeout_seconds
      begin
        out, err, code = RailsFormalCLI.capture(args, chdir: dir, timeout: timeout)
      rescue Timeout::Error
        raise Timeout::Error, "minimum Rails probe timed out after #{timeout} seconds"
      end
      raise "Rails probe exit #{code}: #{err}" unless code == 0

      data = JSON.parse(out, object_class: UniqueFields, allow_duplicate_key: false)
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
        timeout = LeaveReplay.minimum_compile_timeout_seconds
        begin
          _, err, code = RailsFormalCLI.capture(cmd, chdir: dir, timeout: timeout)
        rescue Timeout::Error
          raise Timeout::Error, "minimum Rust reference compilation timed out after #{timeout} seconds"
        end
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
        run_id = SecureRandom.hex(16)
        env = { "RF36_NATIVE_RUN_ID" => run_id, "RF36_NATIVE_REPORT" => pending, "MT_CPU" => "1", "MT_NO_PLUGINS" => "1",
                "QUINT_BIN" => ENV.fetch("QUINT_BIN", "quint") }
        args = [RbConfig.ruby, "test/rf36_native_test.rb", "--seed", "36"]
        begin
          out, err, code = RailsFormalCLI.capture(args, chdir: ROOT, env: env, timeout: 240)
        rescue Timeout::Error, SystemCallError => e
          out, err, code = "", e.message, nil
        end
        File.binwrite(File.join(output, "native.log"), out + "\n" + err)
        return unless code == 0 && RailsFormalCLI.minitest_complete?(RailsFormalCLI.minitest_counts(out), 2)
        return unless File.size?(pending)

        path = File.join(output, "report.json")
        begin
          bytes = File.binread(pending)
          report = check_report(bytes, out, run_id)
          unless policy
            File.open(path, "wbx") { |file| file.write(bytes) }
            return [path, true]
          end
          external = Dir.mktmpdir("leave-target") do |probe_dir|
            compare(probe_dir, report, source, revision)
          end
        rescue Timeout::Error, SystemCallError, JSON::ParserError, KeyError, RuntimeError, TypeError, NoMethodError, ArgumentError => e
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
        if (minimum = external["minimum_replay"])
          regression = LeaveRegression.write_minimum(minimum, output)
          minimum["regression"] = regression if regression
        end
        if database && database["status"] == "mismatch"
          spec = LeaveRegression.write_database(database, database.fetch("expectation_sha256"), output,
                                                 minimum: external["minimum_replay"])
          database["regression"] = spec if spec
        end
        report["external_policy"] = external
        changed = LeaveReplay.changed_inputs(policy, source, service, service_bytes)
        unless changed.empty?
          report["changed_inputs"] = changed
          report["status"] = "incomplete"
        end
        File.open(path, "wbx") { |file| file.write(JSON.generate(report)) }
        matched = external.fetch("differences").empty? && rspec["status"] == "matched" && status == "passed"
        [path, changed.empty? && matched && (!service || database.fetch("status") == "matched")]
      end
    end
  end
end
