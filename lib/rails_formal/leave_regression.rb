# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module LeaveRegression
    module_function

    # Only JSON data encoded as a Ruby string literal enters the template. The target path is
    # supplied at test time so the same spec can run against a later fix.
    TEMPLATE = <<~'SPEC'
      # frozen_string_literal: true

      require "digest"
      require "json"
      require "open3"
      require "rbconfig"

      RSpec.describe "RF36 policy decisions (pending business review)" do
        payload = __RF36_EXAMPLES__
        raise "changed RF36 examples" unless Digest::SHA256.hexdigest(payload) == "__RF36_DIGEST__"
        examples = JSON.parse(payload)
        examples.each do |example|
          it example.fetch("name") do
            probe = <<~'RUBY'
              require "digest"
      require "json"
              calls = JSON.parse(STDIN.read)
              require File.realpath(ARGV.fetch(0))
              decisions = calls.map do |call|
                value = Rf36NeutralPolicy.approve?(**call.transform_keys(&:to_sym))
                abort "non-boolean decision" unless value.equal?(true) || value.equal?(false)
                { allowed: value }
              rescue ArgumentError => error
                { error_class: error.class.name }
              end
              puts JSON.generate(decisions)
            RUBY
            calls = example.fetch("calls")
            expect(calls).not_to be_empty
            out, err, status = Open3.capture3(RbConfig.ruby, "-e", probe, "--", ENV.fetch("RF36_POLICY"),
                                               stdin_data: JSON.generate(calls))
            expect(status.success?).to be(true), err
            expect(JSON.parse(out)).to eql(example.fetch("expected"))
          end
        end
      end
    SPEC

    EFFECTS_TEMPLATE = <<~'SPEC'
      # frozen_string_literal: true

      require "rails_formal/leave_effects"

      RSpec.describe "RF36 ordered effects (pending business review)" do
        it "preserves approval and rejection event order" do
          runner = RailsFormal::LeaveEffects
          bytes = File.binread(File.join(runner::ROOT, "independent_expectation.json"))
          expect(Digest::SHA256.hexdigest(bytes)).to eq("__EXPECTATION__")
          probe = "effects_probe.rb"
          expect(Digest::SHA256.file(File.join(runner::ROOT, probe)).hexdigest).to eq("__PROBE__")
          expected = JSON.parse(bytes).fetch("expectation").fetch("effects")
          policy = File.binread(ENV.fetch("RF36_POLICY"))
          Dir.mktmpdir("leave-effects-regression") do |dir|
            row = runner.observe(dir, "ruby", [RbConfig.ruby, "--", probe], policy, expected)
            expect(row.fetch("source_sha256")).to eq("__PROBE__")
            expect(row.fetch("status")).to eq("matched"),
              row.slice("status", "exit", "error", "differences", "observations").inspect
            expect(row.fetch("observations")).to eql(expected)
          end
        end
      end
    SPEC

    DATABASE_TEMPLATE = <<~'SPEC'
      # frozen_string_literal: true

      require "digest"
      require "json"
      require "tmpdir"
      require "rails_formal/leave_database_effects"

      RSpec.describe "RF36 database effects (pending business review)" do
        it "checks crossed request and employee IDs, commits, rollbacks and policy decisions" do
          runner = RailsFormal::LeaveDatabaseEffects
          fixture = File.binread(File.join(File.dirname(runner::PROBE), "independent_expectation.json"))
          expect(Digest::SHA256.hexdigest(fixture)).to eq("__EXPECTATION__")
          expect(Digest::SHA256.file(runner::PROBE).hexdigest).to eq("__PROBE__")
          contract = JSON.parse(fixture).fetch("expectation")
          payload = __MINIMUM__
          expect(Digest::SHA256.hexdigest(payload)).to eq("__MINIMUM_DIGEST__")
          minimum = JSON.parse(payload)
          service = File.binread(ENV.fetch("RF36_SERVICE"))
          policy = File.binread(ENV.fetch("RF36_POLICY"))
          Dir.mktmpdir("leave-regression") do |dir|
            result = runner.run(dir, service, contract.fetch("effects"), policy, contract.fetch("policy_cases"),
                                minimum: minimum)
            details = result.slice("status", "error", "exit", "differences", "policy_differences")
            expect(result.fetch("status")).to eq("matched"), details.inspect
            expect(result.fetch("exit")).to eq(0)
            keys = contract.fetch("policy_cases").keys
            if minimum
              keys.unshift("minimum")
              expect(result.fetch("minimum_sha256")).to eq(minimum.fetch("minimum_sha256"))
              expect(result.dig("cases", "minimum", "call")).to eql(minimum.fetch("call"))
            end
            expect(result.fetch("cases").keys).to eq(keys)
            expect(result.fetch("frames").size).to eq(8)
            expect(result.fetch("differences")).to be_empty
            expect(result.fetch("policy_differences")).to be_empty
          end
        end
      end
    SPEC

    def write_effects(ruby, digest, output)
      return unless ruby.fetch("status") == "mismatch"

      write_probe_spec(EFFECTS_TEMPLATE, "leave_effects_spec.rb", ruby, digest, output)
        .merge(scope: "ordered_policy_effects_only", differences: ruby.fetch("differences"))
    end

    def write_database(database, digest, output, minimum: nil)
      return unless database.fetch("status") == "mismatch"

      if minimum || database.key?("minimum_sha256")
        return unless minimum && minimum["status"] == "reproduced" && database["minimum_status"] == "included"

        frame = database.fetch("cases").fetch("minimum")
        allowed = { "allow" => true, "deny" => false }.fetch(minimum.fetch("rust"))
        unless minimum.fetch("minimum_sha256") == database.fetch("minimum_sha256") &&
               frame.fetch("call").eql?(minimum.fetch("call")) && frame.fetch("expected") == { "allowed" => allowed }
          raise ArgumentError, "database minimum differs from the reproduced input or expectation"
        end
        minimum = minimum.slice("status", "minimum_sha256", "call", "rust")
      end
      payload = JSON.generate(minimum)
      template = DATABASE_TEMPLATE.sub("__MINIMUM_DIGEST__", Digest::SHA256.hexdigest(payload))
                                  .sub("__MINIMUM__") { payload.dump }
      artifact = write_probe_spec(template, "leave_database_spec.rb", database, digest, output)
      artifact[:minimum_sha256] = minimum.fetch("minimum_sha256") if minimum
      artifact.merge(scope: minimum ? "rf36_sqlite_with_minimum" : "rf36_sqlite_and_policy_controls")
    end

    def write_probe_spec(template, name, run, digest, output)
      probe = run.fetch("source_sha256")
      raise ArgumentError, "invalid RF36 digest" unless [probe, digest].all? { |sha| sha.match?(/\A[0-9a-f]{64}\z/) }

      spec = template.sub("__EXPECTATION__", digest).gsub("__PROBE__", probe)
      File.open(File.join(output, name), "wbx") { |file| file.write(spec) }
      { path: name, sha256: Digest::SHA256.hexdigest(spec), execution: "not_run",
        expectation_sha256: digest, probe_sha256: probe }
    end

    private_class_method :write_probe_spec

    def write(witness, expectation_path, digest, output)
      return unless witness[:status] == "reproduced"

      bytes = File.binread(expectation_path)
      raise ArgumentError, "expectation changed" unless Digest::SHA256.hexdigest(bytes) == digest

      cases = JSON.parse(bytes).fetch("expectation").fetch("policy_cases")
      ids = witness.fetch(:case_ids)
      sequence = ids.map { |id| cases.fetch(id) }
      calls = sequence.map { |row| row.fetch("call") }
      expected = sequence.map { |row| row.fetch("expected") }
      unless !ids.empty? && calls.eql?(witness.fetch(:calls)) && expected.last.eql?(witness.fetch(:expected))
        raise ArgumentError, "counterexample inputs or expectation changed"
      end
      # A database-only mismatch needs the database replay, not a policy spec.
      return if expected.last.eql?(witness.fetch(:observed).fetch("decision"))

      examples = [{ name: "replays #{ids.last}", calls: calls, expected: expected }]
      [true, false].each do |allowed|
        controls = cases.select { |id, row| id != ids.last && row["expected"] == { "allowed" => allowed } }
        # A history can contain every positive fixture. In that case repeat
        # a prefix call in isolation to control for state carried by the test.
        control = controls.find { |id, _| !ids.include?(id) } || controls.first
        raise ArgumentError, "missing decision control" unless control

        examples << { name: "control #{control.first}", calls: [control.last.fetch("call")],
                      expected: [control.last.fetch("expected")] }
      end
      witness[:regression] = write_examples(examples, "leave_regression_spec.rb", output)
                             .merge(expectation_sha256: digest, scope: "policy_decisions_only")
    end

    # Called only with the current in-memory native replay, never a submitted report.
    def write_minimum(replay, output)
      return unless replay.fetch("status") == "reproduced"

      bytes = File.binread(File.join(output, "minimum.json"))
      digest = Digest::SHA256.hexdigest(bytes)
      raise ArgumentError, "minimum changed" unless digest == replay.fetch("minimum_sha256")

      witness = JSON.parse(bytes)
      call = witness.fetch("args")
      allowed = { "allow" => true, "deny" => false }.fetch(replay.fetch("rust"))
      unless call.eql?(replay.fetch("call")) && witness.fetch("result").equal?(!allowed)
        raise ArgumentError, "minimum input or decision changed"
      end

      examples = [{ name: "replays the isolated RF36 minimum", calls: [call], expected: [{ allowed: allowed }] }]
      write_examples(examples, "minimum_regression_spec.rb", output)
        .merge(minimum_sha256: digest, scope: "isolated_policy_decision_only")
    end

    def write_examples(examples, name, output)
      payload = JSON.generate(examples)
      spec = TEMPLATE.sub("__RF36_DIGEST__", Digest::SHA256.hexdigest(payload))
                     .sub("__RF36_EXAMPLES__") { payload.dump }
      File.open(File.join(output, name), "wbx") { |file| file.write(spec) }
      { path: name, sha256: Digest::SHA256.hexdigest(spec), execution: "not_run" }
    end
    private_class_method :write_examples
  end
end
