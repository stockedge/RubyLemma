# frozen_string_literal: true

require_relative "verification_portfolio"
require_relative "../../tools/rails_formal"

module RailsFormal
  module VerificationPortfolio
    # Only run the repository-owned sample. Never dispatch a registry's commands.
    def self.run_request_portfolio
      { "properties" => [ExecutedProperty.request_retry] }
    end

    class ExecutedProperty
      def self.request_retry
        runner = RequestRunner.new
        before = runner.snapshot
        row = runner.execute(*before)
        unchanged = -> { runner.snapshot == before }
        raise InvalidPlan, "request inputs changed during execution" unless unchanged.call

        new(row, RequestRunner::ROOT, unchanged)
      end
    end

    class RequestRunner
      ROOT = File.expand_path("../..", __dir__)
      DRIVER = "test/rf33_request_replay_test.rb"
      MODEL = "rails_example/quint/request_retries.qnt"
      PROOF = "test/rf33_request_contract.lean"
      THEOREMS = %w[retry_does_not_add_row payload_conflict_preserves_existing_rows].freeze
      INPUTS = [DRIVER, MODEL, PROOF, "Rails/RequestCreation.lean", "Examples/Authorization.lean",
                "Examples/PaidLeave.lean", "rails_example/{app,config,spec}/**/*.{rb,json,yml}",
                "rails_example/Gemfile*", "rails_example/.rspec", "lean-toolchain",
                "lib/rails_formal/{request_portfolio,verification_portfolio}.rb", "tools/rails_formal.rb"].freeze

      def snapshot
        revision, status = Open3.capture2("git", "rev-parse", "HEAD", chdir: ROOT)
        raise InvalidPlan, "cannot identify request checkout" unless status.success?

        files = Dir.glob(INPUTS, base: ROOT).sort.to_h { |path| [path, digest(path)] }
        [revision.strip, Digest::SHA256.hexdigest(JSON.generate(files))]
      end

      def execute(commit, inputs)
        @base = { "property_id" => "request_idempotency", "commit" => commit, "inputs_sha256" => inputs }
        evidence = {}
        Dir.mktmpdir("request-portfolio") do |dir|
          result = File.join(dir, "observations.json")
          normal = run_test("test_ordinary_retry_example", {})
          evidence["normal_test"] = record("normal_test", "rails_example/spec/rails_leave_approval_spec.rb",
                                           normal, "runs" => 1, "assertions" => normal.fetch("assertions"),
                                           "test_name" => "test_ordinary_retry_example", "errors" => 0, "skips" => 0)
          replay = run_test("test_replay_live_rails_requests_in_quint", "RF33_RESULTS" => result)
          replay["observations_sha256"] = Digest::SHA256.file(result).hexdigest
          data = JSON.parse(File.read(result))
          traces = data.fetch("traces")
          states = data.fetch("quint")
          raise InvalidPlan, "incomplete request observations" unless traces.size == 32 && traces.all? { |t| t.size == 5 }

          rows = traces.flatten.map { |r| r.fetch_values("stored_key", "status", "stored_days", "audits", "used") }
          raise InvalidPlan, "request model disagrees" unless states == rows

          # The driver nests RSpec, Quint and the pairwise comparison. Bind
          # each method to its own measured output, retaining the common log.
          rails_digest = Digest::SHA256.hexdigest(JSON.generate(traces))
          quint_digest = Digest::SHA256.hexdigest(JSON.generate(states))
          evidence["pbt"] = record("pbt", "rails_example/spec/request_idempotency_property_spec.rb", replay,
                                   "trials" => traces.size, "accepted" => traces.size, "seed" => 33,
                                   "rails_trace_sha256" => rails_digest)
          evidence["model_check"] = record("model_check", MODEL, replay,
                                           "model_sha256" => digest(MODEL), "states_explored" => states.size,
                                           "property_name" => "request_idempotency", "scope" => "simulation",
                                           "quint_states_sha256" => quint_digest,
                                           "execution_status" => "completed")
          evidence["differential"] = record("differential", DRIVER, replay,
                                            "cases_executed" => rows.size, "disagreements" => 0,
                                            "rails_trace_sha256" => rails_digest, "quint_states_sha256" => quint_digest)
        end
        evidence["theorem"] = theorem
        { "id" => "request_idempotency", "description" => "Authorized sequential retry and payload conflict",
          "risks" => { "crud" => "high", "approval" => "high", "synchronization" => "high" },
          "methods" => evidence.transform_values { "passed" }, "method_evidence" => evidence }
      end

      private

      def digest(path)
        Digest::SHA256.file(File.join(ROOT, path)).hexdigest
      end

      def run(argv, env = {})
        out, err, code = RailsFormalCLI.capture(argv, chdir: ROOT, timeout: 240, env: env)
        raise InvalidPlan, "#{argv.join(' ')} exit #{code}: #{(out + err).lines.last(12).join}" unless code == 0

        [out, { "argv" => argv, "exit_code" => code,
                "stdout_sha256" => Digest::SHA256.hexdigest(out), "stderr_sha256" => Digest::SHA256.hexdigest(err) }]
      end

      def run_test(name, env)
        out, receipt = run([RbConfig.ruby, DRIVER, "--seed", "33", "--name", name], env)
        counts = out.scan(/^1 runs?, (\d+) assertions?, 0 failures?, 0 errors?, 0 skips?\s*$/)
        raise InvalidPlan, "missing successful #{name} result" unless counts.size == 1 && counts.first.first.to_i.positive?

        receipt.merge("assertions" => counts.first.first.to_i)
      end

      def record(kind, path, receipt, fields)
        @base.merge(receipt, fields).merge(
          "path" => path, "artifact_sha256" => digest(path), "method_kind" => kind,
          "execution_id" => Digest::SHA256.hexdigest(JSON.generate([@base, kind, receipt, fields])),
          "result" => "passed", "failures" => 0
        )
      end

      def theorem
        _, build = run(%w[lake build Rails.RequestCreation:leanArts])
        out, receipt = run(["lake", "env", "lean", PROOF])
        names = THEOREMS.map { |name| "Rails.RequestCreation.#{name}" }
        axioms = names.flat_map do |name|
          hits = out.scan(/'#{Regexp.escape(name)}' depends on axioms:\s*\[([^\]]*)\]/)
          raise InvalidPlan, "missing axiom check for #{name}" unless hits.length == 1

          hits.first.first.split(",").map(&:strip)
        end.uniq
        raise InvalidPlan, "unapproved proof dependencies" unless (axioms - ALLOWED_LEAN_AXIOMS).empty?

        statement = File.binread(File.join(ROOT, PROOF)).force_encoding(Encoding::UTF_8)
        record("theorem", PROOF, receipt, "build" => build, "theorem_name" => names.join(", "),
               "statement" => statement, "statement_sha256" => digest(PROOF),
               "lean_verified" => true, "axioms" => axioms)
      end
    end
    private_constant :RequestRunner
  end
end
