# frozen_string_literal: true

require_relative "verification_portfolio"
require_relative "request_trials"
require_relative "rf33_independent_contract"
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
      SUBJECT = "rails_example/app/controllers/rails_leave_requests_controller.rb"
      GENERATOR = "rails_example/spec/request_idempotency_property_spec.rb"
      PROOF = "test/rf33_request_contract.lean"
      THEOREMS = %w[retry_does_not_add_row payload_conflict_preserves_existing_rows].freeze
      # Fixed build inputs must stay in the snapshot even if a file disappears.
      LAKE_INPUTS = %w[lakefile.toml lake-manifest.json vendor/ruby-lean/ruby-lean/lakefile.toml
                       vendor/ruby-lean/ruby-lean/lake-manifest.json].freeze
      INPUTS = [DRIVER, MODEL, PROOF, "Rails/RequestCreation.lean", "Examples/Authorization.lean",
                "Examples/PaidLeave.lean", "rails_example/{app,config,spec}/**/*.{rb,json,yml}",
                "rails_example/Gemfile*", "rails_example/.rspec", "lean-toolchain",
                "lib/rails_formal/{checkout_git,request_portfolio,request_trials,rf33_independent_contract,verification_portfolio}.rb",
                "tools/rails_formal.rb"].freeze

      def snapshot
        revision, status = Open3.capture2(CheckoutGit::ENVIRONMENT, "git", "rev-parse", "--verify", "HEAD^{commit}", chdir: ROOT)
        raise InvalidPlan, "cannot identify request checkout" unless status.success?

        files = (Dir.glob(INPUTS, base: ROOT) | LAKE_INPUTS).sort.to_h { |path| [path, digest(path)] }
        [revision.strip, Digest::SHA256.hexdigest(JSON.generate(files))]
      end

      def execute(commit, inputs)
        contract = { "spec_sha256" => digest(PROOF), "subject_path" => SUBJECT, "subject_sha256" => digest(SUBJECT) }
        @base = contract.merge(
          "property_id" => "request_idempotency", "commit" => commit, "inputs_sha256" => inputs,
          "spec_path" => PROOF, "generator_sha256" => digest(GENERATOR), "model_sha256" => digest(MODEL),
          "dependencies_sha256" => digest("rails_example/Gemfile.lock"),
          "input_scope" => { "seed" => 33, "sequences" => 32, "requests_per_sequence" => 5,
                             "requested_days" => [1, 2, 3, 4], "concurrent" => false }
        )
        evidence = {}
        Dir.mktmpdir("request-portfolio") do |dir|
          result = File.join(dir, "observations.json")
          normal_path = File.join(dir, "normal.json")
          normal = run_test("test_ordinary_retry_example", "RF33_NORMAL_RESULTS" => normal_path)
          normal["commands"] = JSON.parse(File.read(normal_path))
          evidence["normal_test"] = record("normal_test", "rails_example/spec/rails_leave_approval_spec.rb",
                                           normal, "runs" => 1, "assertions" => normal.fetch("assertions"),
                                           "test_name" => "test_ordinary_retry_example", "errors" => 0, "skips" => 0)
          contract_path = File.join(dir, "contract.json")
          adapter = run_test("test_json_key_adapter_contract", "RF33_CONTRACT_RESULTS" => contract_path)
          adapter.merge!(JSON.parse(File.binread(contract_path)))
          evidence["contract_test"] = record(
            "contract_test", "rails_example/spec/request_key_json_spec.rb", adapter,
            "cases_executed" => adapter.fetch("examples").size,
            "input_scope" => { "seed" => 33, "adapter" => "POST /leave/requests", "content_type" => "application/json" }
          )
          replay = run_test("test_replay_live_rails_requests_in_quint", "RF33_RESULTS" => result)
          bytes = File.binread(result)
          replay["observations_sha256"] = Digest::SHA256.hexdigest(bytes)
          begin
            data = RequestTrials.parse(bytes)
            RequestTrials.verify!(data.fetch("traces"))
          rescue JSON::ParserError, ArgumentError, KeyError, TypeError => e
            raise InvalidPlan, "invalid request observations: #{e.message}"
          end
          independent_observation = verify_independent_observations!(data)
          replay["commands"] = data.fetch("commands")
          traces = data.fetch("traces")
          states = data.fetch("quint")

          rows = traces.flatten.map { |r| r.fetch_values("stored_key", "status", "stored_days", "audits", "used") }
          raise InvalidPlan, "request model disagrees" unless states.eql?(rows)

          # The driver nests RSpec, Quint and the pairwise comparison. Bind
          # each method to its own measured output, retaining the common log.
          rails_digest = Digest::SHA256.hexdigest(JSON.generate(traces))
          quint_digest = Digest::SHA256.hexdigest(JSON.generate(states))
          evidence["pbt"] = record("pbt", GENERATOR, replay,
                                   "trials" => traces.size, "accepted" => traces.size, "seed" => 33,
                                   "rails_trace_sha256" => rails_digest,
                                   "independent_observation" => independent_observation)
          evidence["model_check"] = record("model_check", MODEL, replay,
                                           "states_explored" => states.size,
                                           "property_name" => "request_idempotency", "scope" => "simulation",
                                           "quint_states_sha256" => quint_digest,
                                           "execution_status" => "completed",
                                           "independent_observation" => independent_observation)
          evidence["differential"] = record("differential", DRIVER, replay,
                                            "cases_executed" => rows.size, "disagreements" => 0,
                                            "rails_trace_sha256" => rails_digest, "quint_states_sha256" => quint_digest,
                                            "independent_observation" => independent_observation)
        end
        evidence["theorem"] = theorem
        { **contract, "id" => "request_idempotency", "description" => "Authorized sequential retry and payload conflict",
          "risks" => { "crud" => "high", "approval" => "high", "synchronization" => "high",
                       "dependency_boundary" => "high" },
          "methods" => evidence.transform_values { "passed" }, "method_evidence" => evidence }
      end

      private

      def verify_independent_observations!(data)
        Rf33IndependentContract.verify!(data)
      rescue ArgumentError => e
        raise InvalidPlan, "independent RF33 observation mismatch: #{e.message}"
      end

      def digest(path)
        Digest::SHA256.file(File.join(ROOT, path)).hexdigest
      end

      def run(argv, env = {})
        out, err, code = RailsFormalCLI.capture(argv, chdir: ROOT, timeout: replay_timeout_seconds,
                                                 env: CheckoutGit::ENVIRONMENT.merge(env))
        raise InvalidPlan, "#{argv.join(' ')} exit #{code}: #{(out + err).lines.last(12).join}" unless code == 0

        [out, { "argv" => argv, "exit_code" => code,
                "stdout_sha256" => Digest::SHA256.hexdigest(out), "stderr_sha256" => Digest::SHA256.hexdigest(err) }]
      end

      def replay_timeout_seconds(raw = ENV["RAILS_REPLAY_TIMEOUT_SECONDS"])
        return 240 if raw.nil?
        unless /\A[0-9]+\z/.match?(raw) && (90..600).cover?(raw.to_i)
          raise InvalidPlan, "RAILS_REPLAY_TIMEOUT_SECONDS must be an integer in 90..600"
        end

        raw.to_i
      end

      def run_test(name, env)
        out, receipt = run([RbConfig.ruby, DRIVER, "--seed", "33", "--name", name], env)
        counts = RailsFormalCLI.minitest_counts(out)
        raise InvalidPlan, "missing successful #{name} result" unless RailsFormalCLI.minitest_complete?(counts, 1)

        receipt.merge("tool" => "ruby", "tool_version" => RUBY_DESCRIPTION, "assertions" => counts.fetch("assertions"))
      end

      def record(kind, path, receipt, fields)
        payload = @base.merge(receipt, fields).merge(
          "path" => path, "artifact_sha256" => digest(path), "method_kind" => kind,
          "execution_id" => Digest::SHA256.hexdigest(JSON.generate([@base, kind, receipt, fields])),
          "result" => "passed", "failures" => 0
        )
        payload.merge("evidence_sha256" => Digest::SHA256.hexdigest(JSON.generate(payload)))
      end

      def theorem
        _, build = run(%w[lake build Rails.RequestCreation:leanArts])
        out, receipt = run(["lake", "env", "lean", PROOF])
        version, = run(%w[lake env lean --version])
        raise InvalidPlan, "missing Lean version" if version.strip.empty?

        receipt.merge!("tool" => "lean", "tool_version" => version.strip)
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
