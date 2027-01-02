# frozen_string_literal: true

require_relative "checkout_git"
require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "../../tools/rails_formal"

module RailsFormal
  module LeaveReplay
    ROOT = File.expand_path("../..", __dir__)
    FIXTURE = "test/fixtures/rf36"
    LOCAL_TIMEOUT_FACTOR_ENV = "RF36_LOCAL_TIMEOUT_FACTOR".freeze
    PBT_TIMEOUT_SECONDS = 180
    MINIMUM_REPLAY_TIMEOUT_SECONDS = 180
    MINIMUM_SEARCH_TIMEOUT_SECONDS = 60
    MINIMUM_COMPILE_TIMEOUT_SECONDS = 60
    SUITES = { "normal" => ["#{FIXTURE}/neutral_policy_test.rb", 5],
               "lean" => ["test/rf36_lean_test.rb", 5],
               "differential" => ["test/rf36_quint_policy_test.rb", 3] }.freeze

    def self.local_timeout_factor
      raw = ENV.fetch(LOCAL_TIMEOUT_FACTOR_ENV, "1")
      raise ArgumentError, "#{LOCAL_TIMEOUT_FACTOR_ENV} must be an integer from 1 through 10" unless
        raw.match?(/\A(?:[1-9]|10)\z/)

      raw.to_i
    end

    def self.pbt_timeout_seconds(explicit = nil)
      return explicit unless explicit.nil?

      PBT_TIMEOUT_SECONDS * local_timeout_factor
    end

    def self.minimum_replay_timeout_seconds(explicit = nil)
      return explicit unless explicit.nil?

      MINIMUM_REPLAY_TIMEOUT_SECONDS * local_timeout_factor
    end

    def self.minimum_search_timeout_seconds(explicit = nil)
      return explicit unless explicit.nil?

      MINIMUM_SEARCH_TIMEOUT_SECONDS * local_timeout_factor
    end

    def self.minimum_compile_timeout_seconds(explicit = nil)
      return explicit unless explicit.nil?

      MINIMUM_COMPILE_TIMEOUT_SECONDS * local_timeout_factor
    end

    # Only name a revision when its committed blob is the exact file we ran.
    def self.source_revision(target, source)
      dir = File.dirname(File.realpath(target))
      revision, status = Open3.capture2e(CheckoutGit::ENVIRONMENT, "git", "rev-parse", "--verify", "HEAD", chdir: dir)
      return "unknown" unless status.success?

      blob, _, status = Open3.capture3(CheckoutGit::ENVIRONMENT, "git", "cat-file", "blob", "#{revision.strip}:./#{File.basename(target)}",
                                       chdir: dir, binmode: true)
      status.success? && blob == source ? revision.strip : "unknown"
    rescue SystemCallError
      "unknown"
    end

    # Enumerate the fixed finite RF36 domain in contract order. Recheck the
    # first witness in a new process without replaying the preceding calls.
    def self.minimum(fixture, contract, failure, digest)
      File.binwrite(File.join(fixture, "generated_property.rb"), VerificationPortfolio.generate_property_test(contract))
      run = lambda do |mode|
        args = [RbConfig.ruby, "find_minimum.rb", mode, failure.fetch("violation")]
        timeout = minimum_search_timeout_seconds
        out, err, code = RailsFormalCLI.capture(args, chdir: fixture, timeout: timeout)
        raise ArgumentError, "minimum #{mode} incomplete: #{err}" unless code.zero?
        JSON.parse(out)
      rescue Timeout::Error
        raise Timeout::Error, "minimum #{mode} timed out after #{timeout} seconds"
      end
      first = run.call("search")
      File.binwrite(File.join(fixture, "candidate.json"), JSON.generate(first.fetch("args")))
      replay = run.call("replay")
      fields = %w[property spec_sha256 target_sha256 violation args result actual_sha256]
      unless first.fetch("target_sha256") == digest && first.fetch("spec_sha256") == failure.dig("replay", "spec_sha256") &&
             first.fetch_values(*fields) == replay.fetch_values(*fields)
        raise ArgumentError, "minimum replay drift"
      end
      JSON.pretty_generate(first.merge("order" => "contract_lexicographic", "reproduced" => true))
    end

    # The differential suite instruments its target. Replay the unmodified
    # bytes separately so a saved regression binds to the caller's actual file.
    def self.rerun_pbt(dir, output, source, trace_calls: false)
      require_relative "verification_portfolio"
      fixture = File.join(dir, FIXTURE)
      target = File.join(fixture, "neutral_policy.rb")
      File.binwrite(target, source)
      args = [RbConfig.ruby, "#{FIXTURE}/run_pbt.rb", "#{FIXTURE}/neutral_policy.rb"]
      args << "trace" if trace_calls
      evidence = { argv: args, files: {} }
      timeout = pbt_timeout_seconds
      factor = local_timeout_factor
      begin
        out, err, code = RailsFormalCLI.capture(args, chdir: dir, timeout: timeout)
      rescue Timeout::Error
        raise Timeout::Error, "PBT target replay timed out after #{timeout} seconds"
      end
      evidence[:timeout_seconds] = timeout
      evidence[:timeout_factor] = factor
      evidence[:exit] = code
      evidence[:stderr] = err unless err.empty?
      data = JSON.parse(out)
      File.binwrite(File.join(output, "pbt.json"), out)
      evidence[:files]["pbt.json"] = Digest::SHA256.hexdigest(out)
      return evidence unless code == 1 && data["status"] == "failed" && data["counterexample_status"] == "confirmed"

      failures = data.fetch("failures")
      digest = Digest::SHA256.hexdigest(source)
      unless failures.all? { |failure| failure.dig("replay", "target_sha256") == digest }
        raise ArgumentError, "rerun target differs from supplied policy"
      end
      contract = JSON.parse(File.read(File.join(fixture, "pbt_contract.json")))
      spec = VerificationPortfolio.generate_regression_spec(contract, failures)
      File.binwrite(File.join(output, "leave_spec.rb"), spec)
      evidence[:files]["leave_spec.rb"] = Digest::SHA256.hexdigest(spec)
      if (failure = failures.find { |row| row["kind"] == "postcondition" })
        witness = minimum(fixture, contract, failure, digest)
        File.binwrite(File.join(output, "minimum.json"), witness)
        evidence[:files]["minimum.json"] = Digest::SHA256.hexdigest(witness)
        require_relative "leave_model_replay"
        evidence[:minimum_models] = LeaveModelReplay.observe(fixture, output, witness)
      end
      evidence
    rescue Timeout::Error, SystemCallError, JSON::ParserError, ArgumentError, KeyError => error
      evidence.merge(error: error.message)
    end

    # Diagnostic only. The RSpec child receives the call without any model answers.
    def self.minimum_rspec(output, source, rerun)
      require_relative "leave_rspec_replay"
      digest = rerun.fetch(:files).fetch("minimum.json")
      record = { "minimum_sha256" => digest, "status" => "incomplete" }
      bytes = File.binread(File.join(output, "minimum.json"))
      models = rerun.fetch(:minimum_models)
      unless Digest::SHA256.hexdigest(bytes) == digest && models.fetch("minimum_sha256") == digest
        return record.merge("error" => "minimum changed")
      end

      decisions = %w[lean quint].map { |name| models.dig(name, "decision") }
      unless decisions.first == decisions.last && %w[allow deny].include?(decisions.first)
        return record.merge("error" => "no common model decision")
      end

      call = JSON.parse(bytes).fetch("args")
      record.merge(LeaveRSpecReplay.run(output, "minimum-rspec", source, [call], [decisions.first]))
    rescue KeyError, JSON::ParserError, SystemCallError => error
      record.merge("error" => error.message)
    end

    def self.changed_inputs(target, source, service = nil, service_bytes = nil)
      inputs = { "policy" => [target, source] }
      inputs["service"] = [service, service_bytes] if service
      inputs.reject do |_, (path, bytes)|
        File.file?(path) && File.binread(path) == bytes
      rescue SystemCallError
        false
      end.keys
    end

    def self.run(target, output)
      supplied_path = target
      target = File.realpath(target)
      source = File.binread(target)
      output = File.expand_path(output)
      Dir.mkdir(output)
      report = { target_sha256: Digest::SHA256.hexdigest(source), target_commit: source_revision(target, source),
                 seed: 36,
                 ruby: RUBY_DESCRIPTION, normative_approved: false, runs: [] }
      Dir.mktmpdir("leave-replay") do |dir|
        fixture = File.join(dir, FIXTURE)
        FileUtils.mkdir_p(fixture)
        # Keep the existing suites unchanged. Only the supplied implementation
        # occupies neutral_policy.rb in the temporary tree.
        inputs = %w[REQUIREMENTS.md independent_expectation.json database_expectation.json leave_policy.qnt
                    NeutralPolicy.lean LeaveEffects.lean RailsD03.lean pbt_contract.json find_minimum.rb policy_probe.rb run_rspec.rb run_pbt.rb].map { |name| "#{FIXTURE}/#{name}" }
        inputs << "lean-toolchain"
        inputs << "tools/rf36_quint_evaluator.cjs"
        inputs.concat(SUITES.values.map(&:first))
        report[:inputs] = inputs.to_h do |path|
          dest = File.join(dir, path)
          FileUtils.mkdir_p(File.dirname(dest))
          FileUtils.cp(File.join(ROOT, path), dest)
          [path, Digest::SHA256.file(dest).hexdigest]
        end
        report[:approval] = JSON.parse(File.read(File.join(fixture, "independent_expectation.json"))).dig("approval", "status")
        File.binwrite(File.join(fixture, "neutral_policy.rb"), source)
        %w[tools/rails_formal.rb lib/rails_formal/verification_portfolio.rb].each do |path|
          dest = File.join(dir, path)
          FileUtils.mkdir_p(File.dirname(dest))
          File.write(dest, "require #{File.join(ROOT, path).inspect}\n")
          report[:inputs][path] = Digest::SHA256.file(File.join(ROOT, path)).hexdigest
        end
        require_relative "leave_model_replay"
        report[:lean_version] = LeaveModelReplay.lean_version(dir)
        trace = File.join(output, "observations.json")
        env = { "RF36_OBSERVATIONS" => trace, "QUINT_BIN" => ENV.fetch("QUINT_BIN", "quint"),
                "MT_CPU" => "1", "MT_NO_PLUGINS" => "1" }
        SUITES.each do |name, (script, count)|
          args = [RbConfig.ruby, script, "--seed", "36"]
          begin
            out, err, code = RailsFormalCLI.capture(args, chdir: dir, env: env, timeout: 180)
          rescue Timeout::Error, SystemCallError => e
            out, err, code = "", e.message, nil
          end
          log = File.join(output, "#{name}.log")
          File.binwrite(log, out + "\n" + err)
          counts = RailsFormalCLI.minitest_counts(out)
          complete = code == 0 && RailsFormalCLI.minitest_complete?(counts, count)
          report[:runs] << { counts: counts, suite: name, argv: args, exit: code, complete: complete,
                             log_sha256: Digest::SHA256.file(log).hexdigest }
        end
        unless report[:runs].all? { |row| row[:complete] }
          rerun = report[:pbt_rerun] = rerun_pbt(dir, output, source)
          if rerun.dig(:files, "minimum.json")
            rerun[:minimum_rspec] = minimum_rspec(output, source, rerun)
          end
        end
        require_relative "leave_review"
        review = LeaveReview.collect(fixture, report)
        review_path = File.join(output, "review.json")
        File.binwrite(review_path, JSON.pretty_generate(review))
        report[:review_sha256] = Digest::SHA256.file(review_path).hexdigest
        report[:review_status] = review.fetch("status")
        report[:observations_sha256] = Digest::SHA256.file(trace).hexdigest if File.file?(trace)
      end
      changed = changed_inputs(supplied_path, source)
      report[:changed_inputs] = changed unless changed.empty?
      report[:execution_complete] = changed.empty? && report.key?(:observations_sha256) && report[:runs].all? { |row| row[:complete] }
      File.write(File.join(output, "report.json"), JSON.pretty_generate(report))
      report[:execution_complete]
    end
  end
end
