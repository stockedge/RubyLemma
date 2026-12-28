# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "../../tools/rails_formal"

module RailsFormal
  module LeaveReplay
    ROOT = File.expand_path("../..", __dir__)
    FIXTURE = "test/fixtures/rf36"
    SUITES = { "normal" => ["#{FIXTURE}/neutral_policy_test.rb", 5],
               "lean" => ["test/rf36_lean_test.rb", 3],
               "differential" => ["test/rf36_quint_policy_test.rb", 3] }.freeze

    # Only name a revision when its committed blob is the exact file we ran.
    def self.source_revision(target, source)
      dir = File.dirname(File.realpath(target))
      revision, status = Open3.capture2e("git", "rev-parse", "--verify", "HEAD", chdir: dir)
      return "unknown" unless status.success?

      blob, _, status = Open3.capture3("git", "cat-file", "blob", "#{revision.strip}:./#{File.basename(target)}",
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
        out, err, code = RailsFormalCLI.capture(args, chdir: fixture, timeout: 60)
        raise ArgumentError, "minimum #{mode} incomplete: #{err}" unless code.zero?
        JSON.parse(out)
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
      out, err, code = RailsFormalCLI.capture(args, chdir: dir, timeout: 180)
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

    def self.run(target, output)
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
        inputs = %w[REQUIREMENTS.md independent_expectation.json leave_policy.qnt
                    NeutralPolicy.lean pbt_contract.json find_minimum.rb policy_probe.rb run_rspec.rb run_pbt.rb].map { |name| "#{FIXTURE}/#{name}" }
        inputs.concat(SUITES.values.map(&:first))
        report[:inputs] = inputs.to_h do |path|
          dest = File.join(dir, path)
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
        trace = File.join(output, "observations.json")
        env = { "RF36_OBSERVATIONS" => trace, "QUINT_BIN" => ENV.fetch("QUINT_BIN", "quint"),
                "MT_CPU" => "1", "MT_NO_PLUGINS" => "1" }
        SUITES.each do |name, (script, count)|
          args = [RbConfig.ruby, script, "--seed", "36"]
          begin
            out, err, code = RailsFormalCLI.capture(args, chdir: dir, env: env, timeout: 180)
            complete = code.zero? && out.match?(/^#{count} runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips$/)
          rescue Timeout::Error, SystemCallError => e
            out, err, code, complete = "", e.message, nil, false
          end
          log = File.join(output, "#{name}.log")
          File.binwrite(log, out + "\n" + err)
          summary = out.match(/^(\d+) runs, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips$/)
          counts = %w[runs assertions failures errors skips].zip(summary.captures.map(&:to_i)).to_h if summary
          report[:runs] << { counts: summary && counts, suite: name, argv: args, exit: code, complete: complete,
                             log_sha256: Digest::SHA256.file(log).hexdigest }
        end
        unless report[:runs].all? { |row| row[:complete] }
          report[:pbt_rerun] = rerun_pbt(dir, output, source)
        end
        require_relative "leave_review"
        review = LeaveReview.collect(fixture, report)
        review_path = File.join(output, "review.json")
        File.binwrite(review_path, JSON.pretty_generate(review))
        report[:review_sha256] = Digest::SHA256.file(review_path).hexdigest
        report[:review_status] = review.fetch("status")
        report[:observations_sha256] = Digest::SHA256.file(trace).hexdigest if File.file?(trace)
      end
      report[:execution_complete] = report.key?(:observations_sha256) && report[:runs].all? { |row| row[:complete] }
      File.write(File.join(output, "report.json"), JSON.pretty_generate(report))
      report[:execution_complete]
    end
  end
end
