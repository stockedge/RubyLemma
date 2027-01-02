# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "request_trials"

module RailsFormal
  module RequestSample
    module_function

    ROOT = File.expand_path("../..", __dir__)
    PROOF_SOURCES = %w[
      lean-toolchain
      Rails/RequestCreation.lean
      Examples/Authorization.lean
      Examples/PaidLeave.lean
      test/rf33_request_contract.lean
    ].freeze
    FILES = (PROOF_SOURCES + %w[
      lakefile.toml
      lake-manifest.json
      vendor/ruby-lean/ruby-lean/lakefile.toml
      vendor/ruby-lean/ruby-lean/lake-manifest.json
      test/rf33_request_replay_test.rb
      test/rf33_request_key.lean
      test/rf33_request_key_test.rb
      rails_example/Gemfile
      rails_example/Gemfile.lock
      rails_example/.rspec
      rails_example/quint/request_retries.qnt
      rails_example/config/application.rb
      rails_example/config/boot.rb
      rails_example/config/environment.rb
      rails_example/config/routes.rb
      rails_example/config/initializers/verified_models.rb
      rails_example/config/database.yml
      rails_example/app/controllers/rails_leave_requests_controller.rb
      rails_example/app/models/department_name.rb
      rails_example/app/models/strict_nat.rb
      rails_example/app/models/leave_request.rb
      rails_example/app/models/employee_record.rb
      rails_example/app/models/leave_request_record.rb
      rails_example/app/models/leave_audit_record.rb
      rails_example/app/verified/lean_runtime.rb
      rails_example/app/verified/paid_leave.rb
      rails_example/app/verified/authorization.rb
      rails_example/app/effects/leave_effects.rb
      rails_example/app/effects/rails_effect_contract.rb
      rails_example/app/effects/lean_contract.json
      rails_example/spec/rails_helper.rb
      rails_example/spec/rails_leave_approval_spec.rb
      rails_example/spec/request_idempotency_property_spec.rb
      rails_example/spec/request_key_json_spec.rb
      tools/verification_portfolio.rb
      tools/rails_formal.rb
      tools/rspec_to_quint.rb
      tools/rails_ruby_bin.rb
      lib/rails_formal/checkout_git.rb
      lib/rails_formal/request_sample.rb
      lib/rails_formal/request_portfolio.rb
      lib/rails_formal/request_trials.rb
      lib/rails_formal/rf33_independent_contract.rb
      lib/rails_formal/verification_portfolio.rb
      lib/rails_formal/integer_bounds.rb
      lib/rails_formal/integer_parity.rb
      lib/rails_formal/semantic_diff.rb
      lib/rails_formal/policy_expression.rb
      lib/rails_formal/evidence.rb
      lib/rails_formal/governance.rb
      lib/rails_formal/validation.rb
      lib/rails_formal/openai_hypothesis_provider.rb
      lib/rails_formal/gemini_hypothesis_provider.rb
      lib/rails_formal/semantic_preservation.rb
      lib/rails_formal/hypothesis_checker.rb
    ]).freeze

    # Advice only. Never feed the proposed policy back into verification.
    def conflict_review(report, output, source_root)
      withheld = { "recommendation" => "withhold" }
      evidence = report.fetch("properties").fetch(0).fetch("method_evidence")
      commit = report.fetch("sample_commit")
      return withheld unless report.dig("ci", "strict_exit_code") == 0 &&
                             report["revision_scope"] == "disposable_packaged_sample" &&
                             evidence.values.all? { |row| row.fetch("commit") == commit } &&
                             evidence.dig("theorem", "lean_verified") == true &&
                             evidence.dig("differential", "disagreements") == 0

      files = report.fetch("sample_artifacts")
      return withheld unless files.fetch("observations.json") == evidence.dig("differential", "observations_sha256")

      observations, replay, inputs, model = %w[observations.json conflict_replay.json conflict_inputs.json conflict.qnt].map do |name|
        bytes = File.binread(File.join(output, name))
        return withheld unless Digest::SHA256.hexdigest(bytes) == files.fetch(name)

        name.end_with?(".json") ? RequestTrials.parse(bytes) : bytes
      end
      return withheld unless observations.is_a?(Hash) && replay.is_a?(Hash)

      traces = observations.fetch("traces")
      RequestTrials.verify!(traces)
      rows = traces.flatten
      states = rows.map { |row| row.fetch_values("stored_key", "status", "stored_days", "audits", "used") }
      return withheld unless states.eql?(observations.fetch("quint"))

      conflicts = rows.each_index.select { |i| rows[i]["status"] == 409 }
      mutant = states.map { |key, status, *rest| [key, status == 409 ? 200 : status, *rest] }
      trial = traces.index { |trace| trace[1]["status"] == 409 }
      trace = traces.fetch(trial)
      start = trial * trace.size
      return withheld unless inputs.eql?(trace.take(2).map { |row| row.slice("key", "days") }) &&
                             replay.fetch("model_sha256") == Digest::SHA256.hexdigest(model) &&
                             replay.fetch("start_index").eql?(start) && replay.fetch("conflict_indices").eql?(conflicts) &&
                             mutant.eql?(replay.fetch("mutant_states")) &&
                             mutant.slice(start, 2).eql?(replay.fetch("prefix_states"))

      {
        "scope" => "Packaged POST /leave/requests, same owner, sequential requests only",
        "decision" => "pending", "recommendation" => "reject_changed_days",
        "question" => "Should a reused key with changed days return 409, replay the original response with 200, or follow another rule?",
        "inputs" => inputs, "start_index" => start,
        "rails_and_quint" => trace.take(2).map { |row| row.fetch("status") },
        "hypothetical_quint" => replay.fetch("prefix_states").map { |state| state.fetch(1) },
        "unchanged_retry" => trace.find { |row| row["status"] == 200 },
        "reason" => "409 exposes a changed request. A 200 could make the caller believe the new days were saved.",
        "tradeoff" => "Key-only replay simplifies retries. Prefer it if the API contract explicitly ignores changed payloads.",
        "regression" => "Replay both inputs and check one original row, one audit and no leave used. Retry the original days for 200.",
        "model_limit" => "payload_conflict_preserves_existing_rows concerns model rows only. It does not choose HTTP policy.",
        "sources" => %w[rails_example/app/controllers/rails_leave_requests_controller.rb
                        rails_example/spec/request_idempotency_property_spec.rb
                        rails_example/quint/request_retries.qnt Rails/RequestCreation.lean].to_h do |path|
          [path, Digest::SHA256.file(File.join(source_root, path)).hexdigest]
        end
      }
    rescue KeyError, IndexError, TypeError, ArgumentError, JSON::ParserError, SystemCallError
      withheld
    end

    def run(output)
      Dir.mkdir(output, 0o700)
      Dir.mktmpdir("rf33-sample-") do |dir|
        FILES.each do |path|
          target = File.join(dir, path)
          FileUtils.mkdir_p(File.dirname(target))
          FileUtils.cp(File.join(ROOT, path), target)
        end
        # Never inherit a caller's repository, hooks, index or signing config.
        env = ENV.keys.grep(/\AGIT_/i).to_h { |name| [name, nil] }
        env.merge!("GIT_CONFIG_NOSYSTEM" => "1", "GIT_CONFIG_GLOBAL" => File::NULL,
                   "BUNDLE_GEMFILE" => nil, "BUNDLE_FROZEN" => "true")
        git = lambda do |*args|
          out, err, status = Open3.capture3(env, "git", *args, chdir: dir)
          raise ArgumentError, "sample git #{args.first} failed: #{err}" unless status.success?

          out.strip
        end
        git.call("init", "--quiet", "--template=")
        git.call("add", "--force", "--", *FILES)
        git.call("-c", "user.name=RubyLemma sample", "-c", "user.email=sample@example.invalid",
                 "commit", "--quiet", "-m", "Disposable request sample")
        commit = git.call("rev-parse", "HEAD")
        args = [RbConfig.ruby, "tools/verification_portfolio.rb", "request-run", "--output", "request.json"]
        export = File.join(dir, "diagnostics")
        Dir.mkdir(export, 0o700)
        env["RF33_SAMPLE_EXPORT"] = export
        _, err, status = Open3.capture3(env, *args, chdir: dir)
        unless File.file?(File.join(dir, "request.json"))
          warn "request sample incomplete: #{err}"
          return 2
        end

        report = JSON.parse(File.binread(File.join(dir, "request.json")))
        report.merge!("revision_scope" => "disposable_packaged_sample", "sample_commit" => commit)
        if status.success?
          report["proof_sources"] = PROOF_SOURCES.to_h do |name|
            bytes = File.binread(File.join(dir, name))
            destination = File.join(output, "proof", name)
            FileUtils.mkdir_p(File.dirname(destination))
            File.open(destination, "wbx") { |file| file.write(bytes) }
            [name, Digest::SHA256.hexdigest(bytes)]
          end
          report["sample_artifacts"] = %w[observations.json key_contract.json conflict.qnt conflict_replay.json conflict_inputs.json].to_h do |name|
            bytes = File.binread(File.join(export, name))
            File.open(File.join(output, name), "wbx") { |f| f.write(bytes) }
            [name, Digest::SHA256.hexdigest(bytes)]
          end
          report["conflict_review"] = conflict_review(report, output, dir)
        end
        path = File.expand_path("report.json", output)
        File.open(path, "wbx") { |file| file.write(JSON.pretty_generate(report)) }
        puts path
        status.exitstatus || 2
      end
    end
  end
end
