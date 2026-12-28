# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf36GemReplayTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "bin/rubylemma")
  TARGET = File.join(__dir__, "fixtures/rf36/neutral_policy.rb")

  def test_trusted_file_and_mutated_boundary
    Dir.mktmpdir do |dir|
      target = File.join(dir, "policy copy.rb")
      FileUtils.cp(TARGET, target)
      git = lambda do |*args|
        out, err, status = Open3.capture3("git", "-c", "core.autocrlf=false", *args, chdir: dir)
        assert status.success?, err
        out.strip
      end
      git.call("init", "-q")
      git.call("add", "--", File.basename(target))
      git.call("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
               "commit", "--no-gpg-sign", "-qm", "baseline")
      command = [RbConfig.ruby, CLI, "replay-leave", "--allow-execution", target]
      _, err, status = Open3.capture3(*command, "baseline", chdir: dir)
      assert status.success?, err
      report = JSON.parse(File.read(File.join(dir, "baseline/report.json")))
      assert_equal git.call("rev-parse", "HEAD"), report.fetch("target_commit")
      assert_equal [5, 3, 3], report.fetch("runs").map { |row| row.dig("counts", "runs") }
      refute report.key?("pbt_rerun")
      assert_equal "pending", report.fetch("approval")
      assert_equal false, report.fetch("normative_approved")
      assert_equal Digest::SHA256.file(target).hexdigest, report.fetch("target_sha256")
      assert_equal [0, 0, 0], report.fetch("runs").map { |row| row.fetch("exit") }
      review_path = File.join(dir, "baseline/review.json")
      assert_equal Digest::SHA256.file(review_path).hexdigest, report.fetch("review_sha256")
      baseline = JSON.parse(File.read(review_path))
      assert_equal 16, baseline.fetch("controls").length
      assert_empty baseline.fetch("differences")
      assert_equal false, baseline.fetch("normative_approved")
      assert_equal "pending", baseline.fetch("approval")
      trace = JSON.parse(File.read(File.join(dir, "baseline/observations.json")))
      assert_equal 4096, trace.dig("pbt", "attempted")
      assert_equal trace.dig("pbt", "tested"), trace.dig("rspec", "example_count")
      assert_equal 0, trace.dig("rspec", "failure_count")
      assert_equal 0, trace.dig("rspec", "pending_count")
      assert_equal trace.fetch("observations").map { |row| row.fetch("result") },
                   trace.fetch("observations").map { |row| row.fetch("rspec") }
      assert_equal report.fetch("target_sha256"), trace.dig("rspec", "target_sha256")
      assert_equal trace.dig("pbt", "tested"), trace.fetch("observations").size
      assert_operator trace.fetch("observations").size, :>=, 1800
      File.write(target, File.read(target).sub("requested <= total", "requested < total"))
      _, _, status = Open3.capture3(*command, "changed", chdir: dir)
      refute status.success?
      changed = JSON.parse(File.read(File.join(dir, "changed/report.json")))
      assert_equal "unknown", changed.fetch("target_commit")
      refute_equal report.fetch("target_sha256"), changed.fetch("target_sha256")
      assert_equal 3, changed.fetch("runs").size
      assert changed.fetch("runs").all? { |row| row.fetch("exit") != 0 }
      evidence = changed.fetch("pbt_rerun")
      assert_equal 1, evidence.fetch("exit")
      changed_dir = File.join(dir, "changed")
      review = JSON.parse(File.read(File.join(changed_dir, "review.json")))
      assert_equal ["manager_same_tenant_exact_balance"], review.fetch("differences")
      exact = review.fetch("controls").fetch("manager_same_tenant_exact_balance")
      assert_equal({ "allowed" => true }, exact.fetch("proposed"))
      assert_equal({ "allowed" => false }, exact.fetch("observed"))
      assert_equal 6, exact.dig("input", "requested")
      assert_includes exact.fetch("basis"), "exact balance boundary"
      assert_equal changed.fetch("target_sha256"), review.fetch("target_sha256")
      assert_equal evidence.dig("files", "minimum.json"), review.fetch("minimum_sha256")
      refute File.exist?(File.join(changed_dir, "neutral_policy.rb"))
      %w[pbt.json leave_spec.rb minimum.json].each do |file|
        assert_equal Digest::SHA256.file(File.join(changed_dir, file)).hexdigest, evidence.fetch("files").fetch(file)
      end
      minimum = JSON.parse(File.read(File.join(changed_dir, "minimum.json")))
      assert_equal changed.fetch("target_sha256"), minimum.fetch("target_sha256")
      assert_equal "postcondition:0", minimum.fetch("violation")
      assert_equal false, minimum.fetch("result")
      models = evidence.fetch("minimum_models")
      assert_equal evidence.dig("files", "minimum.json"), models.fetch("minimum_sha256")
      %w[lean quint].each do |name|
        row = models.fetch(name)
        assert_equal "disagree", row.fetch("comparison")
        assert_equal "allow", row.fetch("decision")
        assert_equal 0, row.fetch("exit")
        row.fetch("files").each do |path, sha|
          assert_equal sha, Digest::SHA256.file(File.join(changed_dir, path)).hexdigest
        end
      end
      assert_equal 1321, minimum.fetch("visited")
      assert_equal 671, minimum.fetch("tested")
      assert_equal 650, minimum.fetch("discarded")
      assert_equal true, minimum.fetch("reproduced")
      assert_equal({ "role" => "manager", "actor_tenant" => "tenant-a", "request_tenant" => "tenant-a",
                     "actor_id" => 1, "requester_id" => 2, "total" => 1, "used" => 0, "requested" => 1 },
                   minimum.fetch("args"))
      failures = JSON.parse(File.read(File.join(changed_dir, "pbt.json"))).fetch("failures")
      refute_empty failures
      failures.each do |failure|
        assert_equal changed.fetch("target_sha256"), failure.dig("replay", "target_sha256")
        args = failure.fetch("args")
        assert_equal args.fetch("total") - args.fetch("used"), args.fetch("requested")
      end
      FileUtils.cp(target, File.join(changed_dir, "neutral_policy.rb"))
      _, err, status = Open3.capture3(RbConfig.ruby, "leave_spec.rb", chdir: changed_dir)
      assert_equal 1, status.exitstatus
      assert_includes err, "counterexample 1"
      FileUtils.cp(TARGET, File.join(changed_dir, "neutral_policy.rb"))
      _, _, status = Open3.capture3(RbConfig.ruby, "leave_spec.rb", chdir: changed_dir)
      assert_equal 2, status.exitstatus
      _, err, status = Open3.capture3(RbConfig.ruby, "leave_spec.rb", "--verify-fix", chdir: changed_dir)
      assert status.success?, err
      assert_includes File.read(File.join(dir, "changed/normal.log")), "exact_is_allowed"
    end
  end

  def test_review_exposes_changed_effect_order_exceptions_and_argument_positions
    require_relative "../lib/rails_formal/leave_review"
    Dir.mktmpdir do |dir|
      %w[REQUIREMENTS.md independent_expectation.json policy_probe.rb].each do |file|
        FileUtils.cp(File.join(File.dirname(TARGET), file), dir)
      end
      source = File.read(TARGET).sub('"request_read", "employee_read"', '"employee_read", "request_read"')
                               .sub("actor: actor_id, request: request_id", "actor: request_id, request: actor_id")
                               .sub('raise ArgumentError, "requested must be positive"', "return false")
      File.binwrite(File.join(dir, "neutral_policy.rb"), source)
      report = { approval: "pending", target_commit: "unknown", target_sha256: Digest::SHA256.hexdigest(source) }
      review = RailsFormal::LeaveReview.collect(dir, report)
      assert_equal %w[nonpositive_requested_raises effects_approved effects_rejected converter], review.fetch("differences")
      assert_equal "ArgumentError", review.dig("controls", "nonpositive_requested_raises", "proposed", "error_class")
      assert_equal false, review.dig("controls", "nonpositive_requested_raises", "observed", "allowed")
      assert_equal "employee_read", review.dig("controls", "effects_approved", "observed", 0)
      assert_equal 7, review.dig("controls", "converter", "observed", "actor")
      refute review.fetch("normative_approved")
      FileUtils.cp(TARGET, dir)
      drift = RailsFormal::LeaveReview.collect(dir, report)
      assert_equal "incomplete", drift.fetch("status")
      refute drift.key?("differences")
    end
  end

  def test_minimum_is_replayed_against_actual_model_bytes
    require_relative "../lib/rails_formal/leave_model_replay"
    args = { "role" => "manager", "actor_tenant" => "a", "request_tenant" => "a",
             "actor_id" => 2, "requester_id" => 1, "total" => 1, "used" => 0, "requested" => 1 }
    witness = JSON.generate("args" => args, "result" => true)
    Dir.mktmpdir do |dir|
      model = File.read(File.join(File.dirname(TARGET), "leave_policy.qnt"))
      File.write(File.join(dir, "leave_policy.qnt"), model.sub("requested <= total", "requested < total"))
      File.write(File.join(dir, "NeutralPolicy.lean"), "def invalid : Nat := false")
      result = RailsFormal::LeaveModelReplay.observe(dir, dir, witness)
      assert_equal "deny", result.dig("quint", "decision")
      assert_equal "disagree", result.dig("quint", "comparison")
      assert_equal "execution_error", result.dig("lean", "comparison")
      refute result.fetch("lean").key?("decision")
    end
  end

  def test_missing_quint_does_not_suppress_the_lean_observation
    require_relative "../lib/rails_formal/leave_model_replay"
    fixture = File.dirname(TARGET)
    controls = JSON.parse(File.read(File.join(fixture, "independent_expectation.json")))
    args = controls.fetch("expectation").fetch("policy_cases").fetch("manager_same_tenant_exact_balance").fetch("call")
    witness = JSON.generate("args" => args, "result" => true)
    previous = ENV["QUINT_BIN"]
    Dir.mktmpdir do |dir|
      ENV["QUINT_BIN"] = File.join(dir, "no-quint")
      result = RailsFormal::LeaveModelReplay.observe(fixture, dir, witness)
      assert_equal "incomplete", result.dig("quint", "comparison")
      refute result.fetch("quint").key?("decision")
      assert_equal "allow", result.dig("lean", "decision")
      assert_equal "agree", result.dig("lean", "comparison")
    end
  ensure
    ENV["QUINT_BIN"] = previous
  end

  def test_sequence_dependent_failure_is_not_an_isolated_minimum
    require_relative "../lib/rails_formal/leave_replay"
    require_relative "../lib/rails_formal/verification_portfolio"
    fixture = File.dirname(TARGET)
    contract = JSON.parse(File.read(File.join(fixture, "pbt_contract.json")))
    Dir.mktmpdir do |dir|
      FileUtils.cp(File.join(fixture, "find_minimum.rb"), dir)
      source = File.read(TARGET).sub("return false unless role", <<~RUBY.chomp)
        @calls = (@calls || 0) + 1
        return true if @calls == 2
        return false unless role
      RUBY
      File.binwrite(File.join(dir, "neutral_policy.rb"), source)
      failure = { "violation" => "postcondition:0" }
      error = assert_raises(ArgumentError) do
        RailsFormal::LeaveReplay.minimum(dir, contract, failure, Digest::SHA256.hexdigest(source))
      end
      assert_includes error.message, "minimum replay incomplete"
      assert_includes error.message, "violation not reproduced"
    end
  end

  def test_missing_model_checker_is_not_a_policy_counterexample
    Dir.mktmpdir do |dir|
      env = { "QUINT_BIN" => File.join(dir, "missing-quint") }
      _, _, status = Open3.capture3(env, RbConfig.ruby, CLI, "replay-leave", "--allow-execution",
                                    TARGET, "partial", chdir: dir)
      assert_equal 1, status.exitstatus
      report = JSON.parse(File.read(File.join(dir, "partial/report.json")))
      assert_equal false, report.fetch("execution_complete")
      assert_equal 0, report.dig("pbt_rerun", "exit")
      assert_equal "passed", JSON.parse(File.read(File.join(dir, "partial/pbt.json"))).fetch("status")
      refute File.exist?(File.join(dir, "partial/leave_spec.rb"))
      refute File.exist?(File.join(dir, "partial/minimum.json"))
    end
  end

  def test_no_implicit_execution_or_overwrite
    Dir.mktmpdir do |dir|
      target = File.join(dir, "must_not_run.rb")
      File.write(target, 'File.write("executed", "yes")')
      [[target, "new"], ["--allow-execution", target, "."]].each do |args|
        _, _, status = Open3.capture3(RbConfig.ruby, CLI, "replay-leave", *args, chdir: dir)
        assert_equal 2, status.exitstatus
      end
      refute File.exist?(File.join(dir, "new"))
      refute File.exist?(File.join(dir, "executed"))
    end
  end
end
