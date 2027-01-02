# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require "fileutils"
require "digest"
require "json"

class Rf36RuleReviewTest < Minitest::Test
  CLI = ENV.fetch("RF36_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))
  FIXTURE = File.join(__dir__, "fixtures/rf36")
  POLICY = "app/policies/leave_policy.rb"
  SERVICE = "app/services/leave_service.rb"

  def check_spec(dir, name, policy, witness)
    artifact = witness.fetch("regression")
    assert_equal "not_run", artifact.fetch("execution")
    spec = File.join(dir, name, artifact.fetch("path"))
    assert_equal Digest::SHA256.file(spec).hexdigest, artifact.fetch("sha256")
    original = File.join(FIXTURE, "neutral_policy.rb")
    [[policy, 1], [original, 0]].each do |target, failures|
      stdout, stderr, code = Open3.capture3({ "RF36_POLICY" => target }, RbConfig.ruby, "-S", "rspec",
                                           spec, "--format", "json", "--order", "rand", chdir: dir)
      assert_equal failures, code.exitstatus, stderr
      result = JSON.parse(stdout)
      assert_equal 3, result.dig("summary", "example_count")
      assert_equal 0, result.dig("summary", "pending_count")
      assert_equal failures, result.dig("summary", "failure_count")
      next if failures.zero?

      failure = result.fetch("examples").find { |example| example["status"] == "failed" }
      assert_equal "RSpec::Expectations::ExpectationNotMetError", failure.dig("exception", "class")
      assert_includes failure.fetch("description"), witness.fetch("case_id")
    end
  end

  def test_regression_rejects_changed_inputs_and_omits_database_only_mismatch
    require_relative "../lib/rails_formal/leave_regression"
    path = File.join(FIXTURE, "independent_expectation.json")
    digest = Digest::SHA256.file(path).hexdigest
    id = "other_tenant_manager_denied"
    control = JSON.parse(File.binread(path)).dig("expectation", "policy_cases", id)
    witness = { status: "reproduced", case_ids: [id], calls: [control.fetch("call")],
                expected: control.fetch("expected"), observed: { "decision" => control.fetch("expected") } }
    Dir.mktmpdir do |dir|
      generate = -> { RailsFormal::LeaveRegression.write(witness, path, digest, dir) }
      generate.call
      assert_nil RailsFormal::LeaveRegression.write_effects({ "status" => "incomplete" }, digest, dir)
      assert_empty Dir.children(dir)
      witness[:observed] = { "decision" => { "allowed" => true } }
      assert_raises(ArgumentError) do
        RailsFormal::LeaveRegression.write(witness.merge(calls: []), path, digest, dir)
      end
      generate.call
      spec = File.join(dir, witness.dig(:regression, :path))
      original = File.binread(spec)
      changed = original.sub("tenant-a", "tenant-other")
      refute_equal original, changed
      File.binwrite(spec, changed)
      out, code = Open3.capture2e(RbConfig.ruby, "-S", "rspec", spec, chdir: dir)
      refute code.success?
      assert_includes out, "changed RF36 examples"
    end
  end

  def test_ordered_effects_regression_is_independent_of_decision_and_sql
    Dir.mktmpdir do |dir|
      app = File.join(dir, "consumer")
      policy = File.join(app, POLICY)
      service = File.join(app, SERVICE)
      [policy, service].each { |path| FileUtils.mkdir_p(File.dirname(path)) }
      FileUtils.cp(File.join(FIXTURE, "leave_service.rb"), service)
      source = File.binread(File.join(FIXTURE, "neutral_policy.rb"))
      changed = source.sub('"request_read", "employee_read"', '"employee_read", "request_read"')
      refute_equal source, changed
      File.binwrite(policy, changed)
      out, err, code = Open3.capture3(RbConfig.ruby, CLI, "replay-leave-rules", "--allow-execution",
                                      app, POLICY, SERVICE, "results", chdir: dir)
      assert_equal 1, code.exitstatus, err
      review = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
      assert_equal ["ruby"], review.fetch("mismatched")
      assert_empty review.fetch("incomplete")
      refute review.key?("database_regression")
      assert_equal "not_applicable", review.dig("counterexample", "status")
      artifact = review.fetch("effects_regression")
      assert_equal "not_run", artifact.fetch("execution")
      assert_equal %w[approved rejected], artifact.fetch("differences")
      spec = File.join(dir, "results", artifact.fetch("path"))
      assert_equal Digest::SHA256.file(spec).hexdigest, artifact.fetch("sha256")
      lib = File.expand_path("../lib", File.dirname(CLI))
      run = lambda do |bytes, failures|
        File.binwrite(policy, bytes)
        text, errors, status = Open3.capture3({ "RF36_POLICY" => policy }, RbConfig.ruby, "-I", lib,
                                              "-S", "rspec", spec, "--format", "json", chdir: dir)
        assert_equal failures, status.exitstatus, errors
        result = JSON.parse(text)
        assert_equal 1, result.dig("summary", "example_count")
        assert_equal 0, result.dig("summary", "pending_count")
        assert_equal failures, result.dig("summary", "failure_count")
        result.dig("examples", 0, "exception", "message")
      end
      assert_includes run.call(changed, 1), "employee_read"
      assert_includes run.call(source.sub("transaction_rollback", "transaction_commit"), 1), "rejected"
      assert_includes run.call(source.sub("effects = [", "raise; effects = ["), 1), "incomplete"
      run.call(source, 0)
      File.binwrite(spec, File.binread(spec).sub(artifact.fetch("probe_sha256"), "0" * 64))
      assert_includes run.call(source, 1), "0" * 64
    end
  end

  def test_crossed_id_only_failure_replays_one_transaction
    Dir.mktmpdir do |dir|
      app = File.join(dir, "consumer")
      policy = File.join(app, POLICY)
      service = File.join(app, SERVICE)
      [policy, service].each { |path| FileUtils.mkdir_p(File.dirname(path)) }
      FileUtils.cp(File.join(FIXTURE, "neutral_policy.rb"), policy)
      source = File.binread(File.join(FIXTURE, "leave_service.rb"))
      mutant = source.sub("SET approved = 1", 'SET approved = #{employee_id == 43 && request_id == 17 ? 0 : 1}')
      refute_equal source, mutant
      File.binwrite(service, mutant)
      out, err, code = Open3.capture3(RbConfig.ruby, CLI, "replay-leave-rules", "--allow-execution",
                                      app, POLICY, SERVICE, "results", chdir: dir)
      assert_equal 1, code.exitstatus, err
      review = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
      assert_equal "mismatch", review.fetch("execution")
      assert_empty review.dig("database", "policy_differences")
      assert_equal ["approved_17_43"], review.dig("database", "differences")
      witness = review.fetch("database_counterexample")
      assert_equal "reproduced", witness.fetch("status")
      assert_equal [true, 17, 43], witness.fetch("input")
      assert_equal [[17, 0], [18, 0]], witness.dig("observed", "durable", "requests")
      log = File.join(dir, "results", witness.fetch("log"))
      assert_equal Digest::SHA256.file(log).hexdigest, witness.fetch("log_sha256")
      assert_equal ["approved_17_43"], JSON.parse(File.binread(log).lines.first).fetch("frames").keys
      assert_equal "Rf36NeutralPolicy.ordered_effects", review.fetch("theorem")
      require_relative "../lib/rails_formal/defect_registry"
      draft = File.join(dir, "results", "defect-candidate.json")
      entry = JSON.parse(File.binread(draft)).fetch("defects").fetch(0)
      evidence = File.join(dir, "results", "rule-evidence.json")
      assert_equal "rule-evidence.json", entry.dig("artifact", "path")
      assert_equal Digest::SHA256.file(evidence).hexdigest, entry.dig("artifact", "sha256")
      assert_equal "Rf36LeaveService.call", entry.fetch("target_property")
      checked = RailsFormal::DefectRegistry.verify(root: File.dirname(draft), registry_path: draft, execute: true)
      assert_equal 1, checked.dig("counts", "unverified")
      assert_equal 0, checked.dig("counts", "verified")
      assert_equal "not_run", checked.fetch("replay_execution")
      File.open(evidence, "ab") { |file| file.write(" ") }
      assert_raises(RailsFormal::DefectRegistry::InvalidRegistry) do
        RailsFormal::DefectRegistry.verify(root: File.dirname(draft), registry_path: draft)
      end

      # The single isolated transaction must not inherit earlier service calls.
      history = mutant.sub("connection.transaction do", "@seen = (@seen || 0) + 1\n    connection.transaction do")
                      .sub("employee_id == 43", "@seen > 1 && employee_id == 43")
      File.binwrite(service, history)
      out, err, code = Open3.capture3(RbConfig.ruby, CLI, "replay-leave-rules", "--allow-execution",
                                      app, POLICY, SERVICE, "history", chdir: dir)
      assert_equal 1, code.exitstatus, err
      review = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
      assert_equal "mismatch", review.fetch("execution")
      assert_equal ["approved_17_43"], review.dig("database", "differences")
      assert_equal "not_reproduced", review.dig("database_counterexample", "status")
      refute File.exist?(File.join(dir, "history", "defect-candidate.json"))
      assert_equal [[17, 1], [18, 0]], review.dig("database_counterexample", "observed", "durable", "requests")
    end
  end

  def test_database_regression_replays_wrong_data_and_rollback
    Dir.mktmpdir do |dir|
      app = File.join(dir, "consumer")
      policy = File.join(app, POLICY)
      service = File.join(app, SERVICE)
      [policy, service].each { |path| FileUtils.mkdir_p(File.dirname(path)) }
      FileUtils.cp(File.join(FIXTURE, "neutral_policy.rb"), policy)
      source = File.binread(File.join(FIXTURE, "leave_service.rb"))
      File.binwrite(service, source.sub("SET approved = 1", "SET approved = 0"))
      out, err, code = Open3.capture3(RbConfig.ruby, CLI, "replay-leave-rules", "--allow-execution",
                                      app, POLICY, SERVICE, "results", chdir: dir)
      assert_equal 1, code.exitstatus, err
      review = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
      assert_equal "mismatch", review.fetch("execution")
      refute review.fetch("counterexample").key?("regression")
      artifact = review.fetch("database_regression")
      assert_equal "not_run", artifact.fetch("execution")
      spec = File.join(dir, "results", artifact.fetch("path"))
      assert_equal Digest::SHA256.file(spec).hexdigest, artifact.fetch("sha256")
      lib = File.expand_path("../lib", File.dirname(CLI))
      run = lambda do |failures|
        env = { "RF36_POLICY" => policy, "RF36_SERVICE" => service }
        text, errors, status = Open3.capture3(env, RbConfig.ruby, "-I", lib, "-S", "rspec",
                                             spec, "--format", "json", chdir: dir)
        assert_equal failures, status.exitstatus, errors
        result = JSON.parse(text)
        assert_equal 1, result.dig("summary", "example_count")
        assert_equal 0, result.dig("summary", "pending_count")
        assert_equal failures, result.dig("summary", "failure_count")
        result.dig("examples", 0, "exception", "message")
      end
      assert_includes run.call(1), "approved_17_43"
      File.binwrite(service, source.sub("raise ActiveRecord::Rollback unless approved", "nil"))
      assert_includes run.call(1), "rejected_18_42"
      extra = source.sub("connection.transaction do", "connection.transaction do\n      connection.select_value('SELECT 1')")
      File.binwrite(service, extra)
      assert_includes run.call(1), "unsupported statement"
      File.binwrite(service, source)
      run.call(0)
      File.binwrite(spec, File.binread(spec).sub(artifact.fetch("expectation_sha256"), "0" * 64))
      assert_includes run.call(1), "0" * 64
    end
  end

  def test_reviewed_risks_are_bound_before_leave_execution
    Dir.mktmpdir do |dir|
      root = File.join(dir, "app")
      { POLICY => "neutral_policy.rb", SERVICE => "leave_service.rb" }.each do |path, fixture|
        FileUtils.mkdir_p(File.dirname(File.join(root, path)))
        FileUtils.cp(File.join(FIXTURE, fixture), File.join(root, path))
      end
      invoke = ->(*args) { Open3.capture3(RbConfig.ruby, CLI, *args, chdir: dir) }
      out, err, code = invoke.call("inspect-rules", root)
      assert_equal 1, code.exitstatus, err
      registry = JSON.parse(out).fetch("rule_risks")
      registry.fetch("properties").each do |property|
        property.fetch("risks")["dependency_boundary"] = "high"
        property["risk_reason"] = "External ledger"
        property["risk_assumptions"] = ["Separate transaction"]
        property["methods"] = { "contract_test" => "passed" }
      end
      baseline = File.join(dir, "reviewed.json")
      File.binwrite(baseline, JSON.generate(registry))
      digest = Digest::SHA256.file(baseline).hexdigest
      args = ["replay-leave-rules", "--allow-execution", root, POLICY, SERVICE]
      options = ["--risk-baseline", baseline, digest]
      assert_equal 2, invoke.call("replay-leave-rules", root, POLICY, SERVICE, "denied", *options).last.exitstatus
      refute File.exist?(File.join(dir, "denied"))
      assert_equal 2, invoke.call(*args, "--risk-baseline").last.exitstatus
      refute File.exist?(File.join(dir, "--risk-baseline"))
      assert_equal 2, invoke.call(*args, "typo", "--risk-baselin", baseline, digest).last.exitstatus
      assert_equal 2, invoke.call(*args, "wrong", "--risk-baseline", baseline, "0" * 64).last.exitstatus
      refute File.exist?(File.join(dir, "wrong"))
      out, err, code = invoke.call(*args, "review", *options)
      assert_equal 1, code.exitstatus, err
      evidence = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
      assert_equal digest, evidence.fetch("risk_baseline_sha256")
      assert_equal "matched", evidence.fetch("execution")
      assert_equal "needs_review", evidence.fetch("status")
      refute evidence.fetch("normative_approved")
      assert_equal 3, evidence.fetch("rules").size
      evidence.fetch("rules").each do |rule|
        advice = rule.fetch("supplemental_review").fetch("recommendations")
        assert_includes advice.dig("fuzzing", "triggers"), "dependency_boundary"
        assert_equal "not_run", advice.dig("fuzzing", "execution")
        assert_equal "External ledger", rule.fetch("risk_reason")
        assert_equal ["Separate transaction"], rule.fetch("risk_assumptions")
        assert_includes rule.fetch("required_methods"), "contract_test"
        assert_equal "not_run", rule.fetch("methods").fetch("contract_test")
      end

      marker = File.join(dir, "executed")
      File.open(File.join(root, POLICY), "a") { |f| f.puts "", "File.write(#{marker.dump}, 'ran')" }
      _, err, code = invoke.call(*args, "stale", *options)
      assert_equal 2, code.exitstatus
      assert_includes err, "risk baseline inputs changed"
      refute File.exist?(marker)
      refute File.exist?(File.join(dir, "stale"))
    end
  end

  def test_explicit_rule_replay_and_dirty_tenant_mutation
    Dir.mktmpdir do |dir|
      root = File.join(dir, "app under review")
      { POLICY => "neutral_policy.rb", SERVICE => "leave_service.rb" }.each do |path, fixture|
        FileUtils.mkdir_p(File.dirname(File.join(root, path)))
        FileUtils.cp(File.join(FIXTURE, fixture), File.join(root, path))
      end
      git = lambda do |*args|
        out, err, code = Open3.capture3("git", "-c", "core.autocrlf=false", *args, chdir: root)
        assert code.success?, err
        out.strip
      end
      git.call("init", "-q")
      git.call("add", "app")
      git.call("-c", "user.name=Fixture", "-c", "user.email=test@example.invalid", "commit", "--no-gpg-sign", "-qm", "fixture")
      revision = git.call("rev-parse", "HEAD")
      invoke = lambda do |*args|
        Open3.capture3(RbConfig.ruby, CLI, "replay-leave-rules", *args, chdir: dir)
      end
      assert_equal 2, invoke.call(root, POLICY, SERVICE, "refused").last.exitstatus
      refute File.exist?(File.join(dir, "refused"))
      args = ["--allow-execution", root, POLICY, SERVICE]
      assert_equal 2, invoke.call(*args, File.join(root, "inside")).last.exitstatus
      assert_equal 2, invoke.call("--allow-execution", root, "../other.rb", SERVICE, "outside").last.exitstatus
      run = lambda do |name|
        out, err, code = invoke.call(*args, name)
        assert_equal 1, code.exitstatus, err
        review = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
        data = File.binread(File.join(dir, name, "report.json"))
        assert_equal Digest::SHA256.hexdigest(data), review.fetch("report_sha256")
        assert_equal false, review.fetch("normative_approved")
        assert_equal 3, review.fetch("rules").map { |row| row.fetch("id") }.uniq.size
        review.fetch("rules").each do |rule|
          assert_equal ["not_run"], rule.fetch("methods").values.uniq
          assert_equal Digest::SHA256.file(File.join(root, rule.dig("source", "path"))).hexdigest, rule.dig("source", "sha256")
        end
        review
      end
      original = run.call("original")
      advice = original.fetch("balance_review")
      assert_equal "inclusive", advice.fetch("recommendation")
      assert_equal "inclusive", advice.fetch("observed_match")
      assert_equal [5, 6, 7], advice.fetch("examples").map { |e| e.fetch("requested") }
      assert_equal Digest::SHA256.file(File.join(FIXTURE, "REQUIREMENTS.md")).hexdigest,
                   advice.fetch("requirements_sha256")
      require_relative "../lib/rails_formal/leave_review"
      report = File.binread(File.join(dir, "original", "report.json"))
      assert_equal advice, RailsFormal::LeaveReview.database_balance(FIXTURE, JSON.parse(report))
      [%w[target_sha256], %w[expectation_sha256], %w[runs database source_sha256],
       %w[runs database inputs_sha256], %w[runs database cases manager_same_tenant_exact_balance call],
       %w[runs database cases manager_same_tenant_exact_balance expected]].each do |keys|
        altered = JSON.parse(report)
        parent = keys[0...-1].reduce(altered) { |node, key| node.fetch(key) }
        parent[keys.last] = "changed"
        assert_equal "withhold", RailsFormal::LeaveReview.database_balance(FIXTURE, altered).fetch("recommendation"), keys.join(".")
      end
      refute original.key?("risk_baseline_sha256")
      assert_equal "matched", original.fetch("execution")
      assert_equal revision, original.fetch("source_commit")
      refute original.key?("database_regression")
      refute original.key?("effects_regression")
      assert_empty original.fetch("missing_observations")
      assert_equal "not_applicable", original.dig("counterexample", "status")
      assert_equal 13, original.dig("rules", 0, "observations", "database.cases", "count")
      assert_equal 2, original.dig("rules", 1, "observations", "lean.observations", "count")
      assert_equal 0, original.dig("runs", "quint", "exit")
      assert_equal "effects.itf.json", original.dig("runs", "quint", "trace")
      assert_equal "Rf36NeutralPolicy.ordered_effects", original.fetch("theorem")
      assert_equal 2, invoke.call(*args, "original").last.exitstatus
      path = File.join(root, POLICY)
      File.binwrite(path, File.binread(path).sub("return false unless actor_tenant == request_tenant", "# removed"))
      changed = run.call("changed")
      assert_equal "unknown", changed.fetch("source_commit")
      assert_equal revision, changed.dig("source_revisions", "service")
      assert_equal "mismatch", changed.fetch("execution")
      assert_equal ["other_tenant_manager_denied"], changed.dig("database", "policy_differences")
      refute_equal original.fetch("risk_inputs_sha256"), changed.fetch("risk_inputs_sha256")

      witness = changed.fetch("counterexample")
      assert_equal "reproduced", witness.fetch("status")
      assert_equal ["other_tenant_manager_denied"], witness.fetch("case_ids")
      assert_equal({ "allowed" => false }, witness.fetch("expected"))
      assert_equal({ "allowed" => true }, witness.dig("observed", "decision"))
      assert_equal [[17, 1]], witness.dig("observed", "durable", "audits")
      assert_equal [0], witness.fetch("attempts").map { |row| row.fetch("exit") }

      check_spec(dir, "changed", path, witness)

      strict = File.binread(File.join(FIXTURE, "neutral_policy.rb")).sub("requested <=", "requested <")
      File.binwrite(path, strict)
      boundary = run.call("strict")
      assert_equal "mismatch", boundary.fetch("execution")
      assert_equal "strict", boundary.dig("balance_review", "observed_match")
      assert_equal "inclusive", boundary.dig("balance_review", "recommendation")
      assert_equal "manager_same_tenant_exact_balance", boundary.dig("balance_review", "distinguishing_control")
      assert_equal boundary.dig("counterexample", "case_id"), boundary.dig("balance_review", "distinguishing_control")

      # Only the second call is wrong. Isolating it loses the failure.
      source = File.binread(File.join(FIXTURE, "neutral_policy.rb"))
      dependent = source.sub("return false unless role == \"manager\"", <<~RUBY)
        @calls = (@calls || 0) + 1
        return false if @calls == 2
        return false unless role == "manager"
      RUBY
      File.binwrite(path, dependent)
      replay = run.call("history")
      assert_equal "neither", replay.dig("balance_review", "observed_match")
      assert_equal "withhold", replay.dig("balance_review", "recommendation")
      assert_equal ["manager_same_tenant_within_balance"], replay.dig("balance_review", "unexplained_controls")
      history = replay.fetch("counterexample")
      assert_equal "reproduced", history.fetch("status")
      assert_equal %w[manager_same_tenant_exact_balance manager_same_tenant_within_balance], history.fetch("case_ids")
      assert_equal [false, true], history.fetch("attempts").map { |row| row.fetch("same_observation") }
      assert_equal [], history.dig("observed", "durable", "audits")
      assert_equal 2, history.fetch("calls").size
      history.fetch("attempts").each do |attempt|
        log = File.join(dir, "history", attempt.fetch("log"))
        assert_equal Digest::SHA256.file(log).hexdigest, attempt.fetch("log_sha256")
        assert_equal 0, attempt.fetch("exit")
      end

      check_spec(dir, "history", path, history)

      # A failed service launch must not obscure a separate Ruby mismatch.
      File.binwrite(path, File.binread(path).sub("transaction_rollback", "transaction_commit"))
      service = File.join(root, SERVICE)
      broken = File.binread(service).sub("connection.transaction do", <<~RUBY)
        raise "db probe interrupted" if approved
        connection.transaction do
      RUBY
      File.binwrite(service, broken)
      interrupted = run.call("interrupted")
      assert_equal "withhold", interrupted.dig("balance_review", "recommendation")
      assert_equal "incomplete", interrupted.fetch("execution")
      refute interrupted.key?("database_regression")
      assert_equal ["database"], interrupted.fetch("incomplete")
      assert_equal "incomplete", interrupted.dig("counterexample", "status")
      assert_empty interrupted.dig("counterexample", "attempts")
      refute File.exist?(File.join(dir, "interrupted", "leave_regression_spec.rb"))
      assert_equal ["ruby"], interrupted.fetch("mismatched")
      assert_equal ["rejected"], interrupted.dig("effects_regression", "differences")
      assert_equal "not_run", interrupted.dig("effects_regression", "execution")
      assert_equal ["rejected"], interrupted.dig("runs", "ruby", "differences")
      db = interrupted.fetch("runs").fetch("database")
      assert_equal "incomplete", db.fetch("status")
      refute_equal 0, db.fetch("exit")
      assert_match(/database execution failed/, db.fetch("error"))
      log = File.join(dir, "interrupted", db.fetch("log"))
      assert_equal Digest::SHA256.file(log).hexdigest, db.fetch("log_sha256")
      assert_includes File.binread(log), "db probe interrupted"
      assert_equal %w[database.cases database.frames], interrupted.fetch("missing_observations").sort
    end
  end
end
