# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require "json"
require "digest"

class Rf36EffectsCliTest < Minitest::Test
  CLI = ENV.fetch("RF36_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))
  ROOT = File.join(__dir__, "fixtures/rf36")

  def replay(source, code, env = {})
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir, "my policy.rb"), source)
      out, err, status = Open3.capture3(env, RbConfig.ruby, CLI, "replay-leave-effects",
                                       "--allow-execution", "my policy.rb", "results", chdir: dir)
      assert_equal code, status.exitstatus, err
      report = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
      assert_equal Digest::SHA256.hexdigest(source), report.fetch("target_sha256")
      assert_equal false, report.fetch("normative_approved")
      report
    end
  end

  def replay_service(source, exit_code, policy_source: nil)
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir, "service copy.rb"), source)
      policy = File.join(ROOT, "neutral_policy.rb")
      if policy_source
        policy = File.join(dir, "changed policy.rb")
        File.binwrite(policy, policy_source)
      end
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, "replay-leave-effects", "--allow-execution",
                                       "--service", "service copy.rb", policy, "out", chdir: dir)
      assert_equal exit_code, status.exitstatus, err
      report = JSON.parse(File.binread(File.expand_path(out.strip, dir)))
      assert_equal "matched", report.dig("runs", "ruby", "status")
      database = report.dig("runs", "database")
      assert_equal Digest::SHA256.hexdigest(source), database.fetch("service_sha256")
      database
    end
  end

  def test_cross_tenant_decision_reaches_the_database
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    policy = File.binread(File.join(ROOT, "neutral_policy.rb"))
    changed = policy.sub("return false unless actor_tenant == request_tenant", "# tenant check removed")
    refute_equal policy, changed
    db = replay_service(source, 1, policy_source: changed)
    assert_empty db.fetch("differences")
    assert_equal "mismatch", db.fetch("status")
    assert_equal ["other_tenant_manager_denied"], db.fetch("policy_differences")
    frame = db.dig("cases", "other_tenant_manager_denied")
    assert_equal({ "allowed" => true }, frame.fetch("decision"))
    assert_equal "transaction_commit", frame.fetch("events").last
    assert_equal [[17, 1]], frame.dig("durable", "audits")
  end

  def test_unexpected_argument_error_is_not_a_denial_even_if_database_is_unchanged
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    policy = File.binread(File.join(ROOT, "neutral_policy.rb"))
    changed = policy.sub("return false if actor_id == requester_id", "raise ArgumentError if actor_id == requester_id")
    db = replay_service(source, 1, policy_source: changed)
    assert_equal ["self_approval_denied"], db.fetch("policy_differences")
    frame = db.dig("cases", "self_approval_denied")
    assert_equal frame.fetch("before"), frame.fetch("durable")
    assert_equal({ "error_class" => "ArgumentError" }, frame.fetch("decision"))
    assert_equal({ "allowed" => false }, frame.fetch("expected"))
  end

  def test_denial_cannot_replace_an_invalid_input_exception
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    policy = File.binread(File.join(ROOT, "neutral_policy.rb"))
    changed = policy.sub('raise ArgumentError, "requested must be positive"', "return false")
    db = replay_service(source, 1, policy_source: changed)
    assert_equal ["nonpositive_requested_raises"], db.fetch("policy_differences")
    assert_equal "transaction_rollback", db.dig("cases", "nonpositive_requested_raises", "events").last
  end

  def test_live_database_effects_and_wrong_transaction
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    db = replay_service(source, 0)
    assert_equal "matched", db.fetch("status")
    assert_equal 13, db.fetch("cases").size
    frames = db.fetch("frames")
    assert_equal 8, frames.size
    %w[approved rejected].each do |branch|
      pairs = frames.filter_map do |name, frame|
        next unless name.start_with?(branch)

        assert_equal (branch == "approved" ? "transaction_commit" : "transaction_rollback"), frame.fetch("events").last
        frame.fetch_values("request_id", "employee_id")
      end
      assert_equal [[17, 42], [17, 43], [18, 42], [18, 43]], pairs.sort
    end
    assert_empty db.fetch("policy_differences")
    assert_equal [], db.dig("cases", "negative_used_raises", "events")
    assert_equal 0, db.dig("cases", "negative_used_raises", "changes")
    assert_equal [[17, 1]], db.dig("cases", "manager_same_tenant_exact_balance", "durable", "audits")
    assert_equal [[17, 1]], db.dig("frames", "approved", "durable", "audits")
    assert_equal [], db.dig("frames", "rejected", "durable", "audits")
    assert_equal 1, db.dig("frames", "rejected", "changes")
    wrong = replay_service(source.sub("raise ActiveRecord::Rollback unless approved", "nil"), 1)
    assert_equal %w[rejected rejected_other rejected_17_43 rejected_18_42], wrong.fetch("differences")
    assert_equal [[17, 0]], wrong.dig("frames", "rejected", "durable", "audits")
    assert_equal "transaction_commit", wrong.dig("observations", "rejected").last
  end

  def test_db_detects_same_order_wrong_data_and_silent_rollback_write
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    wrong = replay_service(source.sub("SET approved = 1", "SET approved = 0"), 1)
    assert_equal %w[approved approved_other approved_17_43 approved_18_42], wrong.fetch("differences")
    assert_equal "request_update", wrong.dig("observations", "approved", 2)
    extra = source.sub("if approved", "if true")
    wrong = replay_service(extra, 1)
    assert_equal %w[rejected rejected_other rejected_17_43 rejected_18_42], wrong.fetch("differences")
    assert_equal wrong.dig("frames", "rejected", "before"), wrong.dig("frames", "rejected", "durable")
    assert_equal 2, wrong.dig("frames", "rejected", "changes")
  end

  def test_deriving_employee_from_request_cannot_pass
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    %w[approved rejected].each do |branch|
      condition = branch == "approved" ? "approved" : "!approved"
      changed = source.sub("Integer(employee_id)", "(#{condition} ? Integer(request_id) + 25 : Integer(employee_id))")
      refute_equal source, changed
      db = replay_service(changed, 1)
      assert_equal "incomplete", db.fetch("status")
      assert_equal "unsupported statement: select * from employees where id = 42", db.fetch("error")
      frame = db.fetch("frames").fetch("#{branch}_17_43")
      assert_equal [17, 43], frame.fetch_values("request_id", "employee_id")
      assert_includes frame.fetch("statements"), "SELECT * FROM employees WHERE id = 42"
      other = db.fetch("frames").fetch("#{branch}_18_42")
      assert_equal [18, 42], other.fetch_values("request_id", "employee_id")
      assert_includes other.fetch("statements"), "SELECT * FROM employees WHERE id = 43"

      # Isolate the second pair so the first error cannot hide a skipped check.
      second = source.sub("Integer(employee_id)", "(#{condition} && request_id == 18 ? 43 : Integer(employee_id))")
      refute_equal source, second
      isolated = replay_service(second, 1)
      assert_equal "incomplete", isolated.fetch("status")
      assert_equal "unsupported statement: select * from employees where id = 43", isolated.fetch("error")
    end
  end

  def test_ignoring_the_request_argument_cannot_pass
    source = File.binread(File.join(ROOT, "leave_service.rb")).gsub("Integer(request_id)", "17")
    db = replay_service(source, 1)
    assert_equal "incomplete", db.fetch("status")
    assert_includes db.fetch("error"), "unsupported statement"
    assert_equal [[17, 1]], db.dig("frames", "approved_other", "durable", "audits")
  end

  def test_extra_unclassified_sql_prevents_a_match
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    changed = source.sub("connection.transaction do", "connection.transaction do\n      connection.select_value('SELECT 1')")
    db = replay_service(changed, 1)
    assert_equal "incomplete", db.fetch("status")
    assert_includes db.fetch("error"), "unsupported statement"
    assert_includes db.dig("frames", "approved", "statements"), "SELECT 1"
  end

  def test_models_detect_a_changed_order_independently
    Dir.mktmpdir do |dir|
      lean = File.binread(File.join(ROOT, "LeaveEffects.lean"))
      changed = lean.sub('writes ++ ["audit_insert", finish]', '["audit_insert"] ++ writes ++ [finish]')
      refute_equal lean, changed
      File.binwrite(File.join(dir, "Changed.lean"), changed)
      out, err, status = Open3.capture3(ENV.fetch("LEAN_BIN", "lean"), "Changed.lean", chdir: dir)
      refute status.success?
      assert_includes out + err, "rfl"

      quint = File.binread(File.join(ROOT, "leave_effects.qnt"))
      changed = quint.sub('append("request_update").append("audit_insert")',
                          'append("audit_insert").append("request_update")')
      refute_equal quint, changed
      File.binwrite(File.join(dir, "leave_effects.qnt"), changed)
      _, err, status = Open3.capture3(ENV.fetch("QUINT_BIN", "quint"), "run", "leave_effects.qnt",
                                     "--backend=typescript", "--seed=36", "--max-samples=1", "--max-steps=1",
                                     "--out-itf", "changed-{seq}.itf.json", chdir: dir)
      assert status.success?, err
      trace = JSON.parse(File.binread(Dir.glob(File.join(dir, "changed-*.itf.json")).fetch(0)))
      approved, rejected = trace.dig("states", 0, "outcomes")
      expected = JSON.parse(File.binread(File.join(ROOT, "independent_expectation.json"))).dig("expectation", "effects")
      refute_equal expected.fetch("approved"), approved
      assert_equal expected.fetch("approved").sort, approved.sort
      assert_equal expected.fetch("rejected"), rejected
    end
  end

  def test_requires_opt_in_and_fresh_directory
    Dir.mktmpdir do |dir|
      target = File.join(ROOT, "neutral_policy.rb")
      [[target, "out"], ["--allow-execution", target, "."], ["--allow-execution", target, "absent/out"]].each do |args|
        _, _, status = Open3.capture3(RbConfig.ruby, CLI, "replay-leave-effects", *args, chdir: dir)
        assert_equal 2, status.exitstatus
        assert_empty Dir.children(dir)
      end
    end
  end

  def test_full_boolean_domain_and_wrong_order
    source = File.binread(File.join(ROOT, "neutral_policy.rb"))
    expected = JSON.parse(File.binread(File.join(ROOT, "independent_expectation.json"))).dig("expectation", "effects")
    report = replay(source, 0)
    assert_equal "matched", report.fetch("status")
    %w[ruby lean quint].each do |name|
      assert_equal expected, report.dig("runs", name, "observations")
      assert_equal 0, report.dig("runs", name, "exit")
    end
    changed = source.sub('effects << "audit_insert"', 'effects.insert(2, "audit_insert")')
    refute_equal source, changed
    report = replay(changed, 1)
    assert_equal "mismatch", report.fetch("status")
    assert_equal ["approved"], report.dig("runs", "ruby", "differences")
    assert_equal expected.fetch("approved").sort, report.dig("runs", "ruby", "observations", "approved").sort
    assert_equal expected, report.dig("runs", "quint", "observations")
    assert_equal expected, report.dig("runs", "lean", "observations")
  end

  def test_missing_model_preserves_an_observed_mismatch
    source = File.binread(File.join(ROOT, "neutral_policy.rb")).sub("transaction_rollback", "transaction_commit")
    report = replay(source, 1, "LEAN_BIN" => File.join(ROOT, "missing-lean"))
    assert_equal "incomplete", report.fetch("status")
    assert_equal ["lean"], report.fetch("incomplete")
    assert_equal ["ruby"], report.fetch("mismatched")
    assert_equal ["rejected"], report.dig("runs", "ruby", "differences")
  end

  def test_missing_model_and_non_string_effects_are_incomplete
    source = File.binread(File.join(ROOT, "neutral_policy.rb")).sub('effects << "audit_insert"', 'effects << :audit_insert')
    report = replay(source, 1, "QUINT_BIN" => File.join(ROOT, "missing-quint"))
    assert_equal "incomplete", report.fetch("status")
    assert_equal "incomplete", report.dig("runs", "ruby", "status")
    assert_equal "incomplete", report.dig("runs", "quint", "status")
    assert_equal "matched", report.dig("runs", "lean", "status")
  end
end
