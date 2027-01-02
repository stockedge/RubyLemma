# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require "json"
require "digest"
require_relative "../lib/rails_formal/leave_database_effects"

class Rf36EffectsCliTest < Minitest::Test
  CLI = ENV.fetch("RF36_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))
  ROOT = File.join(__dir__, "fixtures/rf36")
  DATABASE_EXPECTATION_SHA256 = "e6a2b5551aee8b4855587ee6cc96c30d722f31ecbabb76b5e6ff16d321a7fde0".freeze

  def test_independent_database_oracle_is_digest_bound_and_rejects_duplicate_or_mistyped_rows
    path = File.join(ROOT, "database_expectation.json")
    bytes = File.binread(path)
    assert_equal DATABASE_EXPECTATION_SHA256, Digest::SHA256.hexdigest(bytes)
    oracle = RailsFormal::LeaveDatabaseEffects.load_database_expectation(path)
    assert_equal 8, oracle.fetch("cases").size

    duplicate_key = '{"kind":"one","kind":"two"}'
    error = assert_raises(JSON::ParserError) do
      JSON.parse(duplicate_key, allow_duplicate_key: false)
    end
    assert_match(/duplicate key/, error.message)

    bad_snapshot = Marshal.load(Marshal.dump(oracle.fetch("initial_snapshot")))
    bad_snapshot.fetch("requests").first[0] = 17.0
    refute RailsFormal::LeaveDatabaseEffects.valid_snapshot?(bad_snapshot)

    Dir.mktmpdir do |dir|
      changed_path = File.join(dir, "changed-database-expectation.json")
      changed = bytes.sub('"durable": {"requests": [[17, 1], [18, 0]]',
                          '"durable": {"requests": [[17, 0], [18, 0]]')
      refute_equal bytes, changed
      File.binwrite(changed_path, changed)
      error = assert_raises(RuntimeError) do
        RailsFormal::LeaveDatabaseEffects.load_database_expectation(changed_path)
      end
      assert_match(/digest mismatch/, error.message)
    end
  end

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

  def test_changed_policy_and_removed_service_invalidate_matching_snapshots
    Dir.mktmpdir do |dir|
      policy = File.join(dir, "policy.rb")
      service = File.join(dir, "service.rb")
      File.binwrite(policy, File.binread(File.join(ROOT, "neutral_policy.rb")))
      # The probe loads a snapshot. Simulate edits to the caller's files at that point.
      source = File.binread(File.join(ROOT, "leave_service.rb"))
      source << "\nFile.binwrite(#{policy.dump}, 'raise :changed')\nFile.delete(#{service.dump})\n"
      File.binwrite(service, source)
      _, err, status = Open3.capture3(RbConfig.ruby, CLI, "replay-leave-effects", "--allow-execution",
                                      "--service", service, policy, "out", chdir: dir)
      assert_equal "raise :changed", File.binread(policy)
      refute File.exist?(service)
      report = JSON.parse(File.binread(File.join(dir, "out/report.json")))
      assert_equal ["matched"], report.fetch("runs").values.map { |row| row.fetch("status") }.uniq
      assert_equal 1, status.exitstatus, err
      assert_equal "incomplete", report.fetch("status")
      assert_equal %w[policy service], report.fetch("changed_inputs")
      assert_equal false, report.fetch("normative_approved")
    end
  end

  def test_cross_tenant_decision_reaches_the_database
    source = File.binread(File.join(ROOT, "leave_service.rb"))
    policy = File.binread(File.join(ROOT, "neutral_policy.rb"))
    changed = policy.sub("return false unless actor_tenant == request_tenant", "# tenant check removed")
    refute_equal policy, changed
    db = replay_service(source, 1, policy_source: changed)
    assert_equal "mismatch", db.fetch("status"), db.slice("error", "exit", "log_sha256").inspect
    assert_empty db.fetch("differences")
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
    oracle = RailsFormal::LeaveDatabaseEffects.load_database_expectation
    expected_events = JSON.parse(File.binread(File.join(ROOT, "independent_expectation.json")))
      .dig("expectation", "effects")
    oracle.fetch("cases").each do |case_expectation|
      frame = frames.fetch(case_expectation.fetch("frame"))
      assert RailsFormal::LeaveDatabaseEffects.matches_frame?(frame, case_expectation, expected_events),
             case_expectation.fetch("frame")
    end

    actual = frames.fetch("approved")
    assert_equal DATABASE_EXPECTATION_SHA256, db.fetch("database_expectation_sha256")
    approved_expectation = oracle.fetch("cases").find { |entry| entry.fetch("frame") == "approved" }
    wrong_id = Marshal.load(Marshal.dump(actual))
    wrong_id["employee_id"] = 43
    refute RailsFormal::LeaveDatabaseEffects.matches_frame?(wrong_id, approved_expectation, expected_events),
           "wrong employee ID must fail the independent case binding"
    noninteger_id = Marshal.load(Marshal.dump(actual))
    noninteger_id["employee_id"] = 42.0
    refute RailsFormal::LeaveDatabaseEffects.matches_frame?(noninteger_id, approved_expectation, expected_events),
           "a numerically equal floating-point ID must fail the exact integer binding"

    changed_oracle = Marshal.load(Marshal.dump(approved_expectation))
    changed_oracle.fetch("durable").fetch("requests").first[1] = 0
    refute RailsFormal::LeaveDatabaseEffects.matches_frame?(actual, changed_oracle, expected_events),
           "changed expected snapshot must fail against the observed database rows"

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
