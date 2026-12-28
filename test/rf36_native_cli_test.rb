# frozen_string_literal: true

require "json"
require "digest"
require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf36NativeCliTest < Minitest::Test
  CLI = ENV.fetch("RF36_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))

  def invoke(dir, *args, env: {})
    Open3.capture3(env, RbConfig.ruby, CLI, "replay-native-leave", *args, chdir: dir)
  end

  def test_execution_requires_opt_in_and_a_fresh_directory
    Dir.mktmpdir do |dir|
      _, err, status = invoke(dir, "output")
      assert_equal 2, status.exitstatus
      assert_includes err, "--allow-execution"
      refute File.exist?(File.join(dir, "output"))
      _, err, status = invoke(dir, "--allow-execution", ".")
      assert_equal 2, status.exitstatus
      assert_includes err, "new directory"
      assert_empty Dir.children(dir)
    end
  end

  def test_missing_compiler_never_publishes_observations
    Dir.mktmpdir do |dir|
      _, _, status = invoke(dir, "--allow-execution", "output", env: { "RUSTC" => File.join(dir, "missing") })
      assert_equal 1, status.exitstatus
      assert File.size?(File.join(dir, "output/native.log"))
      refute File.exist?(File.join(dir, "output/report.json"))
    end
  end

  def test_reordered_reference_calls_are_rejected
    require_relative "../lib/rails_formal/native_leave_replay"
    controls = JSON.parse(File.binread(File.join(__dir__, "fixtures/rf36/independent_expectation.json")))
    ids = %w[manager_same_tenant_exact_balance other_tenant_manager_denied]
    calls = controls.dig("expectation", "policy_cases").fetch_values(*ids).map { |row| row.fetch("call") }
    input = calls.map { |call| call.fetch_values(*RailsFormal::NativeLeaveReplay::FIELDS).join("\t") }.join("\n")
    reference = { "input_sha256" => Digest::SHA256.hexdigest(input), "decisions" => %w[allow deny] }
    assert_equal %w[allow deny], RailsFormal::NativeLeaveReplay.decisions_for(calls, reference)
    error = assert_raises(RuntimeError) { RailsFormal::NativeLeaveReplay.decisions_for(calls.reverse, reference) }
    assert_includes error.message, "sequence changed"
  end

  def test_target_load_failure_does_not_publish_a_comparison
    Dir.mktmpdir do |dir|
      target = File.join(dir, "broken.rb")
      File.write(target, "raise 'failed to load target'")
      out, err, status = invoke(dir, "--allow-execution", "--policy", target, "failed")
      assert_equal 1, status.exitstatus, err
      assert_empty out
      assert_includes File.read(File.join(dir, "failed/native.log")), "failed to load target"
      refute File.exist?(File.join(dir, "failed/report.json"))
    end
  end

  def test_missing_quint_cannot_confirm_an_isolated_minimum
    require_relative "../lib/rails_formal/native_leave_replay"
    fixture = File.join(__dir__, "fixtures/rf36")
    changed = File.binread(File.join(fixture, "neutral_policy.rb")).sub("requested <= total", "requested < total")
    previous = ENV["QUINT_BIN"]
    Dir.mktmpdir do |dir|
      ENV["QUINT_BIN"] = File.join(dir, "missing-quint")
      digest = Digest::SHA256.file(File.join(fixture, "reference.rs")).hexdigest
      result = RailsFormal::NativeLeaveReplay.minimum_replay(dir, changed, digest)
      assert_equal "incomplete", result.fetch("status")
      assert_includes result.fetch("error"), "quint"
      assert_equal "allow", result.fetch("rust")
      assert_equal [200, { "allowed" => false }], result.fetch("rails")
      assert_equal "allow", result.dig("pbt", :minimum_models, "lean", "decision")
    end
  ensure
    ENV["QUINT_BIN"] = previous
  end

  def test_isolated_rspec_observes_duplicate_calls_and_rejects_incomplete_runs
    require_relative "../lib/rails_formal/native_leave_replay"
    fixture = File.join(__dir__, "fixtures/rf36")
    original = File.binread(File.join(fixture, "neutral_policy.rb"))
    controls = JSON.parse(File.binread(File.join(fixture, "independent_expectation.json")))
    exact, denied = controls.dig("expectation", "policy_cases")
                            .fetch_values("manager_same_tenant_exact_balance", "other_tenant_manager_denied")
    calls = [exact, denied, exact].map { |c| c.fetch("call") }
    changed = original.sub("requested <= total", "requested < total")
    Dir.mktmpdir do |dir|
      run = lambda do |source|
        RailsFormal::LeaveRSpecReplay.run(dir, "batch", source, calls, %w[allow deny allow])
      end
      result = run.call(changed)
      assert_equal "mismatch", result.fetch("status")
      assert_equal [false, false, false], result.fetch("decisions")
      assert_equal [0, 2], result.fetch("failed_indices")
      assert_equal 1, result.fetch("exit")
      assert_equal Digest::SHA256.file(File.join(dir, "batch.log")).hexdigest, result.fetch("log_sha256")
      assert_equal "incomplete", run.call("exit 0").fetch("status")
      assert_equal "incomplete", run.call(original.sub("requested <= total - used", "nil")).fetch("status")
      assert_equal "incomplete", run.call(original.sub("requested <= total - used", "raise 'broken'")).fetch("status")
    end
  end

  def test_target_pbt_requires_a_complete_run_on_the_supplied_bytes
    require_relative "../lib/rails_formal/native_leave_replay"
    adapter = RailsFormal::NativeLeaveReplay
    source = File.binread(File.join(__dir__, "fixtures/rf36/neutral_policy.rb")) + "\n# external copy\n"
    Dir.mktmpdir do |dir|
      run = adapter.target_pbt(dir, source)
      expected = JSON.parse(File.binread(File.join(dir, "pbt.json")))
      assert_equal Digest::SHA256.hexdigest(source), expected.fetch("target_sha256")
      assert_equal "passed", adapter.pbt_status(dir, source, run, expected)
      rows = JSON.parse(File.binread(File.join(dir, "pbt-calls.json")))
      assert_equal expected.fetch("tested"), rows.size
      assert_operator rows.size, :>, rows.uniq.size
      assert_equal "matched", adapter.compare_calls(dir, run, rows).fetch("status")
      swapped = rows.dup
      i = rows.index { |row| row["call"] != rows.first["call"] }
      swapped[0], swapped[i] = swapped[i], swapped[0]
      drift = adapter.compare_calls(dir, run, swapped)
      assert_equal "incomplete", drift.fetch("status")
      assert_equal 0, drift.fetch("index")
      assert_equal "incomplete", adapter.compare_calls(dir, run, rows.drop(1)).fetch("status")
      flipped = rows.dup
      flipped[0] = rows.first.merge("result" => !rows.first.fetch("result"))
      mismatch = adapter.compare_calls(dir, run, flipped)
      assert_equal "mismatch", mismatch.fetch("status")
      assert_equal [0], mismatch.fetch("failed_indices")
      File.open(File.join(dir, "pbt-calls.json"), "ab") { |file| file.write(" ") }
      assert_equal "incomplete", adapter.compare_calls(dir, run, rows).fetch("status")
      assert_equal "incomplete", adapter.pbt_status(dir, source + " ", run, expected)
      assert_equal "incomplete", adapter.pbt_status(dir, source, run, expected.merge("tested" => 1))
      assert_equal "incomplete", adapter.pbt_status(dir, source, run, expected.merge("seed" => 37))
      File.open(File.join(dir, "pbt.json"), "ab") { |file| file.write(" ") }
      assert_equal "incomplete", adapter.pbt_status(dir, source, run, expected)
    end
    Dir.mktmpdir do |dir|
      run = adapter.target_pbt(dir, "exit 0")
      assert_equal "incomplete", adapter.pbt_status(dir, "exit 0", run, {})
    end
  end

  def test_supplied_policy_and_real_boundary_change
    original = File.binread(File.join(__dir__, "fixtures/rf36/neutral_policy.rb"))
    changed = original.sub("requested <= total - used", "requested < total - used")
    refute_equal original, changed
    Dir.mktmpdir do |dir|
      target = File.join(dir, "leave policy.rb")
      [original, changed].each_with_index do |source, index|
        File.binwrite(target, source)
        dest = "comparison-#{index}"
        out, err, status = invoke(dir, "--allow-execution", "--policy", target, dest)
        assert_equal index, status.exitstatus, err
        assert_equal File.join(dir, dest, "report.json"), File.expand_path(out.strip, dir)
        report = JSON.parse(File.binread(out.strip))
        external = report.fetch("external_policy")
        assert_equal Digest::SHA256.hexdigest(source), external.fetch("target_sha256")
        assert_equal source, File.binread(target)
        assert_equal 13 + report.dig("sampled", "decisions").length, external.fetch("responses").size
        assert_equal false, report.fetch("normative_approved")
        pbt = external.fetch("pbt")
        assert_equal index.zero? ? "passed" : "failed", pbt.fetch("status")
        assert_equal index, pbt.fetch("exit")
        ordered = pbt.fetch("ordered_calls")
        assert_equal index.zero? ? "matched" : "mismatch", ordered.fetch("status")
        assert_equal report.dig("trace", "observations").size, ordered.fetch("count")
        assert_equal external.dig("rspec", "failed_indices"), ordered.fetch("failed_indices")
        bytes = File.binread(File.join(dir, dest, "pbt.json"))
        assert_equal Digest::SHA256.hexdigest(bytes), pbt.dig("files", "pbt.json")
        assert_equal external.fetch("target_sha256"), JSON.parse(bytes).fetch("target_sha256")
        rspec = external.fetch("rspec")
        assert_equal external.fetch("target_sha256"), rspec.fetch("target_sha256")
        assert_equal report.dig("sampled", "decisions").length, rspec.fetch("example_count")
        assert_equal index, rspec.fetch("exit")
        assert_equal index.zero? ? "matched" : "mismatch", rspec.fetch("status")
        if index.zero?
          assert_empty external.fetch("differences")
          refute external.key?("minimum_replay")
        else
          witness = external.fetch("differences").first
          assert_equal "manager_same_tenant_exact_balance", witness.fetch("id")
          assert_equal "allow", witness.fetch("rust")
          assert_equal [200, { "allowed" => false }], witness.fetch("rails")
          replay = external.fetch("minimum_replay")
          assert_equal "reproduced", replay.fetch("status"), replay.inspect
          assert_equal "allow", replay.fetch("rust")
          assert_equal "mismatch", replay.dig("rspec", "status")
          assert_equal [0], replay.dig("rspec", "failed_indices")
          assert_equal [false], replay.dig("rspec", "decisions")
          assert_equal [200, { "allowed" => false }], replay.fetch("rails")
          minimum = File.binread(File.join(dir, dest, "minimum.json"))
          assert_equal Digest::SHA256.hexdigest(minimum), replay.fetch("minimum_sha256")
          assert_equal [1, 0, 1], JSON.parse(minimum).fetch("args").fetch_values("total", "used", "requested")
          assert_equal 1321, JSON.parse(minimum).fetch("visited")
          assert_equal 10, witness.dig("call", "used") + witness.dig("call", "requested")
          assert external.fetch("differences").any? { |d| d.fetch("id").start_with?("sample:") }
        end
      end
    end
  end

  def test_service_replay_needs_a_policy_and_accepts_the_normal_pair
    fixture = File.join(__dir__, "fixtures/rf36")
    service = File.join(fixture, "leave_service.rb")
    policy = File.join(fixture, "neutral_policy.rb")
    Dir.mktmpdir do |dir|
      _, _, usage = invoke(dir, "--allow-execution", "--service", service, "out")
      assert_equal 2, usage.exitstatus
      refute File.exist?(File.join(dir, "out"))
      out, err, status = invoke(dir, "--allow-execution", "--policy", policy, "--service", service, "out")
      assert_equal 0, status.exitstatus, err
      db = JSON.parse(File.binread(out.strip)).dig("external_policy", "database")
      assert_equal "matched", db.fetch("status")
      assert_equal "not_requested", db.fetch("minimum_status")
      assert_equal 13, db.fetch("cases").size
      assert_equal Digest::SHA256.file(service).hexdigest, db.fetch("service_sha256")
      assert_equal Digest::SHA256.file(policy).hexdigest, db.fetch("policy_sha256")
    end
  end

  def test_database_replays_minimum_outside_the_fixed_controls
    fixture = File.join(__dir__, "fixtures/rf36")
    service = File.join(fixture, "leave_service.rb")
    original = File.binread(File.join(fixture, "neutral_policy.rb"))
    changed = original.sub("requested <= total - used", "total >= 10 && requested <= total - used")
    refute_equal original, changed
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir, "changed.rb"), changed)
      out, err, status = invoke(dir, "--allow-execution", "--policy", "changed.rb", "--service", service, "out")
      assert_equal 1, status.exitstatus, err
      report = JSON.parse(File.binread(out.strip)).fetch("external_policy")
      db = report.fetch("database")
      assert_equal "mismatch", db.fetch("status")
      assert_equal ["minimum"], db.fetch("policy_differences")
      assert_equal 14, db.fetch("cases").size
      assert_equal report.dig("minimum_replay", "minimum_sha256"), db.fetch("minimum_sha256")
      frame = db.dig("cases", "minimum")
      assert_equal 0, frame.fetch("index")
      assert_equal [1, 0, 1], frame.fetch("call").fetch_values("total", "used", "requested")
      assert_equal({ "allowed" => true }, frame.fetch("expected"))
      assert_equal({ "allowed" => false }, frame.fetch("decision"))
      assert_equal "transaction_rollback", frame.fetch("events").last
      assert_equal frame.fetch("before"), frame.fetch("durable")
    end
  end

  def test_service_failure_prevents_a_clean_decision_pass
    fixture = File.join(__dir__, "fixtures/rf36")
    service = File.binread(File.join(fixture, "leave_service.rb"))
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir, "wrong.rb"), service.sub("raise ActiveRecord::Rollback unless approved", "nil"))
      out, err, status = invoke(dir, "--allow-execution", "--policy", File.join(fixture, "neutral_policy.rb"),
                                "--service", "wrong.rb", "out")
      assert_equal 1, status.exitstatus, err
      report = JSON.parse(File.binread(out.strip)).fetch("external_policy")
      assert_empty report.fetch("differences")
      assert_equal "passed", report.dig("pbt", "status")
      assert_equal "mismatch", report.dig("database", "status")
      assert_equal 13, report.dig("database", "cases").size
      assert_equal [[17, 0]], report.dig("database", "cases", "other_tenant_manager_denied", "durable", "audits")
    end
  end

  def test_external_replay
    Dir.mktmpdir do |dir|
      out, err, status = invoke(dir, "--allow-execution", "native results")
      assert status.success?, err
      path = File.join(dir, "native results/report.json")
      assert_equal path, File.expand_path(out.strip, dir)
      report = JSON.parse(File.binread(path))
      assert_equal false, report.fetch("normative_approved")
      assert_equal 13, report.dig("fixed", "decisions").size
      sample = report.dig("sampled", "decisions")
      rows = report.dig("trace", "observations")
      assert_operator sample.size, :>=, 1800
      assert_equal report.dig("trace", "pbt", "tested"), sample.size
      assert_equal rows.map { |row| row.fetch("lean") }, sample
      assert_equal rows.map { |row| row.fetch("quint") }, sample
      assert_equal rows.map { |row| row.fetch("rspec") }, sample.map { |decision| decision == "allow" }
      assert_equal [[], ["manager_same_tenant_exact_balance"], ["other_tenant_manager_denied"]],
                   report.fetch("shared_error_witnesses")
      assert_equal ["manager_same_tenant_exact_balance"], report.dig("mutant", "differences")
      assert_match(/2 runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips/,
                   File.read(File.join(dir, "native results/native.log")))
    end
  end
end
