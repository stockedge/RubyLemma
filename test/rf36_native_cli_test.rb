# frozen_string_literal: true

require "json"
require "digest"
require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf36NativeCliTest < Minitest::Test
  CLI = ENV.fetch("RF36_TEST_CLI", File.expand_path("../bin/rubylemma", __dir__))

  def test_pbt_timeout_factor_is_bounded_opt_in_and_preserves_explicit_limits
    require_relative "../lib/rails_formal/leave_replay"
    factor_env = RailsFormal::LeaveReplay::LOCAL_TIMEOUT_FACTOR_ENV
    previous = ENV[factor_env]
    begin
      ENV.delete(factor_env)
      assert_equal 180, RailsFormal::LeaveReplay.pbt_timeout_seconds
      assert_equal 180, RailsFormal::LeaveReplay.minimum_replay_timeout_seconds
      assert_equal 60, RailsFormal::LeaveReplay.minimum_search_timeout_seconds
      assert_equal 60, RailsFormal::LeaveReplay.minimum_compile_timeout_seconds
      ENV[factor_env] = "3"
      assert_equal 540, RailsFormal::LeaveReplay.pbt_timeout_seconds
      assert_equal 540, RailsFormal::LeaveReplay.minimum_replay_timeout_seconds
      assert_equal 180, RailsFormal::LeaveReplay.minimum_search_timeout_seconds
      assert_equal 180, RailsFormal::LeaveReplay.minimum_compile_timeout_seconds
      assert_equal 17, RailsFormal::LeaveReplay.pbt_timeout_seconds(17)
      assert_equal 17, RailsFormal::LeaveReplay.minimum_replay_timeout_seconds(17)
      assert_equal 17, RailsFormal::LeaveReplay.minimum_search_timeout_seconds(17)
      assert_equal 17, RailsFormal::LeaveReplay.minimum_compile_timeout_seconds(17)
      %w[0 11 1.5 many].each do |invalid|
        ENV[factor_env] = invalid
        assert_raises(ArgumentError) { RailsFormal::LeaveReplay.pbt_timeout_seconds }
        assert_raises(ArgumentError) { RailsFormal::LeaveReplay.minimum_replay_timeout_seconds }
        assert_raises(ArgumentError) { RailsFormal::LeaveReplay.minimum_search_timeout_seconds }
        assert_raises(ArgumentError) { RailsFormal::LeaveReplay.minimum_compile_timeout_seconds }
        assert_equal 17, RailsFormal::LeaveReplay.pbt_timeout_seconds(17)
        assert_equal 17, RailsFormal::LeaveReplay.minimum_replay_timeout_seconds(17)
        assert_equal 17, RailsFormal::LeaveReplay.minimum_search_timeout_seconds(17)
        assert_equal 17, RailsFormal::LeaveReplay.minimum_compile_timeout_seconds(17)
      end
    ensure
      previous.nil? ? ENV.delete(factor_env) : ENV[factor_env] = previous
    end
  end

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

  def test_conflicting_native_summaries_prevent_publication
    require_relative "../lib/rails_formal/native_leave_replay"
    capture = lambda do |_, env:, **|
      File.write(env.fetch("RF36_NATIVE_REPORT"), "{}")
      summary = "2 runs, 10 assertions, 0 failures, 0 errors, 0 skips\n"
      [summary + summary.sub("0 errors", "1 errors"), "", 0]
    end
    Dir.mktmpdir do |dir|
      destination = File.join(dir, "native")
      original = RailsFormalCLI.method(:capture)
      begin
        RailsFormalCLI.define_singleton_method(:capture, capture)
        assert_nil RailsFormal::NativeLeaveReplay.run(destination)
      ensure
        RailsFormalCLI.define_singleton_method(:capture, original)
      end
      assert File.size?(File.join(destination, "native.log"))
      refute File.exist?(File.join(destination, "report.json"))
    end
  end

  def test_empty_report_cannot_pass_with_a_success_summary
    require_relative "../lib/rails_formal/native_leave_replay"
    original = RailsFormalCLI.method(:capture)
    capture = lambda do |_, env:, **|
      File.binwrite(env.fetch("RF36_NATIVE_REPORT"), "{}")
      ["2 runs, 10 assertions, 0 failures, 0 errors, 0 skips\n", "", 0]
    end
    Dir.mktmpdir do |dir|
      destination = File.join(dir, "native")
      begin
        RailsFormalCLI.define_singleton_method(:capture, capture)
        assert_nil RailsFormal::NativeLeaveReplay.run(destination)
      ensure
        RailsFormalCLI.define_singleton_method(:capture, original)
      end
      refute File.exist?(File.join(destination, "report.json"))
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

  def test_real_rails_probe_exposes_an_exact_balance_implementation_mutation
    # RF36.W2 / 36.R4: an actual Rails route must expose the implementation mutant.
    require_relative "../lib/rails_formal/native_leave_replay"
    fixture = File.join(__dir__, "fixtures/rf36")
    expectation = JSON.parse(File.binread(File.join(fixture, "independent_expectation.json")))
    control = expectation.dig("expectation", "policy_cases").fetch("manager_same_tenant_exact_balance")
    expected = control.fetch("expected")
    call = control.fetch("call")
    original = File.binread(File.join(fixture, "neutral_policy.rb"))
    before = "requested <= total"
    after = "requested < total"
    assert_equal 1, original.scan(before).length
    mutant = original.sub(before, after).b
    refute_equal Digest::SHA256.hexdigest(original), Digest::SHA256.hexdigest(mutant)

    Dir.mktmpdir("rf36-rails-mutation-") do |dir|
      baseline = RailsFormal::NativeLeaveReplay.probe(dir, { "control" => call }, original)
      changed = RailsFormal::NativeLeaveReplay.probe(dir, { "mutant" => call }, mutant)
      baseline_response = baseline.fetch("responses").fetch("control")
      mutant_response = changed.fetch("responses").fetch("mutant")
      assert_equal [200, expected], baseline_response
      refute_equal expected, mutant_response.last
      assert_equal [200, { "allowed" => false }], mutant_response
      assert_equal Digest::SHA256.hexdigest(original), baseline.fetch("target_sha256")
      assert_equal Digest::SHA256.hexdigest(mutant), changed.fetch("target_sha256")
    end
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

  def test_rspec_policy_failure_cannot_hide_a_broken_hook
    require_relative "../lib/rails_formal/leave_rspec_replay"
    fixture = File.join(__dir__, "fixtures/rf36")
    source = File.binread(File.join(fixture, "neutral_policy.rb")).sub("requested <= total", "requested < total")
    inputs = JSON.parse(File.binread(File.join(fixture, "independent_expectation.json")))
    call = inputs.dig("expectation", "policy_cases", "manager_same_tenant_exact_balance", "call")
    Dir.mktmpdir do |dir|
      %w[each suite].each do |scope|
        broken = source + %Q{\nRSpec.configure { |c| c.after(:#{scope}) { raise "hook failed" } }\n}
        result = RailsFormal::LeaveRSpecReplay.run(dir, scope, broken, [call], ["allow"])
        assert_includes File.binread(File.join(dir, "#{scope}.log")), "hook failed"
        assert_equal "incomplete", result.fetch("status"), scope
        assert_equal 2, result.fetch("exit")
        refute result.key?("decisions")
      end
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

  # Both incomplete execution and a reproduced mismatch exit with 1.
  def mismatch_report(dir, out, err)
    path = File.join(dir, "out", "report.json")
    unless !out.strip.empty? && File.expand_path(out.strip, dir) == path && File.file?(path)
      log = File.join(dir, "out", "native.log")
      detail = File.file?(log) ? File.read(log).lines.last(12).join : "no native log"
      flunk "Expected a completed mismatch replay. #{err}\n#{detail}"
    end
    JSON.parse(File.binread(path))
  end

  def test_incomplete_execution_is_not_a_mismatch_report
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "out"))
      File.write(File.join(dir, "out", "native.log"), "execution expired")
      error = assert_raises(Minitest::Assertion) { mismatch_report(dir, "", "Native replay incomplete") }
      assert_includes error.message, "execution expired"
      assert_includes error.message, "Native replay incomplete"
      File.write(File.join(dir, "out", "report.json"), "{}")
      assert_raises(Minitest::Assertion) { mismatch_report(dir, "another.json", "") }
    end
  end

  def test_self_approval_minimum_rejects_the_mutant_and_accepts_the_repair
    policy = File.join(__dir__, "fixtures/rf36/neutral_policy.rb")
    original = File.binread(policy)
    guard = "return false if actor_id == requester_id"
    assert_equal 1, original.scan(guard).size
    Dir.mktmpdir do |dir|
      target = File.join(dir, "policy.rb")
      File.binwrite(target, original.sub(guard, ""))
      out, err, status = invoke(dir, "--allow-execution", "--policy", target, "out")
      assert_equal 1, status.exitstatus, err
      report = mismatch_report(dir, out, err)
      external = report.fetch("external_policy")
      assert_equal Digest::SHA256.file(target).hexdigest, external.fetch("target_sha256")
      assert_equal false, report.fetch("normative_approved")

      # The missing guard matters only when all other approval conditions hold.
      rows = report.fetch("trace").fetch("observations")
      affected = rows.each_index.select do |index|
        call = rows.fetch(index).fetch("call")
        call.fetch("role") == "manager" && call.fetch("actor_tenant") == call.fetch("request_tenant") &&
          call.fetch("actor_id") == call.fetch("requester_id") &&
          call.fetch("used") + call.fetch("requested") <= call.fetch("total")
      end
      refute_empty affected
      ids = ["self_approval_denied"] + affected.map { |index| "sample:#{index}" }
      assert_equal ids, external.fetch("differences").map { |row| row.fetch("id") }
      assert_equal affected, external.dig("rspec", "failed_indices")
      assert_equal affected, external.dig("pbt", "ordered_calls", "failed_indices")

      replay = external.fetch("minimum_replay")
      assert_equal "reproduced", replay.fetch("status")
      minimum = File.binread(File.join(dir, "out", "minimum.json"))
      digest = Digest::SHA256.hexdigest(minimum)
      assert_equal digest, replay.fetch("minimum_sha256")
      witness = JSON.parse(minimum)
      assert_equal external.fetch("target_sha256"), witness.fetch("target_sha256")
      assert_equal [111, 11, 100], witness.fetch_values("visited", "tested", "discarded")
      assert_equal({ "role" => "manager", "actor_tenant" => "tenant-a", "request_tenant" => "tenant-a",
                     "actor_id" => 1, "requester_id" => 1, "total" => 1, "used" => 0, "requested" => 1 },
                   witness.fetch("args"))
      assert_equal witness.fetch("args"), replay.fetch("call")
      assert_equal true, witness.fetch("result")
      assert_equal [200, { "allowed" => true }], replay.fetch("rails")
      assert_equal [true], replay.dig("rspec", "decisions")
      assert_equal "deny", replay.fetch("rust")
      models = replay.fetch("pbt").fetch("minimum_models")
      assert_equal digest, models.fetch("minimum_sha256")
      %w[quint lean].each { |model| assert_equal "deny", models.dig(model, "decision") }

      spec = replay.fetch("regression")
      assert_equal "not_run", spec.fetch("execution")
      assert_equal digest, spec.fetch("minimum_sha256")
      path = File.join(dir, "out", spec.fetch("path"))
      [1, 0].each do |failures|
        File.binwrite(target, original) if failures.zero?
        assert_equal spec.fetch("sha256"), Digest::SHA256.file(path).hexdigest
        json, errors, code = Open3.capture3({ "RF36_POLICY" => target }, RbConfig.ruby, "-S", "rspec",
                                            path, "--format", "json", chdir: dir)
        assert_equal failures, code.exitstatus, errors
        result = JSON.parse(json)
        assert_equal [1, failures, 0, 0], result.fetch("summary").fetch_values(
          "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
        )
        next if failures.zero?

        assert_equal "RSpec::Expectations::ExpectationNotMetError", result.dig("examples", 0, "exception", "class")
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
      refute db.key?("regression")
      assert_equal 13, db.fetch("cases").size
      assert_equal Digest::SHA256.file(service).hexdigest, db.fetch("service_sha256")
      database_expectation = File.join(fixture, "database_expectation.json")
      assert_equal Digest::SHA256.file(database_expectation).hexdigest,
                   db.fetch("database_expectation_sha256")
      assert_equal Digest::SHA256.file(policy).hexdigest, db.fetch("policy_sha256")
    end
  end

  def test_no_minimum_spec_for_incomplete_or_changed_witness
    require_relative "../lib/rails_formal/leave_regression"
    Dir.mktmpdir do |dir|
      writer = RailsFormal::LeaveRegression
      assert_nil writer.write_minimum({ "status" => "incomplete" }, dir)
      File.binwrite(File.join(dir, "minimum.json"), "{}")
      replay = { "status" => "reproduced", "minimum_sha256" => "0" * 64 }
      assert_raises(ArgumentError) { writer.write_minimum(replay, dir) }
      assert_equal ["minimum.json"], Dir.children(dir)
    end
  end

  def test_minimum_spec_keeps_a_denial_and_rejects_a_different_call
    require_relative "../lib/rails_formal/leave_regression"
    fixture = File.join(__dir__, "fixtures/rf36")
    cases = JSON.parse(File.binread(File.join(fixture, "independent_expectation.json")))
    call = cases.dig("expectation", "policy_cases", "self_approval_denied", "call")
    Dir.mktmpdir do |dir|
      bytes = JSON.generate(args: call, result: true)
      File.binwrite(File.join(dir, "minimum.json"), bytes)
      replay = { "status" => "reproduced", "minimum_sha256" => Digest::SHA256.hexdigest(bytes),
                 "rust" => "deny", "call" => call }
      writer = RailsFormal::LeaveRegression
      assert_raises(ArgumentError) { writer.write_minimum(replay.merge("call" => {}), dir) }
      assert_raises(ArgumentError) { writer.write_minimum(replay.merge("rust" => "allow"), dir) }
      spec = writer.write_minimum(replay, dir)
      policy = File.join(fixture, "neutral_policy.rb")
      out, err, code = Open3.capture3({ "RF36_POLICY" => policy }, RbConfig.ruby, "-S", "rspec",
                                      spec.fetch(:path), "--format", "json", chdir: dir)
      assert code.success?, err
      assert_equal [1, 0, 0], JSON.parse(out).fetch("summary").fetch_values(
        "example_count", "failure_count", "pending_count"
      )
      assert_raises(Errno::EEXIST) { writer.write_minimum(replay, dir) }
    end
  end

  def check_database_spec(dir, database, policy, service, difference)
    artifact = database.fetch("regression")
    assert_equal "not_run", artifact.fetch("execution")
    assert_equal database.fetch("source_sha256"), artifact.fetch("probe_sha256")
    spec = File.join(dir, "out", artifact.fetch("path"))
    assert_equal Digest::SHA256.file(spec).hexdigest, artifact.fetch("sha256")
    env = { "RF36_POLICY" => policy, "RF36_SERVICE" => service }
    lib = File.expand_path("../lib", File.dirname(CLI))
    out, err, code = Open3.capture3(env, RbConfig.ruby, "-I", lib, "-S", "rspec",
                                    spec, "--format", "json", chdir: dir)
    failures = difference ? 1 : 0
    assert_equal failures, code.exitstatus, err
    result = JSON.parse(out)
    assert_equal [1, failures, 0, 0], result.fetch("summary").fetch_values(
      "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
    )
    return unless difference

    assert_includes result.dig("examples", 0, "exception", "message"), difference
  end

  def test_database_regression_omits_incomplete_minima_and_rejects_changed_calls
    require_relative "../lib/rails_formal/leave_regression"
    Dir.mktmpdir do |dir|
      db = { "status" => "mismatch", "minimum_status" => "included", "minimum_sha256" => "1" * 64,
             "cases" => { "minimum" => { "call" => { "total" => 1 }, "expected" => { "allowed" => true } } } }
      minimum = { "status" => "reproduced", "rust" => "allow", "minimum_sha256" => "1" * 64,
                  "call" => { "total" => 1 } }
      write = ->(row) { RailsFormal::LeaveRegression.write_database(db, "2" * 64, dir, minimum: row) }
      assert_nil write.call(nil)
      assert_nil write.call(minimum.merge("status" => "incomplete"))
      [{ "call" => {} }, { "minimum_sha256" => "3" * 64 }, { "rust" => "deny" }].each do |change|
        assert_raises(ArgumentError) { write.call(minimum.merge(change)) }
      end
      assert_empty Dir.children(dir)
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
      report = mismatch_report(dir, out, err).fetch("external_policy")
      db = report.fetch("database")
      assert_equal "mismatch", db.fetch("status")
      assert_equal ["minimum"], db.fetch("policy_differences")
      assert_equal 14, db.fetch("cases").size
      assert_equal report.dig("minimum_replay", "minimum_sha256"), db.fetch("minimum_sha256")
      spec = report.fetch("minimum_replay").fetch("regression")
      assert_equal "not_run", spec.fetch("execution")
      assert_equal db.fetch("minimum_sha256"), spec.fetch("minimum_sha256")
      path = File.join(dir, "out", spec.fetch("path"))
      assert_equal Digest::SHA256.file(path).hexdigest, spec.fetch("sha256")
      [[File.join(dir, "changed.rb"), 1], [File.join(fixture, "neutral_policy.rb"), 0]].each do |policy, failures|
        json, errors, exit_code = Open3.capture3({ "RF36_POLICY" => policy }, RbConfig.ruby, "-S", "rspec",
                                                 path, "--format", "json", chdir: dir)
        assert_equal failures, exit_code.exitstatus, errors
        result = JSON.parse(json)
        assert_equal [1, failures, 0, 0], result.fetch("summary").fetch_values(
          "example_count", "failure_count", "pending_count", "errors_outside_of_examples_count"
        )
        if failures == 1
          assert_equal "RSpec::Expectations::ExpectationNotMetError", result.dig("examples", 0, "exception", "class")
        end
      end
      assert_equal db.fetch("minimum_sha256"), db.dig("regression", "minimum_sha256")
      check_database_spec(dir, db, File.join(dir, "changed.rb"), service, "minimum")
      check_database_spec(dir, db, File.join(fixture, "neutral_policy.rb"), service, nil)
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
      report = mismatch_report(dir, out, err).fetch("external_policy")
      assert_empty report.fetch("differences")
      assert_equal "passed", report.dig("pbt", "status")
      assert_equal "mismatch", report.dig("database", "status")
      assert_equal 13, report.dig("database", "cases").size
      db = report.fetch("database")
      refute db.fetch("regression").key?("minimum_sha256")
      policy = File.join(fixture, "neutral_policy.rb")
      check_database_spec(dir, db, policy, File.join(dir, "wrong.rb"), "rejected_18_42")
      check_database_spec(dir, db, policy, File.join(fixture, "leave_service.rb"), nil)
      assert_equal [[17, 0]], report.dig("database", "cases", "other_tenant_manager_denied", "durable", "audits")
    end
  end

  def check_rejected_changes(report, log)
    require_relative "../lib/rails_formal/native_leave_replay"
    verifier = RailsFormal::NativeLeaveReplay
    id = report.fetch("run_id")
    bytes = JSON.generate(report)
    assert_raises(RuntimeError) { verifier.check_report(bytes, log, "previous-run") }
    assert_raises(RuntimeError) { verifier.check_report(bytes + " ", log, id) }
    assert_raises(RuntimeError) { verifier.check_report(bytes, log + log, id) }
    receipt = ->(s) { "RF36_NATIVE_SHA256=#{Digest::SHA256.hexdigest(s)}" }
    duplicate = bytes.sub("{", '{"normative_approved":true,')
    assert_raises(JSON::ParserError) { verifier.check_report(duplicate, receipt.call(duplicate), id) }
    [
      ->(r) { r["external_policy"] = { "differences" => [] } },
      ->(r) { r["compiler"] = "" },
      ->(r) { r["sampled"]["exit"] = 1 },
      ->(r) { r["fixed"]["stdout_sha256"] = "0" * 64 },
      ->(r) { r["trace"]["observations"].first["lean"] = "unknown" },
      ->(r) { r["trace"]["rspec"]["pending_count"] = 1 },
      ->(r) { r["shared"]["runs"].last["z3_stdout"] = "" },
      ->(r) { r["common_errors"].delete("self_approval_denied") },
      ->(r) { r["common_errors"]["self_approval_denied"]["binary_sha256"] = r["binary_sha256"] },
      ->(r) { r["common_errors"].each_value { |fault| fault["source_sha256"] = r["source_sha256"] } },
      ->(r) { r["fixed"] = r["common_errors"]["manager_same_tenant_exact_balance"] }
    ].each do |change|
      copy = JSON.parse(bytes)
      change.call(copy)
      altered = JSON.generate(copy)
      assert_raises(RuntimeError) { verifier.check_report(altered, receipt.call(altered), id) }
    end
  end

  def test_external_replay
    Dir.mktmpdir do |dir|
      out, err, status = invoke(dir, "--allow-execution", "native results")
      assert status.success?, err
      path = File.join(dir, "native results/report.json")
      assert_equal path, File.expand_path(out.strip, dir)
      report = JSON.parse(File.binread(path))
      check_rejected_changes(report, File.binread(File.join(dir, "native results/native.log")))
      assert_equal false, report.fetch("normative_approved")
      assert_equal 13, report.dig("fixed", "decisions").size
      sample = report.dig("sampled", "decisions")
      rows = report.dig("trace", "observations")
      assert_operator sample.size, :>=, 1800
      assert_equal report.dig("trace", "pbt", "tested"), sample.size
      assert_equal rows.map { |row| row.fetch("lean") }, sample
      assert_equal rows.map { |row| row.fetch("quint") }, sample
      assert_equal rows.map { |row| row.fetch("rspec") }, sample.map { |decision| decision == "allow" }
      expected = [%w[manager_same_tenant_exact_balance], %w[other_tenant_manager_denied],
                  %w[member_same_tenant_denied unknown_role_denied], %w[self_approval_denied]]
      assert_equal [[]] + expected, report.fetch("shared_error_witnesses")
      faults = report.fetch("common_errors")
      assert_equal expected.map(&:first).sort, faults.keys.sort
      expected.each do |ids|
        fault = faults.fetch(ids.first)
        assert_equal ids, fault.fetch("differences")
        assert_equal report.dig("fixed", "input_sha256"), fault.fetch("input_sha256")
        refute_equal report.fetch("binary_sha256"), fault.fetch("binary_sha256")
        assert_equal 0, fault.fetch("exit")
        keys = report.dig("shared", "controls").keys
        actual = keys.zip(report.dig("fixed", "decisions"), fault.fetch("decisions"))
        assert_equal ids, actual.filter_map { |key, original, changed| key if original != changed }
      end
      assert_equal ["manager_same_tenant_exact_balance"], report.dig("mutant", "differences")
      assert_match(/2 runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips/,
                   File.read(File.join(dir, "native results/native.log")))
    end
  end
end
