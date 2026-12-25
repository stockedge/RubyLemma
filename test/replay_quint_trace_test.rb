# frozen_string_literal: true

require "json"
require "digest"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tempfile"
require "tmpdir"

class ReplayQuintTraceTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  RUBY_BIN = RbConfig.ruby
  REPLAYER = File.expand_path("../tools/replay_quint_trace.rb", __dir__)
  CONVERTER = File.expand_path("../tools/rspec_to_quint.rb", __dir__)
  RAILS_SPEC = File.expand_path("../rails_example/spec/rails_leave_approval_spec.rb", __dir__)

  def test_decodes_itf_operations_results_and_effect_segments
    trace = {
      "states" => [{
        "trace" => [variant("first"), variant("second")],
        "requestHistory" => [variant("first"), variant("second")],
        "actorHistory" => [variant("manager"), variant("manager")],
        "dayTrace" => [bigint(1), bigint(1)],
        "statusHistory" => [bigint(200), bigint(422)],
        "usedHistory" => [bigint(1), bigint(1)],
        "effectTrace" => [
          "request_read", "employee_read", "transaction_begin", "employee_read", "request_read",
          "employee_update", "request_update", "audit_insert", "transaction_commit",
          "request_read", "employee_read", "transaction_begin", "employee_read", "request_read",
          "audit_insert", "transaction_commit"
        ]
      }]
    }

    Tempfile.create(["quint-trace", ".json"]) do |file|
      file.write(JSON.generate(trace))
      file.flush
      stdout, stderr, status = Open3.capture3(RUBY_BIN, REPLAYER, "--trace", file.path, "--total", "1", "--plan-only")
      assert status.success?, stderr
      actions = JSON.parse(stdout).fetch("rails_actions")

      assert_equal %w[fixture_request fixture_request approve approve], actions.map { |action| action.fetch("type") }
      first, second = actions.drop(2)
      assert_equal [10, 1, 200, 1], [first.fetch("actor_id"), first.fetch("request_id"), first.fetch("expected_status"), first.fetch("expected_used")]
      assert_equal [10, 2, 422, 1], [second.fetch("actor_id"), second.fetch("request_id"), second.fetch("expected_status"), second.fetch("expected_used")]
      assert_equal %w[employee_update request_update audit_insert], first.fetch("expected_effects").last(4).first(3)
      assert_equal "transaction_commit", second.fetch("expected_effects").last
    end
  end

  def test_decodes_mixed_create_and_approval_operations_in_order
    create = %w[employee_read transaction_begin employee_read request_read request_insert audit_insert transaction_commit]
    retry_create = %w[employee_read transaction_begin employee_read request_read transaction_commit]
    approve = %w[request_read employee_read transaction_begin employee_read request_read employee_update request_update audit_insert transaction_commit]
    retry_approve = %w[request_read employee_read transaction_begin employee_read request_read transaction_commit]
    trace = {
      "states" => [{
        "trace" => [variant("first"), variant("first")],
        "operationHistory" => %w[create_request create_request approve approve],
        "operationRequestHistory" => [variant("first"), variant("first"), variant("first"), variant("first")],
        "operationActorHistory" => [variant("owner"), variant("owner"), variant("manager"), variant("manager")],
        "operationDayHistory" => Array.new(4) { bigint(1) },
        "statusHistory" => [bigint(201), bigint(200), bigint(200), bigint(200)],
        "usedHistory" => [bigint(0), bigint(0), bigint(1), bigint(1)],
        "effectTrace" => create + retry_create + approve + retry_approve
      }]
    }

    Tempfile.create(["quint-mixed-trace", ".json"]) do |file|
      file.write(JSON.generate(trace))
      file.flush
      stdout, stderr, status = Open3.capture3(RUBY_BIN, REPLAYER, "--trace", file.path, "--total", "4", "--plan-only")
      assert status.success?, stderr
      actions = JSON.parse(stdout).fetch("rails_actions")

      assert_equal %w[create_request create_request approve approve], actions.map { |action| action.fetch("type") }
      assert_equal [1, 1, 10, 10], actions.map { |action| action.fetch("actor_id") }
      assert_equal [201, 200, 200, 200], actions.map { |action| action.fetch("expected_status") }
      assert_equal "model-key-first", actions.first.fetch("idempotency_key")
      assert_equal [0, 0, 1, 1], actions.map { |action| action.fetch("expected_used") }
    end
  end

  def test_decodes_read_only_unauthorized_approval_without_a_transaction
    trace = {
      "states" => [{
        "operationHistory" => ["approve"],
        "operationRequestHistory" => [variant("first")],
        "operationActorHistory" => [variant("peer")],
        "operationDayHistory" => [bigint(1)],
        "statusHistory" => [bigint(403)],
        "usedHistory" => [bigint(0)],
        "effectTrace" => %w[request_read employee_read]
      }]
    }

    Tempfile.create(["quint-unauthorized-trace", ".json"]) do |file|
      file.write(JSON.generate(trace))
      file.flush
      stdout, stderr, status = Open3.capture3(RUBY_BIN, REPLAYER, "--trace", file.path, "--total", "4", "--plan-only")
      assert status.success?, stderr
      actions = JSON.parse(stdout).fetch("rails_actions")
      assert_equal %w[fixture_request approve], actions.map { |item| item.fetch("type") }
      action = actions.fetch(1)
      assert_equal ["approve", 11, 403, 0], [action.fetch("type"), action.fetch("actor_id"), action.fetch("expected_status"), action.fetch("expected_used")]
      assert_equal %w[request_read employee_read], action.fetch("expected_effects")
    end
  end

  def test_generated_quint_counterexample_becomes_a_mixed_rails_replay_plan
    quint = ENV.fetch("QUINT_BIN", "quint")
    Dir.mktmpdir("quint-itf-rails") do |directory|
      qnt = File.join(directory, "leave_approval.qnt")
      itf = File.join(directory, "trace.itf.json")
      scenario = "creates once, approves once, and replays without consuming again"
      stdout, stderr, status = Open3.capture3(RUBY_BIN, CONVERTER, "--scenario", scenario, RAILS_SPEC)
      assert status.success?, stderr
      File.write(qnt, stdout)

      _stdout, stderr, status = Open3.capture3(quint, "typecheck", qnt)
      assert status.success?, stderr
      stdout, stderr, status = Open3.capture3(
        quint, "run", "--backend=typescript", "--seed=0x0", "--max-steps=5", "--max-samples=1000",
        "--invariant", "used == 0", "--out-itf=#{itf}", qnt
      )
      refute status.success?, "the deliberately false probe invariant should yield a counterexample: #{stdout} #{stderr}"
      run_output = "#{stdout.dup.force_encoding(Encoding::UTF_8)} #{stderr.dup.force_encoding(Encoding::UTF_8)}"
      assert_match(/Invariant violated/, run_output)
      assert File.file?(itf), "Quint should save the counterexample ITF even when the probe invariant fails"

      stdout, stderr, status = Open3.capture3(RUBY_BIN, REPLAYER, "--trace", itf, "--total", "4", "--plan-only")
      assert status.success?, stderr
      actions = JSON.parse(stdout).fetch("rails_actions")
      assert_includes actions.map { |action| action.fetch("type") }, "create_request"
      assert_includes actions.map { |action| action.fetch("type") }, "approve"
      assert actions.all? { |action| action.key?("expected_effects") && action.key?("expected_status") }
    end
  end

  def test_generated_rejected_create_counterexample_preserves_status_and_effects
    quint = ENV.fetch("QUINT_BIN", "quint")
    Dir.mktmpdir("quint-rejected-create") do |directory|
      qnt = File.join(directory, "leave_approval.qnt")
      itf = File.join(directory, "rejected-create.itf.json")
      scenario = "rejects an over-balance request without creating a row"
      stdout, stderr, status = Open3.capture3(RUBY_BIN, CONVERTER, "--scenario", scenario, RAILS_SPEC)
      assert status.success?, stderr
      File.write(qnt, stdout)

      _stdout, stderr, status = Open3.capture3(quint, "typecheck", qnt)
      assert status.success?, stderr
      stdout, stderr, status = Open3.capture3(
        quint, "run", "--backend=typescript", "--seed=0x0", "--max-steps=5", "--max-samples=1000",
        "--invariant", "lastStatus != 422", "--out-itf=#{itf}", qnt
      )
      refute status.success?, "the rejected-create probe invariant should yield a counterexample: #{stdout} #{stderr}"
      run_output = "#{stdout.dup.force_encoding(Encoding::UTF_8)} #{stderr.dup.force_encoding(Encoding::UTF_8)}"
      assert_match(/Invariant violated/, run_output)
      assert File.file?(itf), "Quint should save the rejected-create counterexample ITF"

      stdout, stderr, status = Open3.capture3(RUBY_BIN, REPLAYER, "--trace", itf, "--total", "1", "--plan-only")
      assert status.success?, stderr
      actions = JSON.parse(stdout).fetch("rails_actions")
      assert_equal 1, actions.length
      action = actions.fetch(0)
      assert_equal "create_request", action.fetch("type")
      assert_equal [1, 2, 422, 0], [action.fetch("actor_id"), action.fetch("days"), action.fetch("expected_status"), action.fetch("expected_used")]
      assert_equal %w[employee_read transaction_begin employee_read request_read transaction_commit], action.fetch("expected_effects")
    end
  end

  def test_quint_itf_trace_runs_through_the_real_rails_stateful_adapter
    quint = ENV.fetch("QUINT_BIN", "quint")
    Dir.mktmpdir("quint-stateful-rails") do |directory|
      qnt = File.join(directory, "leave_approval.qnt")
      itf = File.join(directory, "stateful.itf.json")
      artifact = File.join(directory, "stateful-regression.json")
      scenario = "creates once, approves once, and replays without consuming again"
      stdout, stderr, status = Open3.capture3(RUBY_BIN, CONVERTER, "--scenario", scenario, RAILS_SPEC)
      assert status.success?, stderr
      File.write(qnt, stdout)
      _stdout, stderr, status = Open3.capture3(quint, "typecheck", qnt)
      assert status.success?, stderr
      _stdout, stderr, _status = Open3.capture3(
        quint, "run", "--backend=typescript", "--seed=0x0", "--max-steps=5", "--max-samples=1000",
        "--invariant", "used == 0", "--out-itf=#{itf}", qnt
      )
      assert File.file?(itf)

      stdout, stderr, status = Open3.capture3(
        rails_bundle_environment, RUBY_BIN,
        File.join(ROOT, "rails_example/test/run_stateful_sequence.rb"),
        "--itf", itf, "--total", "4", "--seed", "0x0", "--artifact", artifact, chdir: ROOT
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(stdout.lines.reverse.find { |line| line.lstrip.start_with?("{") })
      assert_equal "agree", report.fetch("status"), report.to_json
      assert_equal "live_rails_sqlite", report.fetch("provenance")
      assert_equal "quint_itf", report.fetch("mode")
      assert_equal 2, report.fetch("sequence_length")
      assert_equal "agree", report.dig("first_run", "status")
      assert_equal true, report.dig("isolation", "reset_between_runs")
      assert_equal true, report.dig("isolation", "repeat_run_identical")
      assert_equal 2, report.dig("isolation", "reset_count")
      assert_equal "2", report.dig("isolation", "labels").keys.first
      assert_match(/\A[0-9a-f]{64}\z/, report.fetch("operation_contract_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, report.fetch("projection_sha256"))
      assert_equal true, report.dig("model", "independent_of_adapter")
      assert_equal 0, report.dig("initial_state", "used")
      assert_equal 2, report.fetch("enabledness").length
      assert_equal %w[ok rejected], report.dig("allowed_results", "approve")
      assert File.file?(artifact)
      saved = JSON.parse(File.read(artifact))
      assert_equal report.fetch("trace_sha256"), saved.fetch("trace_sha256")
      assert_equal report.fetch("implementation_sha256"), saved.fetch("implementation_sha256")

      live_report = File.join(directory, "live-report.json")
      _stdout, stderr, status = Open3.capture3(
        RUBY_BIN, REPLAYER, "--trace", itf, "--total", "4", "--report", live_report
      )
      assert status.success?, stderr
      live = JSON.parse(File.read(live_report))
      assert_equal "live_rails_sqlite", live.fetch("provenance")
      assert_equal "live_execution", live.fetch("evidence_kind")
      assert_operator live.fetch("step_count"), :>, 0
      require_relative "../lib/rails_formal/spec_views"
      simulator = RailsFormal::SpecViews::Simulator.new(
        trace: { "states" => [{ "used" => 0 }] }, live_replay: live
      )
      simulated = simulator.run_script(%w[replay scope])
      assert_equal "live_rails_replay", simulated.dig("scope", "mode")
      assert_equal "live_execution",
                   simulated.fetch("log").find { |entry| entry["command"] == "replay" }.dig("replay", "evidence_kind")
    end
  end

  def test_stateful_pbt_generation_runs_through_real_rails_and_preserves_seeds
    stdout, stderr, status = Open3.capture3(
      rails_bundle_environment, RUBY_BIN, File.join(ROOT, "rails_example/test/run_stateful_pbt.rb"),
      "--seeds", "3", "--length", "5", chdir: ROOT
    )
    assert status.success?, "#{stdout}\n#{stderr}"
    report = JSON.parse(stdout.lines.reverse.find { |line| line.lstrip.start_with?("{") })
    assert_equal "agree", report.fetch("status"), report.to_json
    assert_equal "live_rails_sqlite", report.fetch("provenance")
    assert_equal 3, report.fetch("runs").length
    report.fetch("runs").each do |run|
      assert_equal 5, run.fetch("sequence").length, run.fetch("seed")
      assert_equal "agree", run.fetch("status"), run.inspect
      assert_equal true, run.dig("report", "reset", "status") == "ok"
      assert_equal 2, run.dig("isolation", "reset_count")
    end
    assert report.fetch("runs").any? { |run| run.fetch("sequence").any? { |action| action.fetch("type") == "approve" } }
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("operation_contract_sha256"))
    assert_equal true, report.dig("model", "independent_of_adapter")
    report.fetch("runs").each do |run|
      assert_equal "ok", run.dig("report", "reset", "status")
      assert_equal 0, run.dig("report", "initial_state", "used")
      assert run.dig("report", "enabledness").all? { |entry| entry.key?("enabled") }
    end
    assert_equal report.fetch("controller_sha256"),
                 Digest::SHA256.hexdigest(File.binread(File.join(ROOT, "rails_example/app/controllers/rails_leave_requests_controller.rb")).gsub("\r\n", "\n"))
  end

  def test_stateful_pbt_regression_artifact_replays_with_seed_and_hashes
    fixture = JSON.parse(File.read(File.join(ROOT, "test/fixtures/regressions/rails_stateful_pbt.json")))
    assert_equal "live_rails_sqlite", fixture.fetch("provenance")
    assert_equal "agree", fixture.fetch("expected_status")
    assert_equal fixture.fetch("sequence_sha256"), Digest::SHA256.hexdigest(JSON.generate(fixture.fetch("sequence")))
    Dir.mktmpdir("stateful-pbt-regression") do |directory|
      sequence_path = File.join(directory, "sequence.json")
      File.write(sequence_path, JSON.generate(fixture.fetch("sequence")))
      artifact = File.join(directory, "replay.json")
      stdout, stderr, status = Open3.capture3(
        rails_bundle_environment, RUBY_BIN,
        File.join(ROOT, "rails_example/test/run_stateful_sequence.rb"),
        "--sequence", sequence_path, "--total", "4", "--seed", fixture.fetch("seed").to_s,
        "--model-sha", fixture.fetch("model_sha256"), "--artifact", artifact, chdir: ROOT
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(stdout.lines.reverse.find { |line| line.lstrip.start_with?("{") })
      assert_equal "agree", report.fetch("status"), report.to_json
      assert_equal "stateful_pbt_sequence", report.fetch("mode")
      assert_equal fixture.fetch("seed"), report.fetch("seed")
      assert_equal fixture.fetch("sequence_sha256"), report.fetch("trace_sha256")
      assert_equal fixture.fetch("implementation_sha256"), report.fetch("implementation_sha256")
      assert_equal fixture.fetch("model_sha256"), report.fetch("model_sha256")
      %w[first_run repeat_run].each do |run|
        %w[implementation_result model_result].each do |field|
          codes = report.fetch(run).fetch("steps").map { |step| step.fetch(field).fetch("http_status") }
          assert_equal fixture.fetch("expected_http_statuses"), codes
        end
      end
      assert_equal true, report.dig("isolation", "repeat_run_identical")
      _, error, changed = Open3.capture3(
        rails_bundle_environment, RUBY_BIN,
        File.join(ROOT, "rails_example/test/run_stateful_sequence.rb"),
        "--sequence", sequence_path, "--total", "5", "--seed", fixture.fetch("seed").to_s,
        "--model-sha", fixture.fetch("model_sha256"), chdir: ROOT
      )
      refute changed.success?
      assert_includes error, "stateful model digest mismatch"
    end
  end

  def test_real_rails_failure_shrinks_and_binds_final_replay_signature
    Dir.mktmpdir("stateful-rail-failure") do |directory|
      sequence_path = File.join(directory, "sequence.json")
      artifact = File.join(directory, "run.json")
      regression_path = File.join(directory, "regression.json")
      sequence = [{
        "type" => "create_request",
        "actor_id" => 1,
        "employee_id" => 1,
        "request_id" => 1,
        "days" => 1,
        "idempotency_key" => "key-a",
        "expected_status" => 999
      }]
      File.write(sequence_path, JSON.generate(sequence))
      stdout, stderr, status = Open3.capture3(
        rails_bundle_environment, RUBY_BIN,
        File.join(ROOT, "rails_example/test/run_stateful_sequence.rb"),
        "--sequence", sequence_path, "--total", "4", "--seed", "1", "--artifact", artifact,
        "--regression", regression_path, chdir: ROOT
      )
      refute status.success?, "the deliberately wrong expected_status must fail\n#{stdout}\n#{stderr}"
      report = JSON.parse(stdout.lines.reverse.find { |line| line.lstrip.start_with?("{") })
      assert_equal "error", report.fetch("status")
      assert_equal "live_rails_sqlite", report.fetch("provenance")
      assert_equal true, report.dig("first_run", "abnormal_termination")
      assert_equal "RuntimeError", report.dig("first_run", "failure_signature", "error_class")
      assert_equal "reduced", report.dig("shrink", "status")
      assert_equal true, report.dig("shrink", "reproduced")
      assert_equal "reduced", report.dig("final_replay", "status")
      assert_equal true, report.dig("final_replay", "reproduced")
      assert_equal report.dig("shrink", "original_failure_signature"),
                   report.dig("shrink", "final_failure_signature")
      assert_equal "rails_formal_stateful_regression", report.dig("regression", "kind")
      assert_equal true, report.dig("regression", "reset", "required")
      assert_equal report.fetch("operation_contract_sha256"),
                   report.dig("regression", "operation_contract_sha256")
      assert_equal true, report.dig("model", "independent_of_adapter")
      assert_equal %w[ok rejected], report.dig("allowed_results", "create_request")
      assert File.file?(artifact)
      saved = JSON.parse(File.read(artifact))
      assert_equal true, saved.dig("shrink", "reproduced")
      assert_equal "rails_formal_stateful_regression", saved.dig("regression", "kind")
      assert File.file?(regression_path)
      saved_regression = JSON.parse(File.read(regression_path))
      assert_equal "rails_formal_stateful_regression", saved_regression.fetch("kind")
      assert_equal saved_regression.fetch("sequence_sha256"), saved.dig("regression", "sequence_sha256")
      assert_equal true, saved_regression.dig("reset", "required")
      replay_out, replay_err, replay_status = Open3.capture3(
        rails_bundle_environment, RUBY_BIN, File.join(ROOT, "rails_example/test/run_stateful_sequence.rb"),
        "--replay-regression", regression_path, "--total", "4", "--seed", saved_regression.fetch("seed").to_s,
        chdir: ROOT
      )
      assert replay_status.success?, "#{replay_out}\n#{replay_err}"
      replay = JSON.parse(replay_out.lines.reverse.find { |line| line.lstrip.start_with?("{") })
      assert_equal "reproduced", replay.fetch("status")
      assert_equal saved_regression.fetch("original_failure_signature"), replay.fetch("actual_signature")
    end
  end

  private

  def rails_bundle_environment
    environment = ENV.to_h
    %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each do |name|
      environment.delete(name)
    end
    # Local verification may install the locked bundle outside the read-only
    # user gem directory. Only honor that opt-in path when explicitly set.
    bundle_path = ENV["RAILS_FORMAL_TEST_BUNDLE_PATH"]
    environment["BUNDLE_PATH"] = bundle_path unless bundle_path.to_s.empty?
    environment["BUNDLE_GEMFILE"] = File.join(ROOT, "rails_example/Gemfile")
    environment
  end

  def bigint(value) = { "#bigint" => value.to_s }
  def variant(tag) = { "tag" => tag, "value" => { "#tup" => [] } }
end
