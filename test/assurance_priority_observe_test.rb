# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "time"
require_relative "../tools/assurance_priority_observe"

class AssurancePriorityObserveTest < Minitest::Test
  O = RailsFormal::AssurancePriorityObserve
  P = RailsFormal::AssuranceProposalReview
  R = RailsFormal::AssuranceProposalRun

  def with_singleton_methods(object, replacements)
    originals = replacements.to_h do |name, replacement|
      original = object.method(name)
      object.define_singleton_method(name, replacement)
      [name, original]
    end
    yield
  ensure
    originals&.each { |name, original| object.define_singleton_method(name, original) }
  end

  def fresh_snapshot_file(root, mutate: nil, captured_at: Time.now.utc.iso8601)
    snapshot = P::R::S.catalog_file(File.join(P::R::ROOT, "github_issue_state.json"))
    snapshot["captured_at"] = captured_at
    mutate&.call(snapshot)
    path = File.join(root, "fresh-issues.json")
    File.binwrite(path, JSON.generate(snapshot))
    path
  end

  def clean_head_stub
    R.git("rev-parse", "--verify", "HEAD^{commit}")
  end

  def with_tool_considered_tracked
    original = R.method(:git)
    fake_git = lambda do |*args|
      args.last == "tools/assurance_priority_observe.rb" ? "tools/assurance_priority_observe.rb" : original.call(*args)
    end
    with_singleton_methods(R, git: fake_git) { yield }
  end

  def passing_capture(command_id, command, argv, source_path, _environment = {})
    {
      "command_id" => command_id, "command" => command, "argv" => argv,
      "exit_code" => 0, "counts" => { "runs" => 2, "assertions" => 7,
                                       "failures" => 0, "errors" => 0, "skips" => 0 },
      "stdout_sha256" => "a" * 64, "stderr_sha256" => "b" * 64,
      "source_test_sha256" => Digest::SHA256.file(source_path).hexdigest,
      "status" => "passed", "failure_reason" => nil
    }
  end

  def test_command_ids_resolve_only_to_fixed_tracked_argv
    command, argv, source = O.parse_command!("rf33_portfolio")
    assert_equal O::COMMANDS.fetch("rf33_portfolio"), command
    assert_equal [RbConfig.ruby, File.join(O.repository_root, "test/verification_portfolio_33_test.rb"), "--seed", "33"], argv
    assert_equal File.join(O.repository_root, "test/verification_portfolio_33_test.rb"), source

    command, argv, source = O.parse_command!("rf36_real_rails_d11")
    assert_equal "bundle exec ruby rails_example/test/active_record_request_test.rb", command
    assert_equal %w[bundle exec ruby rails_example/test/active_record_request_test.rb], argv
    assert_equal File.join(O.repository_root, "rails_example/test/active_record_request_test.rb"), source
    assert_equal File.join(O.repository_root, "rails_example/Gemfile"),
                 O.environment_overrides("rf36_real_rails_d11").fetch("BUNDLE_GEMFILE")
    assert_raises(ArgumentError) { O.parse_command!("ruby test/not_allowed_test.rb --seed 33") }
    assert_raises(ArgumentError) { O.parse_command!("rf33_portfolio;echo arbitrary") }
  end

  def test_command_ids_bind_to_the_expected_draft_criteria
    plans = P.plans
    plan = plans.fetch("priority")
    drafts = plans.fetch("priority_drafts")
    cases = {
      "rf33_portfolio" => ["test/verification_portfolio_33_test.rb", ["33.RF.33.C1"]],
      "rf36_effects_cli" => ["test/rf36_effects_cli_test.rb", ["36.RF.36.C1"]],
      "ml50_recheck" => ["test/ml50_payment_recheck_test.rb", %w[95.G101 95.G102]]
    }
    cases.each do |command_id, (relative, criteria)|
      source = File.join(O.repository_root, relative)
      assert_equal criteria, O.fixed_contract_bindings(command_id, plan, drafts, source), command_id
    end
  end

  def test_summary_rejects_empty_skipped_failed_nonzero_and_stderr_runs
    ok = "Run options: --seed 33\n\n# Running:\n\n.\n\n1 runs, 3 assertions, 0 failures, 0 errors, 0 skips\n"
    parsed = O.summarize_capture(ok, stderr: "", exit_code: 0)
    assert_equal "passed", parsed.fetch("status")
    assert_equal 1, parsed.dig("counts", "runs")

    skipped = ok.sub("0 skips", "1 skips") + "You have skipped tests. Run with --verbose for details.\n"
    assert_equal "skips", O.summarize_capture(skipped, stderr: "", exit_code: 0).fetch("failure_reason")
    failed = ok.sub("0 failures", "1 failures")
    assert_equal "failures", O.summarize_capture(failed, stderr: "", exit_code: 0).fetch("failure_reason")
    errored = ok.sub("0 errors", "1 errors")
    assert_equal "errors", O.summarize_capture(errored, stderr: "", exit_code: 0).fetch("failure_reason")
    assert_equal "zero_runs", O.summarize_capture("0 runs, 2 assertions, 0 failures, 0 errors, 0 skips\n",
                                                    stderr: "", exit_code: 0).fetch("failure_reason")
    assert_equal "nonzero_exit", O.summarize_capture(ok, stderr: "", exit_code: 1).fetch("failure_reason")
    assert_equal "nonzero_exit", O.summarize_capture(ok, stderr: "", exit_code: nil).fetch("failure_reason")
    assert_equal "stderr_not_empty", O.summarize_capture(ok, stderr: "warning\n", exit_code: 0).fetch("failure_reason")
  end

  def test_d11_summary_is_exact_and_diagnostics_do_not_hide_errors
    marker = "ACTIVE RECORD RAILS D03 FINITE CASES PASSED (create=168, approval=63, lean=294, " \
             "missing-index and missing-FK controls)."
    stdout = "SQL: SELECT id FROM requests\nSQL: INSERT INTO audits\n#{marker}\n"
    parsed = O.summarize_capture(stdout, stderr: "Rails warning\n", exit_code: 0, command_id: "rf36_real_rails_d11")
    assert_equal "passed", parsed.fetch("status")
    assert_equal({ "create_cases" => 168, "approval_cases" => 63, "lean_cases" => 294 }, parsed.fetch("counts"))
    assert_equal "nonzero_exit", O.summarize_capture(stdout, stderr: "error", exit_code: 1,
                                                     command_id: "rf36_real_rails_d11").fetch("failure_reason")
    assert_equal "stderr_error", O.summarize_capture(stdout, stderr: "undefined method error", exit_code: 0,
                                                      command_id: "rf36_real_rails_d11").fetch("failure_reason")
    assert_equal "d11_output_mismatch", O.summarize_capture("#{stdout}#{marker}\n", stderr: "", exit_code: 0,
                                                            command_id: "rf36_real_rails_d11").fetch("failure_reason")
    altered = stdout.sub("approval=63", "approval=62")
    assert_equal "d11_output_mismatch", O.summarize_capture(altered, stderr: "", exit_code: 0,
                                                            command_id: "rf36_real_rails_d11").fetch("failure_reason")
  end

  def test_run_binds_one_command_to_fresh_snapshot_draft_and_clean_head
    Dir.mktmpdir do |root|
      snapshot = fresh_snapshot_file(root)
      capture_calls = []
      make_capture = method(:passing_capture)
      fake_capture = lambda do |*args|
        capture_calls << args.first
        make_capture.call(*args)
      end
      head = clean_head_stub
      with_tool_considered_tracked do
        with_singleton_methods(R, clean_head!: -> { head }) do
          with_singleton_methods(O, capture_priority_command: fake_capture) do
            observation = O.run(snapshot, "rf33_portfolio")
            assert_equal ["rf33_portfolio"], capture_calls
            assert_equal "passed", observation.fetch("status")
            assert_equal ["33.RF.33.C1"], observation.fetch("criterion_ids")
            assert_equal 2, observation.dig("counts", "runs")
            assert_match(/\A[0-9a-f]{40}\z/, observation.fetch("checkout_head"))
            assert_match(/\A[0-9a-f]{64}\z/, observation.dig("hashes", "snapshot_file_sha256"))
            assert_match(/\A[0-9a-f]{64}\z/, observation.fetch("input_state_sha256"))
            assert_equal false, observation.dig("authority", "normative_approved")
            assert_equal false, observation.dig("authority", "close_allowed")
          end
        end
      end
    end
  end

  def test_run_rejects_unknown_id_before_capture
    Dir.mktmpdir do |root|
      snapshot = fresh_snapshot_file(root)
      called = false
      with_singleton_methods(O, capture_priority_command: ->(*) { called = true; flunk "must not execute" }) do
        assert_raises(ArgumentError) { O.run(snapshot, "ruby test/verification_portfolio_33_test.rb --seed 33") }
        refute called
      end
    end
  end

  def test_run_rejects_stale_snapshot_and_stale_draft_before_capture
    Dir.mktmpdir do |root|
      stale_snapshot = fresh_snapshot_file(root, captured_at: "2025-01-01T00:00:00Z")
      called = false
      head = clean_head_stub
      with_singleton_methods(R, clean_head!: -> { head }) do
        with_singleton_methods(O, capture_priority_command: ->(*) { called = true; flunk "must not execute" }) do
          assert_raises(ArgumentError) { O.run(stale_snapshot, "rf33_portfolio") }
          refute called
        end
      end

      snapshot = fresh_snapshot_file(root)
      plans = P.plans
      altered = Marshal.load(Marshal.dump(plans))
      altered.fetch("priority_drafts").fetch("contracts").fetch("33.RF.33.C1")["property"] = "changed"
      with_singleton_methods(R, clean_head!: -> { head }) do
        with_singleton_methods(P, plans: -> { altered }) do
          with_singleton_methods(O, capture_priority_command: ->(*) { called = true; flunk "must not execute" }) do
            assert_raises(ArgumentError) { O.run(snapshot, "rf33_portfolio") }
            refute called
          end
        end
      end
    end
  end

  def test_run_rejects_changed_snapshot_after_execution
    Dir.mktmpdir do |root|
      snapshot = fresh_snapshot_file(root)
      make_capture = method(:passing_capture)
      fake_capture = lambda do |command_id, command, argv, source_path, environment|
        File.binwrite(snapshot, File.binread(snapshot) + " ")
        make_capture.call(command_id, command, argv, source_path, environment)
      end
      head = clean_head_stub
      with_tool_considered_tracked do
        with_singleton_methods(R, clean_head!: -> { head }) do
          with_singleton_methods(O, capture_priority_command: fake_capture) do
            error = assert_raises(ArgumentError) { O.run(snapshot, "rf33_portfolio") }
            assert_match(/snapshot input changed/, error.message)
          end
        end
      end
    end
  end

  def test_dirty_checkout_is_rejected_before_execution
    Dir.mktmpdir do |root|
      snapshot = fresh_snapshot_file(root)
      with_singleton_methods(R, clean_head!: -> { raise ArgumentError, "checkout must be clean" }) do
        with_singleton_methods(O, capture_priority_command: ->(*) { flunk "must not execute" }) do
          error = assert_raises(ArgumentError) { O.run(snapshot, "rf33_portfolio") }
          assert_match(/checkout must be clean/, error.message)
        end
      end
    end
  end

  def test_dirty_checkout_after_execution_is_rejected
    Dir.mktmpdir do |root|
      snapshot = fresh_snapshot_file(root)
      head = clean_head_stub
      checks = 0
      make_capture = method(:passing_capture)
      fake_capture = ->(*args) { make_capture.call(*args) }
      with_tool_considered_tracked do
        with_singleton_methods(R, clean_head!: lambda {
          checks += 1
          raise ArgumentError, "checkout must be clean after execution" if checks == 2

          head
        }) do
          with_singleton_methods(O, capture_priority_command: fake_capture) do
            error = assert_raises(ArgumentError) { O.run(snapshot, "rf33_portfolio") }
            assert_match(/checkout must be clean after execution/, error.message)
          end
        end
      end
    end
  end

  def test_cli_rejects_multiple_commands_and_arbitrary_command_text
    ruby = RbConfig.ruby
    tool = File.expand_path("../tools/assurance_priority_observe.rb", __dir__)
    snapshot = File.expand_path("../rails_formal/assurance/github_issue_state.json", __dir__)
    _, usage, usage_status = Open3.capture3(ruby, tool, snapshot, "rf33_portfolio", "rf36_effects_cli")
    assert_equal 2, usage_status.exitstatus
    assert_match(/Usage:/, usage)

    _, unknown, unknown_status = Open3.capture3(ruby, tool, snapshot, "ruby test/verification_portfolio_33_test.rb --seed 33")
    assert_equal 2, unknown_status.exitstatus
    assert_match(/unknown priority command ID/, unknown)
  end
end
