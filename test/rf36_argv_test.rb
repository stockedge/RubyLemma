# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "rbconfig"
require "open3"
require "digest"
require_relative "../tools/rails_formal"

class Rf36ArgvTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  QUINT_REPLAY_FIXTURE = "test/fixtures/counterexamples/99e3096660d2e3f24644c543.json"

  def test_windows_npm_quint_minimization_output_replays_in_rails
    skip "Windows npm shim integration is Windows-only" unless Gem.win_platform?

    quint = ENV.fetch("QUINT_BIN", File.join(ROOT, "tools/quint/node_modules/.bin/quint.cmd"))
    skip "Quint npm shim is unavailable" unless File.file?(quint)
    skip "Quint npm shim is not the installed standard package" unless system(quint, "--version", out: File::NULL, err: File::NULL)

    fixture = JSON.parse(File.read(File.join(ROOT, QUINT_REPLAY_FIXTURE), encoding: "utf-8"))
    Dir.mktmpdir("rf36-argv-") do |directory|
      input = File.join(directory, "counterexample.json")
      minimized = File.join(directory, "minimized.json")
      original_trace_path = File.join(directory, "original.itf.json")
      stdout, stderr, status = RailsFormalCLI.capture(
        [quint, "run", fixture.dig("model", "path"), "--backend=typescript", "--invariant",
         fixture.fetch("property"), "--max-steps", "5", "--max-samples", "50", "--seed",
         "7", "--out-itf", original_trace_path], chdir: ROOT, timeout: 30
      )
      assert_equal 1, status, "Quint should exit one for its model violation: #{(stdout + stderr).lines.last(12).join}"
      original_trace = JSON.parse(File.read(original_trace_path, encoding: "utf-8"))
      assert_equal "violation", original_trace.dig("#meta", "status")
      assert_equal 4, original_trace.fetch("states").length
      fixture["trace"] = original_trace
      fixture["seed"] = "7"
      fixture["trace_sha256"] = RailsFormalCLI.counterexample_trace_digest(original_trace)
      fixture["minimization"] = { "status" => "not_attempted" }
      fixture["replay"] = { "status" => "not_run" }
      fixture["regression"] = { "status" => "not_promoted" }
      File.write(input, JSON.generate(fixture))

      assert_equal 0, RailsFormalCLI.minimize_counterexample([
        "--root", ROOT, "--input", input, "--output", minimized, "--strategy", "quint-bounded",
        "--quint-bin", quint, "--max-samples", "50", "--seed", "7", "--timeout", "30"
      ])

      result = JSON.parse(File.read(minimized, encoding: "utf-8"))
      assert_equal "bounded_reduced", result.dig("minimization", "status")
      assert_operator result.dig("minimization", "retained_state_count"), :<,
        result.dig("minimization", "original_state_count")
      assert_equal "violation", result.dig("trace", "#meta", "status")

      trace_path = File.join(directory, "minimized.itf.json")
      File.write(trace_path, JSON.generate(result.fetch("trace")))
      report_path = File.join(directory, "replay.json")
      replay_script = File.join(ROOT, "tools/replay_quint_trace.rb")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, replay_script, "--report", report_path, "--trace", trace_path, "--total", fixture.fetch("total_days").to_s,
        "--model", File.join(ROOT, fixture.dig("model", "path")), chdir: ROOT
      )
      assert status.success?, "live replay failed (exit #{status.exitstatus}): #{stderr.lines.last(12).join}"
      replay = JSON.parse(File.read(report_path))
      assert_equal "executed", replay.fetch("status")
      assert_equal "live_rails_sqlite", replay.fetch("provenance")
      assert_equal "live_execution", replay.fetch("evidence_kind")
      assert_equal Digest::SHA256.file(trace_path).hexdigest, replay.fetch("trace_sha256")
      assert_equal fixture.dig("model", "sha256"), replay.fetch("model_sha256")
      states = result.fetch("trace").fetch("states")
      assert_equal 3, states.length
      used = states.drop(1).map { |state| Integer(state.fetch("used").fetch("#bigint")) }
      assert_equal used, replay.fetch("steps").map { |step| step.fetch("used") }
      assert_operator used.last, :>, 0
      assert_equal used.last, replay.dig("result", "used")
      assert_equal "rails_replayed", replay.fetch("result").fetch("result")
      assert_equal result.fetch("trace").fetch("states").length - 1, replay.fetch("step_count")
    end
  end

  def test_existing_minimized_quint_trace_replays_in_rails
    fixture = JSON.parse(File.read(File.join(ROOT, QUINT_REPLAY_FIXTURE), encoding: "utf-8"))
    Dir.mktmpdir("rf36-replay-") do |directory|
      trace_path = File.join(directory, "minimized.itf.json")
      File.write(trace_path, JSON.generate(fixture.fetch("trace")))
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/replay_quint_trace.rb"), "--trace", trace_path,
        "--total", fixture.fetch("total_days").to_s,
        "--model", File.join(ROOT, fixture.dig("model", "path")), chdir: ROOT
      )
      assert status.success?, "live replay failed (exit #{status.exitstatus}): #{stderr.lines.last(12).join}"
      result_line = stdout.lines.reverse.find { |line| line.start_with?("{") && line.include?("rails_replayed") }
      refute_nil result_line, "live replay did not report rails_replayed"
      replay = JSON.parse(result_line)
      assert_equal "rails_replayed", replay.fetch("result")
      assert_equal fixture.fetch("trace").fetch("states").length - 1, replay.fetch("steps")
    end
  end
end
