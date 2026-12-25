# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require "fileutils"

# The kernel replay wrapper is three-valued: a proof rejection is fatal, while
# an external-tool crash or timeout is UNKNOWN and must never be reported as a
# pass. These tests use a fake `lake` so they do not need Lean.
class KernelReplayClassificationTest < Minitest::Test
  SCRIPT = File.expand_path("../scripts/check_kernel_replay.sh", __dir__)

  def run_helper(exit_code)
    skip "bash is not available on this platform" if Gem.win_platform?

    Dir.mktmpdir("kernel-replay-test") do |dir|
      books = File.join(dir, "books")
      bin = File.join(dir, "bin")
      FileUtils.mkdir_p(books)
      FileUtils.mkdir_p(bin)
      lake = File.join(bin, "lake")
      File.write(lake, "#!/usr/bin/env bash\nexit \"$FAKE_LEANCHECKER_EXIT\"\n")
      FileUtils.chmod(0o755, lake)
      env = {
        "PATH" => "#{bin}#{File::PATH_SEPARATOR}#{ENV.fetch('PATH')}",
        "FAKE_LEANCHECKER_EXIT" => exit_code.to_s,
        "LEANCHECKER_TIMEOUT_SECONDS" => "5"
      }
      Open3.capture3(env, "bash", SCRIPT, "Books.TypeSoundness.Soundness", books)
    end
  end

  def test_proof_audit_uses_the_classifying_wrapper
    audit = File.read(File.expand_path("../scripts/audit_proofs.sh", __dir__), encoding: "utf-8")
    assert_includes audit, "check_kernel_replay.sh"
    assert_includes audit, "Books.TypeSoundness.Checker.Check.Check"
    refute_match(/lake env leanchecker Books\.TypeSoundness\.Soundness/, audit)
    assert_includes audit, 'kernel_replay="unknown"'
    assert_includes audit, "not counted as success"
  end

  def test_kernel_acceptance_passes
    _out, err, status = run_helper(0)
    assert_equal 0, status.exitstatus, err
  end

  def test_kernel_rejection_fails_closed
    _out, err, status = run_helper(1)
    assert_equal 1, status.exitstatus, err
    assert_includes err, "KERNEL REPLAY FAILED"
  end

  def test_segfault_is_unknown_not_success
    out, err, status = run_helper(139)
    assert_equal 2, status.exitstatus, err
    assert_includes err, "KERNEL REPLAY UNKNOWN"
    assert_includes err, "SIGSEGV"
    refute_includes out, "PASSED"
  end

  def test_timeout_is_unknown_not_success
    out, err, status = run_helper(124)
    assert_equal 2, status.exitstatus, err
    assert_includes err, "KERNEL REPLAY UNKNOWN"
    assert_includes err, "timed out"
    refute_includes out, "PASSED"
  end

  def test_tool_usage_error_is_unknown_not_success
    out, err, status = run_helper(2)
    assert_equal 2, status.exitstatus, err
    assert_includes err, "KERNEL REPLAY UNKNOWN"
    assert_includes err, "no verdict"
    refute_includes out, "PASSED"
  end

  def test_missing_tool_is_unknown_not_success
    _out, err, status = run_helper(127)
    assert_equal 2, status.exitstatus, err
    assert_includes err, "KERNEL REPLAY UNKNOWN"
    assert_includes err, "not found"
  end
end
