# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "json"

class ML50SQLiteComparisonTest < Minitest::Test
  COMMAND = [ENV.fetch("PYTHON_BIN", "python3"), "-I", File.expand_path("../tools/ml50_sqlite_compare.py", __dir__)].freeze

  def test_missing_build_keeps_all_cases
    out, err, status = Open3.capture3(*COMMAND, File.join(__dir__, "absent.dll"))
    assert_equal 1, status.exitstatus, err
    report = JSON.parse(out)
    refute report.fetch("independent_holdout")
    assert_equal 8, report.fetch("denominator")
    assert_equal 4, report.fetch("unknown")
    assert_nil report.fetch("proof_reuse")
    report.fetch("runs").each do |run|
      assert_equal 2, run.fetch("denominator")
      assert_equal run.fetch("method") == "model" ? 2 : 0, run.fetch("matched")
      assert_operator run.fetch("elapsed_ms"), :>=, 0
    end
  end

  def test_timeout_and_wrong_answer_have_different_accounting
    code = <<~PY
      import json, runpy, sys
      run = runpy.run_path(sys.argv[1])["run"]
      request = json.dumps({"sql": "SELECT abs(?)", "inputs": [-7, 8]}).encode()
      args = ("model", "python", None, None, request, [{"integer": 7}, {"integer": 9}])
      wrong = run(*args)
      run.__globals__["SECONDS"] = 0
      print(json.dumps([wrong, run(*args)]))
    PY
    out, err, status = Open3.capture3(*COMMAND.take(2), "-c", code, COMMAND.last)
    assert status.success?, err
    wrong, timeout = JSON.parse(out)
    assert_equal [2, 1, 1, 0], wrong.values_at("denominator", "matched", "mismatches", "unknown")
    assert_equal [2, 0, 0, 2], timeout.values_at("denominator", "matched", "mismatches", "unknown")
    assert_includes timeout.fetch("blocked"), "timed out"
  end

  def test_help_and_unexpected_argument
    out, _, status = Open3.capture3(*COMMAND, "--help")
    assert status.success?
    assert_includes out, "DLL"
    out, _, status = Open3.capture3(*COMMAND, "--holdout")
    assert_equal 2, status.exitstatus
    assert_empty out
  end
end
