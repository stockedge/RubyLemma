# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class ML50PaymentSummaryTest < Minitest::Test
  TOOL = File.expand_path("../tools/ml50_payment_summary.rb", __dir__)

  def test_boundary_projection_uses_the_observed_rows_and_rejects_private_or_incomplete_values
    require_relative "../tools/ml50_payment_summary"
    rows = (0..3).to_a.product([750, 751]).map { |role, amount| [role, amount, 0, 0, 78, 0] }
    rows.last[4] = 77
    assert_equal 77, PaymentSummary.fee_boundary(rows).fetch(:at_751).last.fetch(4)
    assert_raises(ArgumentError) { PaymentSummary.fee_boundary(rows.take(7)) }
    rows.last[4] = "private-marker"
    assert_raises(ArgumentError) { PaymentSummary.fee_boundary(rows) }
  end

  def test_untrusted_arguments_and_missing_runtime_are_not_echoed
    Dir.mktmpdir("private-marker") do |dir|
      bad = File.join(dir, "sensitive-marker")
      [["sensitive-marker", 2], ["W95.2.python", 1]].each do |id, code|
        out, err, status = Open3.capture3({ "ML50_DOGFOOD_PYTHON" => bad }, RbConfig.ruby, TOOL, id, dir)
        assert_equal code, status.exitstatus
        assert_empty err
        refute_match(/marker|#{Regexp.escape(dir)}/, out)
        result = JSON.parse(out)
        assert_equal "error", result.fetch("status")
        refute result.fetch("close_allowed")
        refute result.key?("executed")
        refute result.key?("fee_boundary")
      end
    end
  end

  %w[ruby rust python kotlin].each do |language|
    define_method("test_#{language}_summary") do
      Dir.mktmpdir("private-marker") do |dir|
        id = "W95.2.#{language}"
        out, err, status = Open3.capture3(RbConfig.ruby, TOOL, id, dir)
        assert status.success?, "#{err} #{out}"
        assert_empty err
        refute_match(/marker|[\\\/]|\.exe|\.rb|\.py\b|@|[a-f0-9]{64}/i, out)
        report = JSON.parse(out)
        assert_equal id, report.fetch("task")
        assert_equal ["tested", 3008, 3008, 0], report.fetch_values("status", "domain_size", "executed", "failures")
        assert_equal "W95.7", report.fetch("contract")
        boundary = report.fetch("fee_boundary")
        assert_equal [3004, 4], boundary.fetch_values("shared_domain_rows", "payment_only_rows")
        assert_equal report.fetch("executed"), boundary.fetch("shared_domain_rows") + boundary.fetch("payment_only_rows")
        assert_equal "range_error", boundary.fetch("w191_expected_at_751")
        assert_equal "not_run", boundary.fetch("w191_execution")
        assert_equal [[0, 750, 0, 0, 78, 0], [1, 750, 1, 0, 78, 0],
                      [2, 750, 1, 1, 78, 828], [3, 750, 0, 0, 78, 0]], boundary.fetch("at_750")
        assert_equal (0..3).map { |role| [role, 751, 0, 0, 78, 0] }, boundary.fetch("at_751")
        assert_equal language == "ruby" ? [[1, 251], [0, 375]] : [[1, 250]], report.fetch("mutation_inputs")
        if language == "ruby"
          assert_equal 4096, report.fetch("random_calls")
        else
          assert_nil report.fetch("random_calls")
        end
        assert_equal "unknown", report.fetch("runtime_equivalence")
        assert_equal "not_run", report.fetch("ci")
        refute report.fetch("close_allowed")
        assert_operator report.fetch("local_elapsed_ms"), :>, 0
        records = Dir.glob(File.join(dir, "*", "run.json"))
        assert_equal 2, records.size
        records.each { |path| assert_equal "executed", JSON.parse(File.binread(path)).fetch("result") }
      end
    end
  end
end
