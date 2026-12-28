# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"
require_relative "../lib/rails_formal/gen_matcher_recursive"

class GenMatcherRecursiveTest < Minitest::Test
  CLASS_DEF = <<~'RUBY'
    class SumDownMatcher
      include RSpec::Matchers::Composable

      def initialize(limit)
        @limit = limit
      end

      def sum_down(n)
        return 0 if n <= 0
        n + sum_down(n - 1)
      end

      def matches?(actual)
        sum_down(actual) <= @limit
      end

      def failure_message
        "expected sum_down <= #{@limit}"
      end
    end
  RUBY

  GOOD_MATCHER_SOURCE = CLASS_DEF

  COMPOUND_SOURCE = CLASS_DEF + <<~'RUBY'
    m1 = SumDownMatcher.new(10)
    m2 = SumDownMatcher.new(20)
    m3 = SumDownMatcher.new(1)
    expect(3).to m1.and(m2)
    expect(3).to m1.or(m3)
    expect(3).to (m1 & m2) | m3
    expect(3).to m1.and(m2.or(m3))
  RUBY

  BAD_PLUS_SOURCE = <<~'RUBY'
    class BadPlusMatcher
      def initialize(limit)
        @limit = limit
      end

      def bad_rec(n)
        return 0 if n <= 0
        n + bad_rec(n + 1)
      end

      def matches?(actual)
        bad_rec(actual) <= @limit
      end

      def failure_message
        "expected bad_rec <= #{@limit}"
      end
    end
  RUBY

  BAD_SAME_SOURCE = <<~'RUBY'
    class BadSameMatcher
      def initialize(limit)
        @limit = limit
      end

      def bad_rec(n)
        return 0 if n <= 0
        n + bad_rec(n)
      end

      def matches?(actual)
        bad_rec(actual) <= @limit
      end

      def failure_message
        "expected bad_rec <= #{@limit}"
      end
    end
  RUBY

  IMPURE_FAILURE_MESSAGE_SOURCE = <<~'RUBY'
    class ImpureMessageMatcher
      def initialize(limit)
        @limit = limit
      end

      def sum_down(n)
        return 0 if n <= 0
        n + sum_down(n - 1)
      end

      def matches?(actual)
        sum_down(actual) <= @limit
      end

      def failure_message
        @limit += 1
        "expected sum_down <= #{@limit}"
      end
    end
  RUBY

  def analyze(source, dir: nil)
    RailsFormal::GenMatcherRecursive.analyze(source, path: "matcher.rb", dir: dir)
  end

  def assert_unknown_boundary(report)
    assert_equal "unknown", report["whole_program"]
    assert_equal "unknown", report["dispatch"]
    assert_equal "unknown", report["arbitrary_matcher_equivalence"]
  end

  def assert_no_forbidden_lean(text)
    refute_match(/\bsorry\b/, text)
    refute_match(/\badmit\b/, text)
    refute_match(/\bnative_decide\b/, text)
  end

  def rspec_context
    Object.new.extend(RSpec::Matchers)
  end

  def load_matcher_class
    if Object.const_defined?(:SumDownMatcher, false)
      Object.send(:remove_const, :SumDownMatcher)
    end
    eval(GOOD_MATCHER_SOURCE, TOPLEVEL_BINDING, "w81_sum_down_matcher.rb") # rubocop:disable Security/Eval
    SumDownMatcher
  end

  def test_decreasing_recursion_pure_failure_message_and_rspec_closed_form_agree
    Dir.mktmpdir do |dir|
      report = analyze(GOOD_MATCHER_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      assert_equal 1, report.fetch("matchers").length
      row = report.fetch("matchers").first
      assert_equal "SumDownMatcher", row["name"]
      assert_equal "class", row["kind"]
      assert_equal "proved", row["status"], row["reason"].to_s
      assert_equal "proved", row["termination"]
      assert_equal "sum_down", row.dig("helper", "name")
      assert_equal 1, row.dig("helper", "step")
      assert_equal 1, row.dig("helper", "prism_step")
      assert_equal 1, row.dig("helper", "yarv_step")
      assert_equal true, row.dig("helper", "prism_base_case")
      assert_equal true, row.dig("helper", "yarv_base_case")
      assert_equal true, row.dig("failure_message", "prism", "failure_message", "pure")
      assert_equal true, row.dig("failure_message", "yarv", "failure_message", "pure")

      cert = row.fetch("certificate")
      assert_equal "proved", cert["status"]
      cert_path = File.join(dir, cert["file"])
      assert File.file?(cert_path)
      lean = File.read(cert_path, encoding: "UTF-8")
      assert_no_forbidden_lean(lean)
      assert_includes lean, "theorem helper_terms_1"
      assert_includes lean, "theorem closed_form_1"
      assert_includes lean, "theorem failure_pure_1"
    end

    klass = load_matcher_class
    context = rspec_context
    limit = 10
    (-2..10).each do |n|
      matcher = klass.new(limit)
      actual_sum = matcher.sum_down(n)
      expected_sum = n <= 0 ? 0 : n * (n + 1) / 2
      assert_equal expected_sum, actual_sum, "sum_down(#{n})"
      expected = expected_sum <= limit
      assert_equal expected, matcher.matches?(n), "matches?(#{n})"
      if n.positive?
        assert_equal (n * (n + 1) / 2 <= limit), expected, "closed form at #{n}"
      end
      fresh = klass.new(limit)
      if expected
        context.expect(n).to fresh
      else
        context.expect(n).not_to fresh
      end
    end
  end

  def test_compound_matcher_lean_proofs_match_real_rspec
    Dir.mktmpdir do |dir|
      report = analyze(COMPOUND_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      rows = report.fetch("matchers")
      assert_equal 5, rows.length
      class_row = rows.find { |r| r["kind"] == "class" }
      refute_nil class_row
      assert_equal "proved", class_row["status"], class_row["reason"].to_s

      compounds = rows.select { |r| r["kind"] == "compound" }
      assert_equal 4, compounds.length
      compounds.each do |row|
        assert_equal "proved", row["status"], "#{row['name']}: #{row['reason']}"
        assert_equal "proved", row["de_morgan"]
        assert_equal "proved", row.dig("certificate", "status")
        path = File.join(dir, row.dig("certificate", "file"))
        assert File.file?(path), path
        lean = File.read(path, encoding: "UTF-8")
        assert_no_forbidden_lean(lean)
        assert_includes lean, "theorem compound_de_morgan_"
      end
      # Expectation shape: .and, .or, (&) | and nested .and(.or).
      assert_equal [10, 20], compounds[0].fetch("leaves").map { |l| l["args"].first }
      assert_equal [10, 1], compounds[1].fetch("leaves").map { |l| l["args"].first }
      assert_equal [10, 20, 1], compounds[2].fetch("leaves").map { |l| l["args"].first }
      assert_equal [10, 20, 1], compounds[3].fetch("leaves").map { |l| l["args"].first }
      assert_equal true, compounds[3].fetch("leaves").all? { |l| l["class"] == "SumDownMatcher" }
    end

    klass = load_matcher_class
    context = rspec_context
    m1 = klass.new(10)
    m2 = klass.new(20)
    m3 = klass.new(1)

    context.expect(3).to m1.and(m2)
    context.expect(3).to m1.or(m3)
    context.expect(3).to((m1 & m2) | m3)
    context.expect(3).to m1.and(m2.or(m3))

    assert m1.matches?(3) && m2.matches?(3)
    assert m1.matches?(3) || m3.matches?(3)
    assert((m1.matches?(3) && m2.matches?(3)) || m3.matches?(3))
    assert m1.matches?(3) && (m2.matches?(3) || m3.matches?(3))
  end

  def test_non_decreasing_recursion_is_rejected_as_unknown
    [
      [BAD_PLUS_SOURCE, "BadPlusMatcher", 1],
      [BAD_SAME_SOURCE, "BadSameMatcher", 0]
    ].each do |source, name, delta|
      Dir.mktmpdir do |dir|
        report = analyze(source, dir: dir)
        assert_unknown_boundary(report)
        row = report.fetch("matchers").first
        assert_equal name, row["name"]
        assert_equal "unknown", row["status"]
        assert_equal "unknown", row["termination"]
        assert_equal "non_decreasing_recursion", row["reason"]
        assert_equal [delta], row["prism_delta"]
        assert_equal [delta], row["yarv_delta"]
        assert_nil row["certificate"]
        assert_empty Dir.glob(File.join(dir, "*.lean"))
      end
    end
  end

  def test_impure_failure_message_is_rejected_as_unknown
    Dir.mktmpdir do |dir|
      report = analyze(IMPURE_FAILURE_MESSAGE_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      row = report.fetch("matchers").first
      assert_equal "ImpureMessageMatcher", row["name"]
      assert_equal "proved", row["termination"]
      assert_equal "unknown", row["status"]
      assert_equal "impure_failure_message", row["reason"]
      assert_equal false, row.dig("failure_message", "prism", "failure_message", "pure")
      assert_includes row.dig("failure_message", "prism", "failure_message", "impurities"),
                      "ivar_write:@limit"
      assert_equal false, row.dig("failure_message", "yarv", "failure_message", "pure")
      assert_includes row.dig("failure_message", "yarv", "failure_message", "impure_ops"),
                      "setinstancevariable"
      assert_nil row["certificate"]
      assert_empty Dir.glob(File.join(dir, "*.lean"))
    end
  end

  def test_tampered_generated_lean_is_rejected
    Dir.mktmpdir do |dir|
      report = analyze(GOOD_MATCHER_SOURCE, dir: dir)
      row = report.fetch("matchers").first
      assert_equal "proved", row["status"]
      cert_path = File.join(dir, row.dig("certificate", "file"))
      original = File.read(cert_path, encoding: "UTF-8")
      tampered = original.sub("2 * sumDown n = n * (n + 1)", "2 * sumDown n = n * (n + 2)")
      refute_equal original, tampered
      verdict = RailsFormal::GenAudit.verify(dir, "tampered_matcher.lean", tampered)
      assert_equal "unknown", verdict["status"], verdict["diagnostic"].to_s
      refute_nil verdict["diagnostic"]
    end
  end

  def test_cli_exit_codes_report_boundary_and_lean_outputs
    root = File.expand_path("..", __dir__)
    tool = File.join(root, "tools", "gen_matcher_recursive.rb")
    Dir.mktmpdir do |dir|
      good_input = File.join(dir, "good.rb")
      File.binwrite(good_input, GOOD_MATCHER_SOURCE)
      good_out = File.join(dir, "good_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, good_input, good_out)
      assert_equal 0, status.exitstatus, out + err
      report = JSON.parse(File.binread(File.join(good_out, "report.json")))
      assert_unknown_boundary(report)
      assert_equal ["proved"], report.fetch("matchers").map { |m| m["status"] }
      assert File.file?(File.join(good_out, report.dig("matchers", 0, "certificate", "file")))
      assert_equal report.fetch("matchers"),
                   JSON.parse(out).fetch("matchers")

      bad_input = File.join(dir, "bad.rb")
      File.binwrite(bad_input, BAD_PLUS_SOURCE)
      bad_out = File.join(dir, "bad_out")
      _out, err, status = Open3.capture3(RbConfig.ruby, tool, bad_input, bad_out)
      assert_equal 1, status.exitstatus, err
      bad_report = JSON.parse(File.binread(File.join(bad_out, "report.json")))
      assert_unknown_boundary(bad_report)
      assert_equal "unknown", bad_report.fetch("matchers").first["status"]
      assert_equal "non_decreasing_recursion", bad_report.fetch("matchers").first["reason"]

      _out, _err, bad_args = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, bad_args.exitstatus
      _out, _err, missing = Open3.capture3(
        RbConfig.ruby, tool, File.join(dir, "missing.rb"), good_out
      )
      assert_equal 2, missing.exitstatus
    end
  end

  def test_lean_module_contains_required_theorems_without_forbidden_constructs
    path = File.expand_path("../Rails/GenMatcherRecursive.lean", __dir__)
    source = File.read(path, encoding: "UTF-8")
    assert_no_forbidden_lean(source)
    %w[
      sumDown_closed_form
      decreasing_rec_terminates
      non_decreasing_rec_diverges
      compound_matcher_de_morgan
      pure_failure_message_noninterference
    ].each do |theorem|
      assert_match(/theorem\s+#{theorem}\b/, source)
    end
  end
end
