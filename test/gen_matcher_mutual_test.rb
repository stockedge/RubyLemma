# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"
require_relative "../lib/rails_formal/gen_matcher_mutual"

class GenMatcherMutualTest < Minitest::Test
  CLASS_DEF = <<~'RUBY'
    class EvenOddMatcher
      include RSpec::Matchers::Composable

      def initialize(limit)
        @limit = limit
      end

      def even_m(n)
        return true if n <= 0
        odd_m(n - 1)
      end

      def odd_m(n)
        if n <= 0
          false
        else
          even_m(n - 1)
        end
      end

      def matches?(actual)
        even_m(actual)
      end

      def description
        "even parity (limit #{@limit})"
      end

      def failure_message_when_negated
        "expected an odd number above #{@limit}"
      end
    end
  RUBY

  GOOD_MATCHER_SOURCE = CLASS_DEF

  COMPOUND_SOURCE = CLASS_DEF + <<~'RUBY'
    m1 = EvenOddMatcher.new(0)
    m2 = EvenOddMatcher.new(1)
    m3 = EvenOddMatcher.new(2)
    expect(2).to (m1.and(m2)).or(m3)
    expect(3).not_to (m1.and(m2)).or(m3)
    expect(2).to m1.and(m2.or(m3))
    expect(3).not_to ((m1 & m2) | m3)
    expect(2).to m1.and(m2.and(m3.or(m3)))
  RUBY

  BAD_PLUS_MUTUAL_SOURCE = <<~'RUBY'
    class BadPlusMutualMatcher
      def initialize(limit)
        @limit = limit
      end

      def even_m(n)
        return true if n <= 0
        odd_m(n + 1)
      end

      def odd_m(n)
        return false if n <= 0
        even_m(n + 1)
      end

      def matches?(actual)
        even_m(actual)
      end

      def description
        "bad plus mutual"
      end
    end
  RUBY

  BAD_SAME_MUTUAL_SOURCE = <<~'RUBY'
    class BadSameMutualMatcher
      def initialize(limit)
        @limit = limit
      end

      def even_m(n)
        return true if n <= 0
        odd_m(n)
      end

      def odd_m(n)
        return false if n <= 0
        even_m(n)
      end

      def matches?(actual)
        even_m(actual)
      end

      def description
        "bad same mutual"
      end
    end
  RUBY

  IMPURE_DESCRIPTION_SOURCE = <<~'RUBY'
    class ImpureDescriptionMatcher
      def initialize(limit)
        @limit = limit
      end

      def even_m(n)
        return true if n <= 0
        odd_m(n - 1)
      end

      def odd_m(n)
        return false if n <= 0
        even_m(n - 1)
      end

      def matches?(actual)
        even_m(actual)
      end

      def description
        @limit += 1
        "impure description"
      end
    end
  RUBY

  IMPURE_NEGATED_MESSAGE_SOURCE = <<~'RUBY'
    class ImpureNegatedMessageMatcher
      def initialize(limit)
        @limit = limit
      end

      def even_m(n)
        return true if n <= 0
        odd_m(n - 1)
      end

      def odd_m(n)
        return false if n <= 0
        even_m(n - 1)
      end

      def matches?(actual)
        even_m(actual)
      end

      def failure_message_when_negated
        @limit += 1
        "impure negated message"
      end
    end
  RUBY

  DYNAMIC_DISPATCH_SOURCE = <<~'RUBY'
    class DynamicDispatchMatcher
      def initialize(limit)
        @limit = limit
      end

      def even_m(n)
        return true if n <= 0
        odd_m(n - 1)
      end

      def odd_m(n)
        return false if n <= 0
        even_m(n - 1)
      end

      def matches?(actual)
        send(:even_m, actual)
      end

      def description
        "dynamic dispatch"
      end
    end
  RUBY

  def analyze(source, dir: nil)
    RailsFormal::GenMatcherMutual.analyze(source, path: "matcher.rb", dir: dir)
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
    Object.send(:remove_const, :EvenOddMatcher) if Object.const_defined?(:EvenOddMatcher, false)
    eval(GOOD_MATCHER_SOURCE, TOPLEVEL_BINDING, "w87_even_odd_matcher.rb") # rubocop:disable Security/Eval
    EvenOddMatcher
  end

  def test_positive_mutual_recursion_with_pure_hooks_and_rspec_runtime
    Dir.mktmpdir do |dir|
      report = analyze(GOOD_MATCHER_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      assert_equal 1, report.fetch("matchers").length
      row = report.fetch("matchers").first
      assert_equal "EvenOddMatcher", row["name"]
      assert_equal "class", row["kind"]
      assert_equal "proved", row["status"], row["reason"].to_s
      assert_equal "proved", row["termination"]
      assert_equal %w[even_m odd_m], row["helper_names"]

      helpers = row.fetch("helpers")
      assert_equal 2, helpers.length
      assert_equal helpers, row["mutual_helpers"]
      assert_equal "even_m", helpers[0]["name"]
      assert_equal "odd_m", helpers[0]["target"]
      assert_equal 1, helpers[0]["step"]
      assert_equal(-1, helpers[0]["prism_delta"])
      assert_equal(-1, helpers[0]["yarv_delta"])
      assert_equal true, helpers[0]["prism_base_case"]
      assert_equal true, helpers[0]["yarv_base_case"]
      assert_equal "odd_m", helpers[1]["name"]
      assert_equal "even_m", helpers[1]["target"]
      assert_equal true, helpers[1]["prism_base_case"]
      assert_equal true, helpers[1]["yarv_base_case"]

      assert_equal true, row.dig("hooks", "prism", "description", "pure")
      assert_equal true, row.dig("hooks", "prism", "failure_message_when_negated", "pure")
      assert_equal true, row.dig("hooks", "yarv", "description", "pure")
      assert_equal true, row.dig("hooks", "yarv", "failure_message_when_negated", "pure")
      assert_equal true, row.dig("description", "prism", "pure")
      assert_equal true, row.dig("description", "yarv", "pure")

      cert = row.fetch("certificate")
      assert_equal "proved", cert["status"]
      cert_path = File.join(dir, cert["file"])
      assert File.file?(cert_path)
      lean = File.read(cert_path, encoding: "UTF-8")
      assert_no_forbidden_lean(lean)
      assert_includes lean, "theorem helper_total_1_even_m"
      assert_includes lean, "theorem mutual_base_terminates_1"
      assert_includes lean, "theorem description_pure_1"
      assert_includes lean, "mutual"
    end

    klass = load_matcher_class
    context = rspec_context
    (-6..8).each do |n|
      matcher = klass.new(5)
      expected_even = n <= 0 ? true : (n % 2 == 0)
      expected_odd = n <= 0 ? false : (n % 2 == 1)
      assert_equal expected_even, matcher.even_m(n), "even_m(#{n})"
      assert_equal expected_odd, matcher.odd_m(n), "odd_m(#{n})"
      assert_equal expected_even, matcher.matches?(n), "matches?(#{n})"
      fresh = klass.new(5)
      if expected_even
        context.expect(n).to fresh
      else
        context.expect(n).not_to fresh
      end
    end
    assert_equal true, klass.new(0).even_m(0)
    assert_equal false, klass.new(0).odd_m(0)
    assert_equal false, klass.new(0).even_m(1)
    assert_equal true, klass.new(0).odd_m(1)
    assert_equal true, klass.new(0).even_m(-3)
    assert_equal false, klass.new(0).odd_m(-3)
  end

  def test_nested_compound_boolean_algebra_matches_rspec
    Dir.mktmpdir do |dir|
      report = analyze(COMPOUND_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      rows = report.fetch("matchers")
      assert_equal 6, rows.length
      class_row = rows.find { |r| r["kind"] == "class" }
      refute_nil class_row
      assert_equal "proved", class_row["status"], class_row["reason"].to_s

      compounds = rows.select { |r| r["kind"] == "compound" }
      assert_equal 5, compounds.length
      compounds.each do |row|
        assert_equal "proved", row["status"], "#{row['name']}: #{row['reason']}"
        assert_equal "proved", row["de_morgan"]
        assert_equal "proved", row.dig("certificate", "status")
        path = File.join(dir, row.dig("certificate", "file"))
        assert File.file?(path), path
        lean = File.read(path, encoding: "UTF-8")
        assert_no_forbidden_lean(lean)
        assert_includes lean, "theorem compound_distributive_"
        assert_includes lean, "theorem compound_negation_"
        assert_includes lean, "theorem compound_expect_"
      end
      assert_equal true, compounds.all? { |r| r.fetch("leaves").all? { |l| l["class"] == "EvenOddMatcher" } }
      assert_equal 3, compounds[0].fetch("leaves").length
      assert_equal 3, compounds[1].fetch("leaves").length
      assert_equal 3, compounds[2].fetch("leaves").length
      assert_equal 3, compounds[3].fetch("leaves").length
      assert_equal 4, compounds[4].fetch("leaves").length
    end

    klass = load_matcher_class
    context = rspec_context
    m1 = klass.new(0)
    m2 = klass.new(1)
    m3 = klass.new(2)
    context.expect(2).to (m1.and(m2)).or(m3)
    context.expect((m1.and(m2)).or(m3).matches?(3)).to context.be(false)
    context.expect(2).to m1.and(m2.or(m3))
    context.expect(((m1 & m2) | m3).matches?(3)).to context.be(false)
    context.expect(2).to m1.and(m2.and(m3.or(m3)))
  end

  def test_impure_description_hook_is_rejected_as_unknown
    Dir.mktmpdir do |dir|
      report = analyze(IMPURE_DESCRIPTION_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      row = report.fetch("matchers").first
      assert_equal "ImpureDescriptionMatcher", row["name"]
      assert_equal "proved", row["termination"]
      assert_equal "unknown", row["status"]
      assert_equal "impure_description_hook", row["reason"]
      assert_equal false, row.dig("description", "prism", "pure")
      assert_includes row.dig("description", "prism", "impurities"), "ivar_write:@limit"
      assert_equal false, row.dig("description", "yarv", "pure")
      assert_includes row.dig("description", "yarv", "impure_ops"), "setinstancevariable"
      assert_nil row["certificate"]
      assert_empty Dir.glob(File.join(dir, "*.lean"))
    end
  end

  def test_impure_failure_message_when_negated_is_rejected_as_unknown
    Dir.mktmpdir do |dir|
      report = analyze(IMPURE_NEGATED_MESSAGE_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      row = report.fetch("matchers").first
      assert_equal "ImpureNegatedMessageMatcher", row["name"]
      assert_equal "proved", row["termination"]
      assert_equal "unknown", row["status"]
      assert_equal "impure_failure_message_when_negated", row["reason"]
      assert_equal false,
                   row.dig("hooks", "prism", "failure_message_when_negated", "pure")
      assert_equal false,
                   row.dig("hooks", "yarv", "failure_message_when_negated", "pure")
      assert_nil row["certificate"]
      assert_empty Dir.glob(File.join(dir, "*.lean"))
    end
  end

  def test_non_decreasing_mutual_recursion_is_rejected_as_unknown
    [
      [BAD_PLUS_MUTUAL_SOURCE, "BadPlusMutualMatcher", [1, 1]],
      [BAD_SAME_MUTUAL_SOURCE, "BadSameMutualMatcher", [0, 0]]
    ].each do |source, name, deltas|
      Dir.mktmpdir do |dir|
        report = analyze(source, dir: dir)
        assert_unknown_boundary(report)
        row = report.fetch("matchers").first
        assert_equal name, row["name"]
        assert_equal "unknown", row["status"]
        assert_equal "unknown", row["termination"]
        assert_equal "non_decreasing_recursion", row["reason"]
        assert_equal deltas, row["prism_delta"]
        assert_equal deltas, row["yarv_delta"]
        assert_equal({"even_m" => deltas[0], "odd_m" => deltas[1]}, row["prism_deltas"])
        assert_equal({"even_m" => deltas[0], "odd_m" => deltas[1]}, row["yarv_deltas"])
        assert_nil row["certificate"]
        assert_empty Dir.glob(File.join(dir, "*.lean"))
      end
    end
  end

  def test_dynamic_dispatch_is_rejected_as_unknown
    Dir.mktmpdir do |dir|
      report = analyze(DYNAMIC_DISPATCH_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      row = report.fetch("matchers").first
      assert_equal "DynamicDispatchMatcher", row["name"]
      assert_equal "unknown", row["status"]
      assert_equal "dynamic_dispatch", row["reason"]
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
      tampered = original.sub("v = (if n ≤ 0 then true else decide (n.toNat % 2 = 0))",
                              "v = (if n ≤ 0 then false else decide (n.toNat % 2 = 1))")
      refute_equal original, tampered
      verdict = RailsFormal::GenAudit.verify(dir, "tampered_mutual_matcher.lean", tampered)
      assert_equal "unknown", verdict["status"], verdict["diagnostic"].to_s
      refute_nil verdict["diagnostic"]
    end
  end

  def test_cli_exit_codes_report_boundary_and_lean_outputs
    root = File.expand_path("..", __dir__)
    tool = File.join(root, "tools", "gen_matcher_mutual.rb")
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
      assert_equal report.fetch("matchers"), JSON.parse(out).fetch("matchers")

      bad_input = File.join(dir, "bad.rb")
      File.binwrite(bad_input, BAD_PLUS_MUTUAL_SOURCE)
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
    path = File.expand_path("../Rails/GenMatcherMutual.lean", __dir__)
    source = File.read(path, encoding: "UTF-8").delete_prefix("\uFEFF")
    assert_no_forbidden_lean(source)
    %w[
      mutual_rec_terminates
      non_decreasing_mutual_diverges
      compound_and_or_distributive
      compound_negation_involutive
      description_hook_noninterference
      no_total_halting_decider_for_matchers
    ].each do |theorem|
      assert_match(/theorem\s+#{theorem}\b/, source)
    end
  end
end
