# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"
require "rbconfig"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"
require_relative "../lib/rails_formal/gen_matcher_chain"

class GenMatcherChainTest < Minitest::Test
  CLASS_SOURCE = <<~'RUBY'
    class W71NearMatcher
      def initialize(target, tol)
        @target = target
        @tol = tol
      end

      def within(tol)
        @tol = tol
        self
      end

      def matches?(actual)
        (actual - @target).abs <= @tol
      end

      def does_not_match?(actual)
        !matches?(actual)
      end
    end
  RUBY

  DEFINE_SOURCE = <<~'RUBY'
    RSpec::Matchers.define :w71_near_target do |target|
      @tol = 1

      chain :within do |tol|
        @tol = tol
      end

      match do |actual|
        (actual - 5).abs <= @tol
      end
    end
  RUBY

  UNSET_IVAR_SOURCE = <<~'RUBY'
    class W71UnsetTolMatcher
      def initialize(target)
        @target = target
      end

      def within(tol)
        @tol = tol
        self
      end

      def matches?(actual)
        (actual - @target).abs <= @tol.abs
      end
    end
  RUBY

  SIDE_EFFECT_SOURCE = <<~'RUBY'
    class W71SideEffectMatcher
      def initialize(target)
        @target = target
        @count = 0
      end

      def matches?(actual)
        @count += 1
        actual <= @target
      end
    end
  RUBY

  EXTERNAL_CALL_SOURCE = <<~'RUBY'
    class W71ExternalCallMatcher
      def initialize(target)
        @target = target
      end

      def matches?(actual)
        external_threshold(actual) <= @target
      end
    end
  RUBY

  LEAN_THEOREMS = %w[
    lowerExpr_sound
    lowerPred_sound
    unset_ivar_fails_closed
    chain_override_last_wins
    chain_disjoint_preserves
    matcher_pipeline_sound
  ].freeze

  def analyze(source, dir: nil)
    RailsFormal::GenMatcherChain.analyze(source, path: "matcher.rb", dir: dir)
  end

  def assert_unknown_boundary(report)
    assert_equal "unknown", report["whole_program"]
    assert_equal "unknown", report["dispatch"]
    assert_equal "unknown", report["arbitrary_matcher_equivalence"]
  end

  def rspec_context
    Object.new.extend(RSpec::Matchers)
  end

  def test_class_matcher_proved_and_runtime_equivalent
    Dir.mktmpdir do |dir|
      report = analyze(CLASS_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      matchers = report.fetch("matchers")
      assert_equal 1, matchers.length
      row = matchers.first
      assert_equal "W71NearMatcher", row["name"]
      assert_equal "class", row["kind"]
      assert_equal ["@target", "@tol"], row["ivars"]
      assert_equal ["within"], row["chains"]
      assert_empty row["unset_ivars"]
      assert_equal "proved", row["status"], row["reason"].to_s
      certificate = row.fetch("certificate")
      assert_equal "proved", certificate["status"]
      assert_equal "matcher_chain_0.lean", certificate["file"]
      assert File.file?(File.join(dir, certificate["file"]))
      forbidden = Array(certificate["axioms"]) - RailsFormal::Gen05::ALLOWED_AXIOMS
      assert_empty forbidden
    end

    eval(CLASS_SOURCE, TOPLEVEL_BINDING, "w71_near_matcher.rb") # rubocop:disable Security/Eval
    values = (-25..25).to_a
    target = 5
    tolerance = 3
    matcher = W71NearMatcher.new(target, tolerance)
    context = rspec_context

    values.each do |actual|
      expected = (actual - target).abs <= tolerance
      assert_equal expected, matcher.matches?(actual), "matches?(#{actual})"
      assert_equal !expected, matcher.does_not_match?(actual), "does_not_match?(#{actual})"
      if expected
        context.expect(actual).to matcher
      else
        context.expect(actual).not_to matcher
      end
    end

    # Chain overrides the initialized tolerance, and the last chain call wins.
    assert W71NearMatcher.new(5, 0).within(3).matches?(8)
    refute W71NearMatcher.new(5, 0).within(3).matches?(9)
    assert W71NearMatcher.new(5, 0).within(0).within(3).matches?(7)
    refute W71NearMatcher.new(5, 0).within(3).within(1).matches?(7)
    assert W71NearMatcher.new(-4, 2).within(2).matches?(-6)
    refute W71NearMatcher.new(-4, 2).within(2).matches?(0)
    assert W71NearMatcher.new(0, 0).within(0).matches?(0)
  end

  def test_rspec_define_chain_ivar_proved_and_runtime_equivalent
    Dir.mktmpdir do |dir|
      report = analyze(DEFINE_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      matchers = report.fetch("matchers")
      assert_equal 1, matchers.length
      row = matchers.first
      assert_equal "w71_near_target", row["name"]
      assert_equal "rspec_define", row["kind"]
      assert_equal ["@tol"], row["ivars"]
      assert_equal ["within"], row["chains"]
      assert_empty row["unset_ivars"]
      assert_equal "proved", row["status"], row["reason"].to_s
      assert_equal "proved", row.dig("certificate", "status")
      assert File.file?(File.join(dir, row.dig("certificate", "file")))
    end

    eval(DEFINE_SOURCE, TOPLEVEL_BINDING, "w71_near_target.rb") # rubocop:disable Security/Eval
    context = rspec_context
    matcher = context.w71_near_target(5).within(3)
    assert_equal 3, matcher.instance_variable_get(:@tol)

    (-20..20).each do |actual|
      expected = (actual - 5).abs <= 3
      assert_equal expected, context.w71_near_target(5).within(3).matches?(actual)
      if expected
        context.expect(actual).to context.w71_near_target(5).within(3)
      else
        context.expect(actual).not_to context.w71_near_target(5).within(3)
      end
    end

    # Calling the chain with another value changes the predicate.
    assert context.w71_near_target(5).within(2).matches?(3)
    refute context.w71_near_target(5).within(2).matches?(8)
  end

  def test_unset_ivar_is_fail_closed_and_raises_at_runtime
    report = analyze(UNSET_IVAR_SOURCE)
    assert_unknown_boundary(report)
    row = report.fetch("matchers").first
    assert_equal "W71UnsetTolMatcher", row["name"]
    assert_equal "class", row["kind"]
    assert_equal ["@tol"], row["unset_ivars"]
    assert_equal "unknown", row["status"]
    assert_nil row["certificate"]
    assert_match(/unset_ivar/, row["reason"].to_s)

    eval(UNSET_IVAR_SOURCE, TOPLEVEL_BINDING, "w71_unset_tol.rb") # rubocop:disable Security/Eval
    assert W71UnsetTolMatcher.new(5).within(3).matches?(7)
    error = assert_raises(TypeError, NoMethodError) do
      W71UnsetTolMatcher.new(5).matches?(7)
    end
    assert_includes [TypeError, NoMethodError], error.class
  end

  def test_side_effect_and_external_call_in_matches_are_unknown
    side_effect = analyze(SIDE_EFFECT_SOURCE)
    assert_unknown_boundary(side_effect)
    side_row = side_effect.fetch("matchers").first
    assert_equal "W71SideEffectMatcher", side_row["name"]
    assert_equal "unknown", side_row["status"]
    assert_nil side_row["certificate"]
    assert_match(/ivar_write_in_matches/, side_row["reason"].to_s)

    external = analyze(EXTERNAL_CALL_SOURCE)
    assert_unknown_boundary(external)
    external_row = external.fetch("matchers").first
    assert_equal "W71ExternalCallMatcher", external_row["name"]
    assert_equal "unknown", external_row["status"]
    assert_nil external_row["certificate"]
    assert_match(/unknown_method_call|unsupported/, external_row["reason"].to_s)
  end

  def test_tampered_lean_certificate_is_rejected_by_kernel
    Dir.mktmpdir do |dir|
      report = analyze(CLASS_SOURCE, dir: dir)
      row = report.fetch("matchers").first
      assert_equal "proved", row["status"]
      cert_path = File.join(dir, row.dig("certificate", "file"))
      original = File.read(cert_path, encoding: "UTF-8")

      op_tampered = original.sub(/^def matcherOps0 .*$/) do |line|
        line.sub("Op.sub", "Op.add")
      end
      refute_equal original, op_tampered
      op_result = RailsFormal::GenAudit.verify(dir, "tampered_op.lean", op_tampered)
      assert_equal "unknown", op_result["status"], op_result["diagnostic"].to_s

      cmp_tampered = original.sub(/^def matcherOps0 .*$/) do |line|
        line.sub("(Op.cmp Cmp.le)", "(Op.cmp Cmp.lt)")
      end
      refute_equal original, cmp_tampered
      cmp_result = RailsFormal::GenAudit.verify(dir, "tampered_cmp.lean", cmp_tampered)
      assert_equal "unknown", cmp_result["status"], cmp_result["diagnostic"].to_s
    end
  end

  def test_lean_module_theorems_use_only_allowed_axioms
    path = File.expand_path("../Rails/GenMatcherChain.lean", __dir__)
    source = File.read(path, encoding: "UTF-8")
    refute_match(/\bsorry\b/, source)
    refute_match(/\badmit\b/, source)
    prints = LEAN_THEOREMS.map { |name| "#print axioms GenMatcherChain.#{name}" }.join("\n")
    out, err, status, timed_out = RailsFormal::Gen05.run_lean("#{source}\n#{prints}\n")
    refute_nil status, "lean unavailable: #{err}"
    refute timed_out
    assert status.success?, (out.to_s + err.to_s)[0, 1000]
    LEAN_THEOREMS.each do |name|
      full_name = "GenMatcherChain.#{name}"
      axioms = RailsFormal::Gen05.parse_axioms(out.to_s, full_name)
      refute_nil axioms, "missing #print axioms output for #{full_name}"
      forbidden = axioms - RailsFormal::Gen05::ALLOWED_AXIOMS
      assert_empty forbidden, "#{full_name} uses forbidden axioms: #{forbidden.join(', ')}"
    end
  end

  def test_cli_report_and_exit_codes
    root = File.expand_path("..", __dir__)
    tool = File.join(root, "tools", "gen_matcher_chain.rb")
    Dir.mktmpdir do |dir|
      input = File.join(dir, "matcher.rb")
      out_dir = File.join(dir, "out")
      File.write(input, CLASS_SOURCE, encoding: "UTF-8")
      _out, err, status = Open3.capture3(RbConfig.ruby, tool, input, out_dir)
      assert_equal 0, status.exitstatus, err
      report = JSON.parse(File.binread(File.join(out_dir, "report.json")))
      assert_unknown_boundary(report)
      assert_equal "proved", report.fetch("matchers").first["status"]
      assert File.file?(File.join(out_dir, "matcher_chain_0.lean"))

      unknown_input = File.join(dir, "unknown.rb")
      unknown_out = File.join(dir, "unknown_out")
      File.write(unknown_input, UNSET_IVAR_SOURCE, encoding: "UTF-8")
      _out, err, status = Open3.capture3(RbConfig.ruby, tool, unknown_input, unknown_out)
      assert_equal 1, status.exitstatus, err
      unknown_report = JSON.parse(File.binread(File.join(unknown_out, "report.json")))
      assert_unknown_boundary(unknown_report)
      assert_equal "unknown", unknown_report.fetch("matchers").first["status"]

      empty_input = File.join(dir, "empty.rb")
      empty_out = File.join(dir, "empty_out")
      File.write(empty_input, "x = 1\n", encoding: "UTF-8")
      _out, _err, status = Open3.capture3(RbConfig.ruby, tool, empty_input, empty_out)
      assert_equal 1, status.exitstatus

      _out, _err, status = Open3.capture3(RbConfig.ruby, tool, input)
      assert_equal 2, status.exitstatus

      _out, _err, status = Open3.capture3(RbConfig.ruby, tool, File.join(dir, "missing.rb"), out_dir)
      assert_equal 2, status.exitstatus
    end
  end
end
