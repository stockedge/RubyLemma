# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"
require "rbconfig"
require "rspec/expectations"
require_relative "../lib/rails_formal/gen_audit"
require_relative "../lib/rails_formal/gen_matcher_capture"

class GenMatcherCaptureTest < Minitest::Test
  DEFINE_SOURCE = <<~'RUBY'
    RSpec::Matchers.define :in_scaled_band do |base, scale|
      chain :with_margin do |lo_pad, hi_pad|
        @lo_pad = lo_pad
        @hi_pad = hi_pad
      end

      match do |actual|
        actual >= base * scale - @lo_pad && actual <= base * scale + @hi_pad
      end
    end
  RUBY

  CLASS_SOURCE = <<~'RUBY'
    class W76BandMatcher
      def initialize(target, strict)
        @target = target
        @tol = strict ? 0 : 2
      end

      def bounds(lo, hi)
        @lo = lo
        @hi = hi
        self
      end

      def matches?(actual)
        actual >= @target - @tol && actual <= @target + @tol && actual >= @lo && actual <= @hi
      end
    end
  RUBY

  PARTIAL_SOURCE = <<~'RUBY'
    class W76PartialMatcher
      def initialize(target, strict)
        @target = target
        @tol = 2 if strict
      end

      def matches?(actual)
        actual >= @target - @tol && actual <= @target + @tol
      end
    end
  RUBY

  CAPTURE_WRITE_SOURCE = <<~'RUBY'
    RSpec::Matchers.define :w76_capture_write do |base|
      match do |actual|
        base = 0
        actual >= base
      end
    end
  RUBY

  IVAR_WRITE_SOURCE = <<~'RUBY'
    class W76IvarWriteMatcher
      def initialize(target)
        @target = target
      end

      def matches?(actual)
        @target = 0
        actual >= @target
      end
    end
  RUBY

  EXTERNAL_CALL_SOURCE = <<~'RUBY'
    class W76ExternalCallMatcher
      def initialize(target)
        @target = target
      end

      def matches?(actual)
        external_threshold(actual) <= @target
      end
    end
  RUBY

  LEAN_THEOREMS = %w[
    capture_ivar_disjoint_sound
    multi_arg_chain_order_sound
    conditional_init_total_sound
    partial_branch_init_unset_exists
    conjunction_matcher_sound
  ].freeze

  def analyze(source, dir: nil)
    RailsFormal::GenMatcherCapture.analyze(source, path: "matcher.rb", dir: dir)
  end

  def assert_unknown_boundary(report)
    assert_equal "unknown", report["whole_program"]
    assert_equal "unknown", report["dispatch"]
    assert_equal "unknown", report["arbitrary_matcher_equivalence"]
  end

  def rspec_context
    Object.new.extend(RSpec::Matchers)
  end

  def test_rspec_define_capture_chain_and_ivar_mixed_proved_and_runtime_equivalent
    Dir.mktmpdir do |dir|
      report = analyze(DEFINE_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      matchers = report.fetch("matchers")
      assert_equal 1, matchers.length
      row = matchers.first
      assert_equal "in_scaled_band", row["name"]
      assert_equal "rspec_define", row["kind"]
      assert_equal ["with_margin"], row["chains"]
      assert_equal ["@hi_pad", "@lo_pad"], row["ivars"]
      assert_equal "proved", row["status"], row["reason"].to_s
      certificate = row.fetch("certificate")
      assert_equal "proved", certificate["status"]
      assert_equal "matcher_capture_0.lean", certificate["file"]
      assert File.file?(File.join(dir, certificate["file"]))
    end

    Object.send(:remove_const, :W76BandMatcher) if Object.const_defined?(:W76BandMatcher)
    eval(DEFINE_SOURCE, TOPLEVEL_BINDING, "w76_in_scaled_band.rb") # rubocop:disable Security/Eval
    context = rspec_context
    base = 5
    scale = 3
    lo_pad = 2
    hi_pad = 4
    matcher = context.in_scaled_band(base, scale).with_margin(lo_pad, hi_pad)
    assert_equal lo_pad, matcher.instance_variable_get(:@lo_pad)
    assert_equal hi_pad, matcher.instance_variable_get(:@hi_pad)

    (-10..20).each do |actual|
      expected = actual >= base * scale - lo_pad && actual <= base * scale + hi_pad
      assert_equal expected, matcher.matches?(actual), "matches?(#{actual})"
      current = context.in_scaled_band(base, scale).with_margin(lo_pad, hi_pad)
      if expected
        context.expect(actual).to current
      else
        context.expect(actual).not_to current
      end
    end
  end

  def test_class_conditional_initialize_and_multi_arg_chain_proved_for_both_branches
    Dir.mktmpdir do |dir|
      report = analyze(CLASS_SOURCE, dir: dir)
      assert_unknown_boundary(report)
      row = report.fetch("matchers").first
      assert_equal "W76BandMatcher", row["name"]
      assert_equal "class", row["kind"]
      assert_equal ["bounds"], row["chains"]
      assert_equal ["@hi", "@lo", "@target", "@tol"], row["ivars"]
      assert_equal "proved", row["status"], row["reason"].to_s
      assert_equal "proved", row.dig("certificate", "status")
      assert File.file?(File.join(dir, row.dig("certificate", "file")))
    end

    eval(CLASS_SOURCE, TOPLEVEL_BINDING, "w76_band_matcher.rb") # rubocop:disable Security/Eval
    target = 5
    lo = 3
    hi = 7
    [true, false].each do |strict|
      matcher = W76BandMatcher.new(target, strict).bounds(lo, hi)
      tol = strict ? 0 : 2
      assert_equal tol, matcher.instance_variable_get(:@tol)
      (-10..20).each do |actual|
        expected = actual >= target - tol && actual <= target + tol &&
                   actual >= lo && actual <= hi
        assert_equal expected, matcher.matches?(actual), "strict=#{strict} matches?(#{actual})"
      end
    end
  end

  def test_partial_initialize_is_unknown_with_partial_init_ivar
    report = analyze(PARTIAL_SOURCE)
    assert_unknown_boundary(report)
    row = report.fetch("matchers").first
    assert_equal "W76PartialMatcher", row["name"]
    assert_equal "unknown", row["status"]
    assert_equal "partial_init_ivar", row["reason"]
    assert_nil row["certificate"]
  end

  def test_capture_rewrite_ivar_side_effect_and_external_call_are_unknown
    [
      [CAPTURE_WRITE_SOURCE, "W76 capture rewrite"],
      [IVAR_WRITE_SOURCE, "W76 ivar write"],
      [EXTERNAL_CALL_SOURCE, "W76 external call"]
    ].each do |source, label|
      report = analyze(source)
      assert_unknown_boundary(report)
      row = report.fetch("matchers").first
      assert_equal "unknown", row["status"], "#{label}: #{row['reason']}"
      assert_nil row["certificate"], label
      refute_nil row["reason"], label
    end
  end

  def test_tampered_generated_lean_certificate_is_rejected_by_kernel
    Dir.mktmpdir do |dir|
      report = analyze(DEFINE_SOURCE, dir: dir)
      row = report.fetch("matchers").first
      assert_equal "proved", row["status"]
      cert_path = File.join(dir, row.dig("certificate", "file"))
      original = File.read(cert_path, encoding: "UTF-8")

      op_tampered = original.sub("Expr.mul", "Expr.add")
      refute_equal original, op_tampered
      op_result = RailsFormal::GenAudit.verify(dir, "tampered_op.lean", op_tampered)
      assert_equal "unknown", op_result["status"], op_result["diagnostic"].to_s

      cmp_tampered = original.sub("Cmp.le", "Cmp.lt")
      refute_equal original, cmp_tampered
      cmp_result = RailsFormal::GenAudit.verify(dir, "tampered_cmp.lean", cmp_tampered)
      assert_equal "unknown", cmp_result["status"], cmp_result["diagnostic"].to_s
    end
  end

  def test_cli_exit_codes_and_unknown_boundary_fields
    root = File.expand_path("..", __dir__)
    tool = File.join(root, "tools", "gen_matcher_capture.rb")
    Dir.mktmpdir do |dir|
      input = File.join(dir, "matcher.rb")
      out_dir = File.join(dir, "out")
      File.write(input, DEFINE_SOURCE, encoding: "UTF-8")
      _out, err, status = Open3.capture3(RbConfig.ruby, tool, input, out_dir)
      assert_equal 0, status.exitstatus, err
      report = JSON.parse(File.binread(File.join(out_dir, "report.json")))
      assert_unknown_boundary(report)
      assert_equal "proved", report.fetch("matchers").first["status"]
      assert File.file?(File.join(out_dir, "matcher_capture_0.lean"))

      unknown_input = File.join(dir, "unknown.rb")
      unknown_out = File.join(dir, "unknown_out")
      File.write(unknown_input, PARTIAL_SOURCE, encoding: "UTF-8")
      _out, err, status = Open3.capture3(RbConfig.ruby, tool, unknown_input, unknown_out)
      assert_equal 1, status.exitstatus, err
      unknown_report = JSON.parse(File.binread(File.join(unknown_out, "report.json")))
      assert_unknown_boundary(unknown_report)
      assert_equal "unknown", unknown_report.fetch("matchers").first["status"]
      assert_equal "partial_init_ivar", unknown_report.fetch("matchers").first["reason"]

      _out, _err, status = Open3.capture3(RbConfig.ruby, tool, input)
      assert_equal 2, status.exitstatus

      _out, _err, status = Open3.capture3(RbConfig.ruby, tool, File.join(dir, "missing.rb"), out_dir)
      assert_equal 2, status.exitstatus
    end
  end

  def test_lean_module_theorems_use_only_allowed_axioms
    path = File.expand_path("../Rails/GenMatcherCapture.lean", __dir__)
    source = File.read(path, encoding: "UTF-8")
    refute_match(/\bsorry\b/, source)
    refute_match(/\badmit\b/, source)
    refute_match(/\bnative_decide\b/, source)
    prints = LEAN_THEOREMS.map { |name| "#print axioms GenMatcherCapture.#{name}" }.join("\n")
    out, err, status, timed_out = RailsFormal::Gen05.run_lean("#{source}\n#{prints}\n")
    refute_nil status, "lean unavailable: #{err}"
    refute timed_out
    assert status.success?, (out.to_s + err.to_s)[0, 1000]
    LEAN_THEOREMS.each do |name|
      full = "GenMatcherCapture.#{name}"
      axioms = RailsFormal::Gen05.parse_axioms(out.to_s, full)
      refute_nil axioms, "missing #print axioms output for #{full}"
      forbidden = axioms - RailsFormal::Gen05::ALLOWED_AXIOMS
      assert_empty forbidden, "#{full} uses forbidden axioms: #{forbidden.join(', ')}"
    end
  end
end
