# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_tail_total_e2e"

class CapTailTotalE2eTest < Minitest::Test
  MODULE = RailsFormal::CapTailTotalE2e
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cap_tail_total_e2e.rb", __dir__)

  EXPECTED_PROBE_NAMES = %w[
    core_compiled_arith
    core_compiled_branch
    core_compiled_tail_countdown
    owned_accumulator_self_loop
    trampoline_mutual_recursion
    unowned_aliased_accumulator
  ].freeze

  UNKNOWN_KEYS = %w[
    full_arbitrary_ruby_tail_equivalence
    unbounded_recursion_termination
    whole_program_unconditional_decision
  ].freeze

  def assert_unknown_boundaries(report)
    assert_equal false, report["normative_approved"]
    boundaries = report.fetch("unknown_boundaries")
    assert_equal UNKNOWN_KEYS.sort, boundaries.keys.sort
    boundaries.each do |key, value|
      assert_equal "unknown", value, "Boundary #{key} must stay unknown"
      assert_equal "unknown", report[key], "Top-level #{key} must stay unknown"
    end
  end

  def test_tail_total_e2e_verified
    report = MODULE.audit
    assert_equal "verified", report["status"], report.inspect
    assert_equal "W204", report["work_id"]
    assert_equal 0, report["partial_count_in_expr_lean"]
    assert_equal 0, report["partial_count_in_tail_lean"]
    assert_equal 0, report["total_partial_count"]
    assert_equal [], report["forbidden_tokens"]
    assert_equal 6, report["core_theorems"].size
    assert_equal 6, report["core_theorem_count"]

    axiom_audit = report.fetch("axiom_audit")
    assert_equal "proved", axiom_audit["status"], axiom_audit.inspect
    assert_equal 6, axiom_audit["theorem_count"]
    assert_equal 6, axiom_audit["verified_theorems"]
    assert_empty axiom_audit["missing_theorems"]
    assert_empty axiom_audit["unapproved_axioms"]

    MODULE::CORE_THEOREMS.each do |theorem|
      axioms = report.fetch("axioms_by_theorem").fetch(theorem)
      assert_empty axioms - MODULE::ALLOWED_AXIOMS,
                   "Theorem #{theorem} uses non-standard axioms: #{axioms.inspect}"
    end

    runtime = report.fetch("runtime_probes")
    assert_equal "verified", runtime["status"], runtime.inspect
    assert_equal 6, runtime["probe_count"]
    assert_equal 6, runtime["verified_probes"]
    assert_equal "3.4.13", runtime["ruby_version"]
    assert_equal "ruby", runtime["ruby_engine"]
    assert_equal true, runtime["cruby_3_4_13"]
    assert_equal true, runtime["runtime_loaded"]
    assert_equal MODULE::RUNTIME_REL_PATH, runtime["runtime_path"]
    assert_equal 6, runtime["prism_parse_count"]
    assert_equal 6, runtime["prism_parsed_count"]
    assert_equal true, runtime["prism_all_parsed"]

    prism_summary = report.fetch("prism_parse")
    assert_equal "verified", prism_summary["status"], prism_summary.inspect
    assert_equal 6, prism_summary["parsed_count"]
    assert_equal true, prism_summary["all_parsed"]

    probes = runtime.fetch("probes")
    assert_equal EXPECTED_PROBE_NAMES, probes.keys.sort
    probes.each do |name, probe|
      assert_equal "verified", probe["status"], "Probe #{name} failed: #{probe.inspect}"
      assert_equal true, probe["matched"], "Probe #{name} did not match: #{probe.inspect}"
      assert_equal true, probe["prism_parse_success"], "Probe #{name} did not parse: #{probe.inspect}"
      code = probe.fetch("emitted_ruby")
      assert_kind_of String, code
      refute_empty code
      assert_equal true, Prism.parse(code, filepath: "#{name}.rb").success?,
                   "Prism rejected live emitted code for #{name}: #{code.inspect}"
    end

    owned = probes.fetch("owned_accumulator_self_loop").fetch("emitted_ruby")
    assert_includes owned, "acc = acc.dup"
    assert_includes owned, "acc.unshift(h)"
    assert_includes owned, "while true"
    assert_includes owned, "next"
    assert_includes owned, "acc.reverse"

    aliased = probes.fetch("unowned_aliased_accumulator").fetch("emitted_ruby")
    assert_includes aliased, "[h, *acc]"
    refute_includes aliased, "acc = acc.dup"
    refute_includes aliased, ".unshift("

    trampoline = probes.fetch("trampoline_mutual_recursion").fetch("emitted_ruby")
    assert_includes trampoline, "LeanRuntime.run_tail_calls"
    assert_includes trampoline, "LeanRuntime::TailCall.new(:_step_odd"
    assert_includes trampoline, "LeanRuntime::TailCall.new(:_step_even"

    arith = probes.fetch("core_compiled_arith").fetch("emitted_ruby")
    assert_includes arith, "(6 * 7) + [3 - 10, 0].max"

    branch = probes.fetch("core_compiled_branch").fetch("emitted_ruby")
    assert_includes branch, "if 3 < 5"
    assert_includes branch, "LeanRuntime.nat_div(85, 2)"

    countdown = probes.fetch("core_compiled_tail_countdown").fetch("emitted_ruby")
    assert_includes countdown, "while true"
    assert_includes countdown, "if n == 0"
    assert_includes countdown, "n, acc = [n - 1, 0].max, acc + 3"
    assert_includes countdown, "next"

    assert_unknown_boundaries(report)
  end

  def test_zero_partial_in_both_expr_and_tail_sources
    expr_src = File.read(File.join(REPO_ROOT, MODULE::EXPR_REL_PATH), encoding: "UTF-8")
    tail_src = File.read(File.join(REPO_ROOT, MODULE::TAIL_REL_PATH), encoding: "UTF-8")
    assert_equal 0, MODULE.strip_lean_comments(expr_src).scan(MODULE::PARTIAL_PATTERN).length
    assert_equal 0, MODULE.strip_lean_comments(tail_src).scan(MODULE::PARTIAL_PATTERN).length
  end

  def test_tampered_partial_in_tail_lean_is_rejected
    tail = File.join(REPO_ROOT, MODULE::TAIL_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_tail = File.join(dir, "Tail.lean")
      tampered = File.read(tail, encoding: "UTF-8") +
                 "\nprivate partial def tamperedHelper (e : RExpr) : Bool := false\n"
      File.binwrite(tmp_tail, tampered)
      report = MODULE.audit(tail_path: tmp_tail, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_tail_lean", report["reason"]
      assert_operator report["partial_count_in_tail_lean"], :>=, 1
      assert_unknown_boundaries(report)
    end
  end

  def test_tampered_partial_in_expr_lean_is_rejected
    expr = File.join(REPO_ROOT, MODULE::EXPR_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_expr = File.join(dir, "Expr.lean")
      tampered = File.read(expr, encoding: "UTF-8") +
                 "\nprivate partial def tamperedExprHelper (e : RExpr) : Bool := false\n"
      File.binwrite(tmp_expr, tampered)
      report = MODULE.audit(expr_path: tmp_expr, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "partial_in_expr_lean", report["reason"]
      assert_operator report["partial_count_in_expr_lean"], :>=, 1
      assert_unknown_boundaries(report)
    end
  end

  def test_tampered_sorry_in_proofs_is_rejected
    proofs = File.join(REPO_ROOT, MODULE::PROOFS_REL_PATH)
    Dir.mktmpdir do |dir|
      tmp_proofs = File.join(dir, "TailAnalysisProofs.lean")
      tampered = File.read(proofs, encoding: "UTF-8") +
                 "\ntheorem tampered_sorry : False := by sorry\n"
      File.binwrite(tmp_proofs, tampered)
      report = MODULE.audit(proofs_path: tmp_proofs, run_runtime: false)
      assert_equal "rejected", report["status"], report.inspect
      assert_equal "forbidden_lean_token", report["reason"]
      refute_empty report["forbidden_tokens"]
      assert_unknown_boundaries(report)
    end
  end

  def test_axiom_parser_handles_no_axioms_and_multiline_lists
    sample = <<~TEXT
      'Example.pure_thm' does not depend on any axioms
      'Example.std_thm' depends on axioms: [propext,
       Classical.choice,
       Quot.sound]
    TEXT
    parsed = MODULE.parse_axioms_map(sample)
    assert_equal [], parsed["Example.pure_thm"]
    assert_equal %w[Classical.choice Quot.sound propext], parsed["Example.std_thm"]
    assert_nil parsed["Example.missing"]
  end

  def test_cli_writes_json_and_exit_codes
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "out")
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, out_dir)
      assert_equal 0, status.exitstatus, out + err
      stdout_report = JSON.parse(out)
      assert_equal "verified", stdout_report["status"], stdout_report.inspect

      json_path = File.join(out_dir, "tail_total_e2e_audit.json")
      assert File.file?(json_path), "Expected CLI to write #{json_path}"
      file_report = JSON.parse(File.read(json_path, encoding: "UTF-8"))
      assert_equal "verified", file_report["status"], file_report.inspect
      assert_equal 0, file_report["partial_count_in_expr_lean"]
      assert_equal 0, file_report["partial_count_in_tail_lean"]
      assert_equal [], file_report["forbidden_tokens"]
      assert_equal 6, file_report["core_theorems"].size

      _out2, _err2, bad_status = Open3.capture3(RbConfig.ruby, TOOL, "a", "b")
      assert_equal 2, bad_status.exitstatus
    end
  end

  def test_cli_returns_one_when_audit_failed
    lib = File.expand_path("../lib/rails_formal/cap_tail_total_e2e", __dir__)
    script = <<~RUBY
      require #{lib.inspect}
      module RailsFormal
        module CapTailTotalE2e
          def self.audit
            { "status" => "failed" }
          end
        end
      end
      exit RailsFormal::CapTailTotalE2e.cli([])
    RUBY
    out, err, status = Open3.capture3(RbConfig.ruby, "-e", script)
    assert_equal 1, status.exitstatus, out + err
    assert_equal "failed", JSON.parse(out)["status"]
  end
end
