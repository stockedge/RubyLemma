# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_compiler_bridge"

class CapCompilerBridgeTest < Minitest::Test
  B = RailsFormal::CapCompilerBridge
  TOOL = File.expand_path("../tools/cap_compiler_bridge.rb", __dir__)
  UNKNOWN_KEYS = %w[
    full_lean_kernel_compilation
    partial_emit_print_expr_soundness
    cruby_c_vm_internals
  ].freeze

  # ------------------------------------------------------------------
  # Independent helpers for building spec hashes and expected printer text
  # ------------------------------------------------------------------

  def expr_node(op, fields = {})
    { "op" => op }.merge(fields)
  end

  def lit_int(n)
    expr_node("litInt", "n" => n)
  end

  def lit_bool(b)
    expr_node("litBool", "b" => b)
  end

  def lit_str(s)
    expr_node("litStr", "s" => s)
  end

  def bin(op, a, b)
    expr_node(op, "a" => a, "b" => b)
  end

  def var_ref(name)
    expr_node("varRef", "name" => name)
  end

  def opt_some(e)
    expr_node("optSome", "e" => e)
  end

  def opt_none
    expr_node("optNone")
  end

  def mk_pair(a, b)
    expr_node("mkPair", "a" => a, "b" => b)
  end

  def list_nil
    expr_node("listNil")
  end

  def list_cons(h, t)
    expr_node("listCons", "h" => h, "t" => t)
  end

  def let_bind(name, value, body)
    expr_node("letBind", "name" => name, "value" => value, "body" => body)
  end

  def if_expr(c, t, f)
    expr_node("ifThenElse", "c" => c, "t" => t, "f" => f)
  end

  def opt_cases(scrut, none_branch, name, some_branch)
    expr_node(
      "optCases",
      "scrut" => scrut,
      "noneBranch" => none_branch,
      "name" => name,
      "someBranch" => some_branch
    )
  end

  def not_expr(e)
    expr_node("notBool", "e" => e)
  end

  def v_int(n)
    { "kind" => "int", "n" => n }
  end

  def v_bool(b)
    { "kind" => "bool", "b" => b }
  end

  def v_str(s)
    { "kind" => "str", "s" => s }
  end

  def v_some(v)
    { "kind" => "some", "v" => v }
  end

  def v_pair(a, b)
    { "kind" => "pair", "a" => a, "b" => b }
  end

  def v_nil
    { "kind" => "nil" }
  end

  def v_cons(h, t)
    { "kind" => "cons", "h" => h, "t" => t }
  end

  def quoted_name(name)
    encoded = name.each_codepoint.map { |code| "#{'x' * code}," }.join
    %("#{encoded}.")
  end

  def expected_int_encoding(n)
    n >= 0 ? "+#{'x' * n}" : "-#{'x' * -n}"
  end

  def assert_unknown_boundaries(report)
    UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", report[key], "expected #{key}=unknown in #{report.inspect}"
    end
  end

  def build_differential_cases
    [
      {
        "id" => "int_arithmetic",
        "expr" => bin("addInt", bin("mulInt", lit_int(6), lit_int(7)), bin("subInt", lit_int(5), lit_int(2))),
        "expected" => v_int(45)
      },
      {
        "id" => "int_comparisons",
        "expr" => bin(
          "andBool",
          bin("andBool", bin("ltInt", lit_int(2), lit_int(3)), bin("leInt", lit_int(3), lit_int(3))),
          bin("andBool", bin("gtInt", lit_int(4), lit_int(3)), bin("geInt", lit_int(4), lit_int(4)))
        ),
        "expected" => v_bool(true)
      },
      {
        "id" => "bool_operations",
        "expr" => not_expr(
          bin(
            "andBool",
            lit_bool(true),
            bin("orBool", lit_bool(false), bin("eqVal", lit_bool(false), lit_bool(false)))
          )
        ),
        "expected" => v_bool(false)
      },
      {
        "id" => "string_special_chars",
        "expr" => lit_str("A\"B\n"),
        "expected" => v_str("A\"B\n")
      },
      {
        "id" => "string_equality",
        "expr" => bin("eqVal", lit_str("abc"), lit_str("abc")),
        "expected" => v_bool(true)
      },
      {
        "id" => "option_some_with_let_and_cases",
        "expr" => let_bind(
          "opt",
          opt_some(lit_int(41)),
          opt_cases(var_ref("opt"), lit_int(0), "v", bin("addInt", var_ref("v"), lit_int(1)))
        ),
        "expected" => v_int(42)
      },
      {
        "id" => "option_none_cases",
        "expr" => opt_cases(opt_none, lit_int(99), "v", var_ref("v")),
        "expected" => v_int(99)
      },
      {
        "id" => "pair_value",
        "expr" => mk_pair(lit_int(1), lit_bool(true)),
        "expected" => v_pair(v_int(1), v_bool(true))
      },
      {
        "id" => "pair_equality",
        "expr" => bin("eqVal", mk_pair(lit_int(1), lit_bool(true)), mk_pair(lit_int(1), lit_bool(true))),
        "expected" => v_bool(true)
      },
      {
        "id" => "list_value",
        "expr" => list_cons(lit_int(1), list_cons(lit_int(2), list_nil)),
        "expected" => v_cons(v_int(1), v_cons(v_int(2), v_nil))
      },
      {
        "id" => "list_equality",
        "expr" => bin(
          "eqVal",
          list_cons(lit_int(1), list_nil),
          list_cons(lit_int(1), list_nil)
        ),
        "expected" => v_bool(true)
      },
      {
        "id" => "let_shadowing",
        "expr" => let_bind(
          "x",
          lit_int(1),
          let_bind(
            "x",
            bin("addInt", var_ref("x"), lit_int(10)),
            bin("addInt", var_ref("x"), lit_int(100))
          )
        ),
        "expected" => v_int(111)
      },
      {
        "id" => "lazy_if_false_branch",
        "expr" => if_expr(
          lit_bool(false),
          bin("addInt", lit_bool(true), lit_int(1)),
          lit_str("safe")
        ),
        "expected" => v_str("safe")
      },
      {
        "id" => "env_lookup_head_priority",
        "expr" => bin("addInt", var_ref("x"), var_ref("y")),
        "env" => [["x", 3], ["x", 100], ["y", 4]],
        "expected" => v_int(7)
      },
      {
        "id" => "eval_failure_missing_variable",
        "expr" => var_ref("missing")
      },
      {
        "id" => "eval_failure_option_cases_on_int",
        "expr" => opt_cases(lit_int(1), lit_int(0), "v", var_ref("v"))
      },
      {
        "id" => "nested_option_pair_list",
        "expr" => opt_some(
          mk_pair(lit_str("k"), list_cons(lit_int(1), list_nil))
        ),
        "expected" => v_some(v_pair(v_str("k"), v_cons(v_int(1), v_nil)))
      }
    ]
  end

  # ------------------------------------------------------------------
  # Tests
  # ------------------------------------------------------------------

  def test_canonical_printer_matches_lean_grammar_and_parser_roundtrips_every_constructor
    assert_equal %(__cap_int("#{expected_int_encoding(0)}")), B.print_expr(lit_int(0))
    assert_equal %(__cap_int("#{expected_int_encoding(5)}")), B.print_expr(lit_int(5))
    assert_equal %(__cap_int("-#{'x'}")), B.print_expr(lit_int(-1))
    assert_equal %(__cap_int("-xxx")), B.print_expr(lit_int(-3))
    assert_equal "__cap_bool(true)", B.print_expr(lit_bool(true))
    assert_equal "__cap_bool(false)", B.print_expr(lit_bool(false))
    assert_equal %(__cap_str("#{'x' * 65},.")), B.print_expr(lit_str("A"))
    assert_equal %(__cap_str(".")), B.print_expr(lit_str(""))
    assert_equal "__cap_none()", B.print_expr(opt_none)
    assert_equal %(__cap_some(__cap_int("+x"))), B.print_expr(opt_some(lit_int(1)))
    assert_equal "__cap_nil()", B.print_expr(list_nil)

    assert_equal(
      %(__cap_pair(__cap_int("+x"), __cap_bool(false))),
      B.print_expr(mk_pair(lit_int(1), lit_bool(false)))
    )
    assert_equal(
      %(__cap_cons(__cap_int("+x"), __cap_nil())),
      B.print_expr(list_cons(lit_int(1), list_nil))
    )
    assert_equal(
      %(__cap_var(#{quoted_name("v")})),
      B.print_expr(var_ref("v"))
    )
    assert_equal(
      %(__cap_let(#{quoted_name("x")}, __cap_int("+x"), ->(__env) { __cap_var(#{quoted_name("x")}) })),
      B.print_expr(let_bind("x", lit_int(1), var_ref("x")))
    )
    assert_equal(
      %(__cap_if(__cap_bool(true), ->(__env) { __cap_int("+x") }, ->(__env) { __cap_int("+xx") })),
      B.print_expr(if_expr(lit_bool(true), lit_int(1), lit_int(2)))
    )
    # Note the canonical cases field order: scrutinee, bound name, none branch, some branch.
    assert_equal(
      %(__cap_cases(__cap_none(), #{quoted_name("v")}, ->(__env) { __cap_int("+") }, ->(__env) { __cap_var(#{quoted_name("v")}) })),
      B.print_expr(opt_cases(opt_none, lit_int(0), "v", var_ref("v")))
    )

    %w[addInt subInt mulInt eqVal ltInt leInt gtInt geInt andBool orBool].each do |op|
      expected = %(__cap_#{ { 'addInt' => 'add', 'subInt' => 'sub', 'mulInt' => 'mul',
                                'eqVal' => 'eq', 'ltInt' => 'lt', 'leInt' => 'le',
                                'gtInt' => 'gt', 'geInt' => 'ge', 'andBool' => 'and',
                                'orBool' => 'or' }[op] }(__cap_int("+x"), __cap_int("+xx")))
      actual = B.print_expr(bin(op, lit_int(1), lit_int(2)))
      assert_equal expected, actual
    end
    assert_equal %(__cap_not(__cap_bool(true))), B.print_expr(not_expr(lit_bool(true)))

    all_exprs = [
      lit_int(-7),
      lit_bool(true),
      lit_str("A\"B\n"),
      opt_none,
      opt_some(lit_int(3)),
      mk_pair(lit_str("p"), lit_bool(false)),
      list_nil,
      list_cons(lit_int(1), list_nil),
      var_ref("v"),
      let_bind("x", lit_int(1), var_ref("x")),
      if_expr(lit_bool(true), lit_int(1), lit_int(2)),
      opt_cases(opt_some(lit_int(1)), lit_int(0), "v", var_ref("v")),
      *%w[addInt subInt mulInt eqVal ltInt leInt gtInt geInt andBool orBool].map do |op|
        bin(op, lit_int(1), lit_int(2))
      end,
      not_expr(lit_bool(false))
    ]
    all_exprs.each do |expr|
      ast = B.compile_lcnf(expr)
      core = B.lower_lcnf_to_core(ast)
      ruby_ast = B.compile_core_to_ruby(core)
      printed = B.print_ruby(ruby_ast)
      assert_equal ast, core
      assert_equal core, ruby_ast
      assert_equal ruby_ast, B.parse_ruby(printed), "roundtrip failed for #{expr.inspect}"
      expected_val = B.eval_ruby([], ruby_ast)
      actual_val = B.yarv_exec([], B.parse_ruby(printed))
      if expected_val.nil?
        assert_nil actual_val
      else
        assert_equal expected_val, actual_val
      end
    end
  end

  def test_four_stage_differential_against_real_cruby_3_4_is_eq_and_lean_certificate
    assert_match(/\A3\.4\.13\z/, RUBY_VERSION, RUBY_DESCRIPTION)
    cases = build_differential_cases
    spec = { "cases" => cases }

    Dir.mktmpdir("cap-bridge-test") do |dir|
      report = B.verify(spec, dir)
      assert_equal "proved", report["status"], report.inspect
      assert_equal "all_four_stages_and_cruby_iseq_agree", report["reason"]
      assert_equal cases.length, report["case_count"]
      assert_equal cases.length, report["cases"].length
      assert_unknown_boundaries(report)
      assert_equal RUBY_VERSION, report["runtime_version"]
      assert_equal B::UNIVERSAL_THEOREMS, report["universal_theorems"]

      stage_names = %w[lcnf core ruby_ast printed_reparsed yarv cruby_iseq]
      report["cases"].each do |row|
        assert_equal true, row["matched"], row.inspect
        assert_equal true, row["stage_agreement"], row.inspect
        assert_equal true, row["reparsed_ast_matches"], row.inspect
        assert_equal true, row["expected_matched"], row.inspect
        assert_equal stage_names, row["stages"].keys
        assert_equal Digest::SHA256.hexdigest(row["printed"]), row["printed_sha256"]
        assert_kind_of String, row["printed"]
        refute_empty row["printed"]
        assert_equal row["theorem"], "capCase#{row['index']}_end_to_end"

        # All six stage results are byte-for-byte equivalent in canonical value form.
        stage_values = row["stages"].values
        assert_equal 1, stage_values.uniq.length, row["stages"].inspect
        assert_equal row["result"], stage_values.first

        # The printed Ruby must be the real CRuby ISeq-compiled source.
        iseq = RubyVM::InstructionSequence.compile(row["printed"])
        assert_instance_of RubyVM::InstructionSequence, iseq
        refute_empty iseq.disasm
        assert_equal "RubyVM::InstructionSequence", row.dig("yarv_iseq", "class")
        assert_equal 64, row.dig("yarv_iseq", "disasm_sha256").length
        assert_operator row.dig("yarv_iseq", "disasm_length"), :>, 0
      end

      rows_by_id = report["cases"].to_h { |row| [row["id"], row] }
      assert_equal({ "ok" => true, "value" => v_int(45) }, rows_by_id.fetch("int_arithmetic")["result"])
      assert_equal({ "ok" => true, "value" => v_str("safe") }, rows_by_id.fetch("lazy_if_false_branch")["result"])
      assert_equal({ "ok" => true, "value" => v_int(111) }, rows_by_id.fetch("let_shadowing")["result"])
      assert_equal({ "ok" => true, "value" => v_int(7) }, rows_by_id.fetch("env_lookup_head_priority")["result"])
      assert_equal({ "ok" => false, "reason" => "eval_failure" },
                   rows_by_id.fetch("eval_failure_missing_variable")["result"])
      assert_equal({ "ok" => false, "reason" => "eval_failure" },
                   rows_by_id.fetch("eval_failure_option_cases_on_int")["result"])

      certificate_path = File.join(dir, "cap_compiler_bridge.lean")
      assert File.file?(certificate_path)
      certificate_text = File.binread(certificate_path)
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal Digest::SHA256.hexdigest(certificate_text), report.dig("certificate", "sha256")
      assert_includes certificate_text, "end_to_end_lcnf_to_yarv_sound"
      refute_includes certificate_text, "sorry"
      refute_includes certificate_text, "admit"
      refute_includes certificate_text, "native_decide"

      # Cached verifier still reproduces proved for the exact generated bytes.
      rechecked = B.verify_certificate(dir, "cap_compiler_bridge.lean",
                                       expected_sha256: Digest::SHA256.hexdigest(certificate_text))
      assert_equal "proved", rechecked["status"], rechecked.inspect
      assert File.file?(File.join(dir, "report.json"))
      report_json = JSON.parse(File.binread(File.join(dir, "report.json")))
      assert_equal "proved", report_json["status"]
      assert_unknown_boundaries(report_json)
    end
  end

  def test_malformed_unclosed_unsupported_rejected_fail_closed_unknown
    rejected_sources = [
      "",
      "__cap_unknown()",
      '__cap_int("x")',
      '__cap_int("-")',
      '__cap_int("-x',
      '__cap_bool(true',
      "__cap_bool(maybe)",
      '__cap_str("' + ("x" * 10),
      '__cap_pair(__cap_int("+x"), __cap_int("+x")',
      "__cap_none() trailing",
      '__cap_let(' + quoted_name("x") + ', __cap_int("+x")',
      "__cap_not()",
      "__cap_some()",
      '__cap_cases(__cap_none(), ' + quoted_name("v") + ', ->(__env) { __cap_int("+") })',
      '__cap_add(__cap_int("+x"),)'
    ]
    rejected_sources.each do |source|
      assert_nil B.parse_ruby(source), "expected parser to reject: #{source.inspect}"
    end
    invalid_specs = [
      [],
      {},
      { "op" => "bogus" },
      { "op" => "litInt" },
      { "op" => "litInt", "n" => "3" },
      { "op" => "litInt", "n" => 1.5 },
      { "op" => "litBool", "b" => 1 },
      { "op" => "litStr", "s" => 12 },
      { "op" => "litInt", "n" => 1, "extra" => true },
      { "op" => "addInt", "a" => lit_int(1) },
      { "op" => "notBool" },
      { "op" => "optCases", "scrut" => opt_none, "noneBranch" => lit_int(0),
        "someBranch" => lit_int(1) },
      { "op" => "call", "name" => "x" },
      { "op" => "varRef", "name" => 42 },
      { "expr" => { "op" => "bogus" } },
      { "expr" => lit_int(1), "unexpected" => true },
      { "cases" => [] },
      { "cases" => [{ "expr" => lit_int(1) }, { "expr" => lit_int(2) }], "extra" => 3 },
      { "cases" => [{ "id" => "dup", "expr" => lit_int(1) },
                    { "id" => "dup", "expr" => lit_int(2) }] }
    ]

    invalid_specs.each_with_index do |spec, index|
      Dir.mktmpdir("cap-invalid-#{index}") do |dir|
        report = B.verify(spec, dir)
        assert_equal "unknown", report["status"], "spec=#{spec.inspect} report=#{report.inspect}"
        assert_match(/\Ainvalid_/, report["reason"].to_s, report.inspect)
        assert_unknown_boundaries(report)
        assert_equal "unknown", report.dig("certificate", "status")
        refute File.exist?(File.join(dir, "cap_compiler_bridge.lean"))
        assert File.file?(File.join(dir, "report.json"))
        persisted = JSON.parse(File.binread(File.join(dir, "report.json")))
        assert_equal "unknown", persisted["status"]
        assert_unknown_boundaries(persisted)
      end
    end

    # A mismatch against the explicit expected value is a refutation (exit 1).
    Dir.mktmpdir("cap-refuted") do |dir|
      report = B.verify(
        {
          "id" => "wrong_expectation",
          "expr" => lit_int(1),
          "expected" => v_int(2)
        },
        dir
      )
      assert_equal "refuted", report["status"], report.inspect
      assert_equal "expected_mismatch", report["reason"]
      assert_equal true, report.dig("cases", 0, "stage_agreement")
      assert_equal false, report.dig("cases", 0, "expected_matched")
      assert_unknown_boundaries(report)
      assert_equal "unknown", report.dig("certificate", "status")
      refute File.exist?(File.join(dir, "cap_compiler_bridge.lean"))
    end
  end

  def test_tampered_lean_certificate_rejected
    spec = {
      "id" => "tamper_target",
      "expr" => lit_int(1),
      "expected" => v_int(1)
    }
    Dir.mktmpdir("cap-tamper") do |dir|
      report = B.verify(spec, dir)
      assert_equal "proved", report["status"], report.inspect
      cert_path = File.join(dir, "cap_compiler_bridge.lean")
      original = File.binread(cert_path)
      original_sha = Digest::SHA256.hexdigest(original)

      # Digest-based tampering detection fails closed without child Lean run.
      mismatch = B.verify_certificate(dir, "cap_compiler_bridge.lean",
                                      expected_sha256: "0" * 64)
      assert_equal "unknown", mismatch["status"]
      assert_equal "certificate_digest_mismatch", mismatch["reason"]

      # Cryptographic content tampering with the theorem value must be rejected
      # by the Lean kernel itself.
      tampered = original.sub("= some (.int 1)", "= some (.int 999999)")
      refute_equal original, tampered
      tampered_path = File.join(dir, "tampered.lean")
      File.binwrite(tampered_path, tampered)
      checked = B.verify_certificate(dir, "tampered.lean")
      assert_equal "unknown", checked["status"], checked.inspect
      refute_equal "proved", checked["status"]
      refute_equal original_sha, Digest::SHA256.hexdigest(tampered)

      # Missing certificates are rejected as unknown too.
      missing = B.verify_certificate(dir, "does_not_exist.lean")
      assert_equal "unknown", missing["status"]
      assert_equal "certificate_missing", missing["reason"]
    end
  end

  def test_cli_exit_codes_and_reports
    Dir.mktmpdir("cap-cli") do |dir|
      valid_spec = {
        "id" => "cli_valid",
        "expr" => let_bind(
          "x",
          lit_int(7),
          bin("mulInt", var_ref("x"), lit_int(6))
        ),
        "expected" => v_int(42)
      }
      valid_path = File.join(dir, "valid.json")
      File.binwrite(valid_path, JSON.generate(valid_spec))
      valid_out = File.join(dir, "valid_out")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, valid_path, valid_out)
      assert_equal 0, status.exitstatus, "stdout=#{stdout} stderr=#{stderr}"
      parsed = JSON.parse(stdout)
      assert_equal "proved", parsed["status"]
      assert_unknown_boundaries(parsed)
      assert File.file?(File.join(valid_out, "report.json"))
      assert File.file?(File.join(valid_out, "cap_compiler_bridge.lean"))
      persisted = JSON.parse(File.binread(File.join(valid_out, "report.json")))
      assert_equal "proved", persisted["status"]
      assert_equal "proved", persisted.dig("certificate", "status")
      assert_unknown_boundaries(persisted)

      refuted_spec = {
        "id" => "cli_refuted",
        "expr" => lit_int(1),
        "expected" => v_int(2)
      }
      refuted_path = File.join(dir, "refuted.json")
      File.binwrite(refuted_path, JSON.generate(refuted_spec))
      refuted_out = File.join(dir, "refuted_out")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, refuted_path, refuted_out)
      assert_equal 1, status.exitstatus, "stdout=#{stdout} stderr=#{stderr}"
      parsed = JSON.parse(stdout)
      assert_equal "refuted", parsed["status"]
      assert_unknown_boundaries(parsed)
      assert_equal "refuted", JSON.parse(File.binread(File.join(refuted_out, "report.json")))["status"]

      unknown_spec = { "op" => "unsupportedConstructor" }
      unknown_path = File.join(dir, "unknown.json")
      File.binwrite(unknown_path, JSON.generate(unknown_spec))
      unknown_out = File.join(dir, "unknown_out")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, unknown_path, unknown_out)
      assert_equal 1, status.exitstatus, "stdout=#{stdout} stderr=#{stderr}"
      parsed = JSON.parse(stdout)
      assert_equal "unknown", parsed["status"]
      assert_unknown_boundaries(parsed)

      malformed_json_path = File.join(dir, "malformed.json")
      File.binwrite(malformed_json_path, "{not json")
      malformed_out = File.join(dir, "malformed_out")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, malformed_json_path, malformed_out)
      assert_equal 1, status.exitstatus, "stdout=#{stdout} stderr=#{stderr}"
      parsed = JSON.parse(stdout)
      assert_equal "unknown", parsed["status"]
      assert_match(/\Ainvalid_json:/, parsed["reason"])
      assert_unknown_boundaries(parsed)

      # Bad argument / path / output directory conditions exit 2.
      [
        [],
        [valid_path],
        [valid_path, valid_out, "extra"],
        [File.join(dir, "missing.json"), File.join(dir, "missing_out")]
      ].each do |args|
        _stdout, _stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *args)
        assert_equal 2, status.exitstatus, "args=#{args.inspect}"
      end

      blocking_file = File.join(dir, "blocking")
      File.binwrite(blocking_file, "not a directory")
      _stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, TOOL, valid_path, File.join(blocking_file, "sub")
      )
      assert_equal 2, status.exitstatus, "stderr=#{stderr}"
    end
  end
end
