# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/assurance"
require_relative "../lib/ml50/profile_probe"

class ML50ProfileTest < Minitest::Test
  SDK = ML50::AdapterSDK
  A = ML50::Adapters
  C = ML50::Conformance

  def literal(value)
    { "kind" => "lit", "value" => value }
  end

  def binary(op, left, right)
    { "kind" => "bin", "op" => op, "lhs" => literal(left), "rhs" => literal(right) }
  end

  def model(profile)
    reads = 0
    env = { "touch" => true }
    env.define_singleton_method(:key?) { |key| reads += 1; super(key) }
    value = lambda do |expr|
      outcome = SDK.eval_ir(expr, env, profile_id: profile)
      assert_equal "ok", outcome["status"]
      outcome.fetch("value")
    end
    zero = SDK.eval_ir(binary("div", 1, 0), env, profile_id: profile)
    assert_equal "err", zero["status"]
    short = binary("and", false, true).merge("rhs" => { "kind" => "var", "name" => "touch" })
    pair = [value.call(short), reads]
    assert_equal true, value.call(short.merge("lhs" => literal(true)))
    assert_equal 1, reads
    {
      "neg_lhs" => value.call(binary("div", -3, 2)), "neg_rhs" => value.call(binary("div", 3, -2)),
      "zero" => zero.fetch("kind"), "max_plus_one" => value.call(binary("add", 2**63 - 1, 1)),
      "null" => value.call(literal(nil)), "short_circuit" => pair, "unicode" => value.call(literal("猫🙂"))
    }
  end

  def test_independent_oracles
    { "ruby_4" => [A::RUBY_BIN, "rb", /ruby 4\./], "python_3_12" => [A::PYTHON_BIN, "py", /Python 3\.12\./] }.each do |profile, (command, ext, version)|
      runtime = SDK.run_sandboxed([command, "--version"])
      assert_equal "ok", runtime["status"]
      assert_match version, runtime["stdout"]
      path = File.expand_path("fixtures/ml50/oracles/#{profile}.#{ext}", __dir__)
      native = SDK.run_sandboxed([command, path])
      assert_equal "ok", native["status"], native["stderr"]
      assert_equal model(profile), JSON.parse(native.fetch("stdout")), profile
    end
  end

  def test_null_and_unicode_survive_source_round_trip
    { "ruby" => "nil", "python" => "None" }.each do |language, null|
      [null, '"猫🙂"'].each do |source|
        packet = A.parse_to_ir(language, source)
        emitted = A.emit_from_ir(language, packet)
        assert_equal packet.fetch("ir"), A.parse_to_ir(language, emitted).fetch("ir")
        assert_equal literal(source == null ? nil : "猫🙂"), packet.fetch("ir")
      end
    end
  end

  def test_number_division_and_rounding
    %w[javascript typescript].each do |language|
      profile = A.profile_for(language)
      packet = A.parse_to_ir(language, "-3 / 2")
      emitted = A.emit_from_ir(language, packet)
      refute_includes emitted, "trunc"
      reparsed = A.parse_to_ir(language, emitted)
      assert_equal(-1.5, SDK.eval_ir(reparsed["ir"], {}, profile_id: profile).fetch("value"))
      assert_equal 2**53, SDK.eval_ir(binary("add", 2**53, 1), {}, profile_id: profile).fetch("value")
      assert SDK.eval_ir(binary("div", 0, 0), {}, profile_id: profile).fetch("value").nan?
      assert_equal Float::INFINITY, SDK.eval_ir(binary("div", 1, 0), {}, profile_id: profile).fetch("value")
    end
  end

  def test_checked_overflow_and_sqlite_are_distinct
    assert_equal "sqlite_3", A.profile_for("sql")
    assert_raises(SDK::ProfileMismatch) { SDK.profile!("sql_ansi") }
    assert_equal SDK::LANGUAGE_PROFILES.values.sort, ML50::ProfileProbe::FILES.keys.sort
    assert_equal "overflow_panic", ML50::ProfileProbe.model("rust_1")["max_plus_one"]
    assert_equal "overflow_ub", ML50::ProfileProbe.model("c_17")["max_plus_one"]
    assert_instance_of Float, ML50::ProfileProbe.model("sqlite_3")["max_plus_one"]
    assert_nil ML50::ProfileProbe.model("sqlite_3")["zero"]
  end

  def test_every_cross_profile_substitution_is_rejected_even_with_fresh_hash
    SDK::LANGUAGE_PROFILES.each do |language, profile|
      fields = { language: language, source_span: { "start_line" => 1, "end_line" => 1 },
                 types: {}, symbol_resolution: {}, ir: literal(1) }
      packet = SDK.build_ir_packet(**fields, profile_id: profile)
      SDK::LANGUAGE_PROFILES.each do |other, wrong|
        next if profile == wrong

        assert_raises(SDK::ProfileMismatch) { SDK.build_ir_packet(**fields, profile_id: wrong) }
        assert_raises(SDK::ProfileMismatch) { A.emit_from_ir(other, packet) }
      end
    end
  end

  def test_packet_requires_typed_free_variables_and_ordered_spans
    var = { "kind" => "var", "name" => "x" }
    fields = { language: "ruby", profile_id: "ruby_4", source_span: { "start_line" => 1, "end_line" => 1 },
               types: { "x" => "int" }, symbol_resolution: { "x" => { "resolved" => true, "scope" => "param" } }, ir: var }
    [{ types: {} }, { symbol_resolution: {} }, { symbol_resolution: { "x" => { "resolved" => false, "scope" => "param" } } },
     { source_span: { "start_line" => 2, "end_line" => 1 } }].each do |mutation|
      assert_raises(SDK::SchemaViolation) { SDK.build_ir_packet(**fields.merge(mutation)) }
    end
    bound = { "kind" => "let", "name" => "x", "val" => literal(0), "body" => var }
    assert SDK.build_ir_packet(**fields.merge(types: {}, symbol_resolution: {}, ir: bound))
  end

  def test_incomplete_or_mismatched_results_never_pass
    ok = { "status" => "ok", "value" => 1 }
    [{ "status" => "err" }, { "status" => "timeout" }, { "status" => "ok" }].each do |bad|
      refute C.same_success?(bad, bad)
      refute C.same_success?(ok, bad)
    end
    refute C.same_success?(ok, ok.merge("value" => 1.0))
    assert_raises(ArgumentError) { C.verify_language("ruby", **ML50::Assurance.default_fixture_for("ruby"), pbt_trials: 0) }
    assert_equal "error", A.parse_native_json("status" => "ok", "stdout" => '{"status":"error"}')["status"]
  end
end
