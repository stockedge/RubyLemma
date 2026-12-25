# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/assurance"

class ML50ConformanceTest < Minitest::Test
  C = ML50::Conformance
  Batch = ML50::NativeBatch

  def fixture
    ML50::Assurance.default_fixture_for("ruby")
  end

  def test_kotlin_int_fee_subset
    check_jvm_fee("kotlin")
  end

  def test_scala_int_fee_subset
    check_jvm_fee("scala")
  end

  def test_fortran_int32_fee_subset
    lang = "fortran"
    spec = ML50::Assurance.default_fixture_for(lang)
    expr, types = spec.values_at(:expr, :types)
    adapter = ML50::Adapters
    packet = adapter.parse_to_ir(lang, expr, types: types)
    assert_equal expr, adapter.emit_from_ir(lang, packet)
    [expr.sub(".and.", "&&"), expr.sub("100", "100_int64"), expr.sub("*", "/"),
     expr.sub("qty", "other"), expr + "; stop"].each do |bad|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, bad, types: types) }
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, expr, types: {}) }
    env = { "unit" => -32767, "qty" => -32767 }
    assert_equal({ "status" => "ok", "value" => 1073676289 }, adapter.execute_native(lang, expr, env, types: types))
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      adapter.execute_native(lang, expr, env.merge("qty" => 32768), types: types)
    end
    result = C.verify_language(lang, **spec)
    assert_equal "passed", result.fetch("status")
    assert_equal 100, result.dig("pbt", "valid_passed")
    assert_equal %w[branch operator], result.fetch("counterexamples").keys.sort
  end

  def test_lua_int64_fee_subset
    lang = "lua"
    spec = ML50::Assurance.default_fixture_for(lang)
    expr, types = spec.values_at(:expr, :types)
    adapter = ML50::Adapters
    packet = adapter.parse_to_ir(lang, expr, types: types)
    assert_equal expr, adapter.emit_from_ir(lang, packet)
    [expr.sub("and", "&&"), expr.sub("100", "0100"), expr.sub("*", "//"),
     expr.sub("qty", "other"), expr + "; os.exit()"].each do |bad|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, bad, types: types) }
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, expr, types: {}) }
    env = { "unit" => -32767, "qty" => -32767 }
    assert_equal({ "status" => "ok", "value" => 1073676289 }, adapter.execute_native(lang, expr, env, types: types))
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      adapter.execute_native(lang, expr, env.merge("qty" => 32768), types: types)
    end
    result = C.verify_language(lang, **spec)
    assert_equal "passed", result.fetch("status")
    assert_equal 100, result.dig("pbt", "valid_passed")
    assert_equal %w[branch operator], result.fetch("counterexamples").keys.sort
  end

  def test_vbscript_int32_fee_subset
    lang = "vbscript"
    spec = ML50::Assurance.default_fixture_for(lang)
    expr, types = spec.values_at(:expr, :types)
    adapter = ML50::Adapters
    packet = adapter.parse_to_ir(lang, expr, types: types)
    assert_equal expr, adapter.emit_from_ir(lang, packet)
    [expr.sub("FeeIf", "IIf"), expr.sub("And", "&&"), expr.sub("*", "/"),
     expr.sub("qty", "other"), expr + " : WScript.Quit"].each do |bad|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, bad, types: types) }
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, expr, types: {}) }
    env = { "unit" => -32767, "qty" => -32767 }
    assert_equal({ "status" => "ok", "value" => 1073676289 }, adapter.execute_native(lang, expr, env, types: types))
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      adapter.execute_native(lang, expr, env.merge("qty" => 32768), types: types)
    end
    result = C.verify_language(lang, **spec)
    assert_equal "passed", result.fetch("status")
    assert_equal 100, result.dig("pbt", "valid_passed")
    assert_equal %w[branch operator], result.fetch("counterexamples").keys.sort
  end

  def test_assembly_int64_fee_subset
    lang = "assembly_language"
    spec = ML50::Assurance.default_fixture_for(lang)
    expr, types = spec.values_at(:expr, :types)
    adapter = ML50::Adapters
    packet = adapter.parse_to_ir(lang, expr, types: types)
    assert_equal expr, adapter.emit_from_ir(lang, packet)
    [expr.sub("&&", "and"), expr.sub("100", "0100"), expr.sub("*", "/"),
     expr.sub("qty", "other"), expr + "; ret"].each do |bad|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, bad, types: types) }
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, expr, types: {}) }
    env = { "unit" => -32767, "qty" => -32767 }
    assert_equal({ "status" => "ok", "value" => 1073676289 }, adapter.execute_native(lang, expr, env, types: types))
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      adapter.execute_native(lang, expr, env.merge("qty" => 32768), types: types)
    end
    result = C.verify_language(lang, **spec)
    assert_equal "passed", result.fetch("status")
    assert_equal 100, result.dig("pbt", "valid_passed")
    assert_equal %w[branch operator], result.fetch("counterexamples").keys.sort
  end

  def test_branch_mutation_generalizes_powershell_le_operator
    emitted = "if (($unit -le 100) -and ($qty -le 50)) { $unit * $qty } else { 0 }"
    branch = emitted.include?("<=") ? emitted.sub("<=", "<") : emitted.sub("-le", "-lt")
    assert_equal "if (($unit -lt 100) -and ($qty -le 50)) { $unit * $qty } else { 0 }", branch
    spec = C.prepare("ruby", fixture[:expr], fixture[:types], fixture[:mutant_expr])
    assert_includes spec[:expressions][3], "< 100"
  end

  def check_jvm_fee(lang)
    spec = ML50::Assurance.default_fixture_for(lang)
    expr, types = spec.values_at(:expr, :types)
    adapter = ML50::Adapters
    packet = adapter.parse_to_ir(lang, expr, types: types)
    assert_equal expr, adapter.emit_from_ir(lang, packet)
    [expr.sub("&&", "and"), expr.sub("100", "100L"), expr.sub("*", "/"),
     expr.sub("qty", "qty!!"), expr + "; error()"].each do |bad|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, bad, types: types) }
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, expr, types: {}) }
    env = { "unit" => -32767, "qty" => -32767 }
    assert_equal({ "status" => "ok", "value" => 1073676289 }, adapter.execute_native(lang, expr, env, types: types))
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      adapter.execute_native(lang, expr, env.merge("qty" => 32768), types: types)
    end
  end

  def test_kotlin_dependency_mismatch_prevents_compilation
    check_missing_jars("kotlin", "ML50_KOTLIN", ML50::KotlinRuntime::LOCK)
  end

  def test_scala_dependency_mismatch_prevents_compilation
    check_missing_jars("scala", "SCALA_JARS", ML50::ScalaRuntime::LOCK)
  end

  def check_missing_jars(lang, key, lock)
    previous = ENV[key]
    Dir.mktmpdir do |root|
      ENV[key] = root
      expr = ML50::Assurance.default_fixture_for(lang).fetch(:expr)
      rows = [{ "unit" => 1, "qty" => 2 }]
      assert_equal "unavailable", Batch.run(lang, [expr] * 4, rows).fetch("status")
      first = File.readlines(lock).first.split.last
      File.binwrite(File.join(root, first), "changed")
      result = Batch.run(lang, [expr] * 4, rows)
      assert_match(/digest mismatch/, result.fetch("reason"))
      assert_empty result.fetch("commands")
    end
  ensure
    ENV[key] = previous
  end

  def test_vb_checked_integer_fee_subset
    lang = "visual_basic"
    spec = ML50::Assurance.default_fixture_for(lang)
    expr, types = spec.values_at(:expr, :types)
    adapter = ML50::Adapters
    packet = adapter.parse_to_ir(lang, expr, types: types)
    assert_equal expr, adapter.emit_from_ir(lang, packet)
    [expr.sub("If", "IIf"), expr.sub("AndAlso", "And"), expr.sub("*", "/"),
     expr.sub("qty", "other"), expr + " : End"].each do |bad|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, bad, types: types) }
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, expr, types: {}) }
    env = { "unit" => -32767, "qty" => -32767 }
    assert_equal({ "status" => "ok", "value" => 1073676289 }, adapter.execute_native(lang, expr, env, types: types))
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      adapter.execute_native(lang, expr, env.merge("qty" => 32768), types: types)
    end
    result = C.verify_language(lang, **spec)
    assert_equal "passed", result.fetch("status")
    assert_equal 100, result.dig("pbt", "valid_passed")
    assert_equal %w[branch operator], result.fetch("counterexamples").keys.sort
  end

  def test_perl_integer_fee_subset
    spec = ML50::Assurance.default_fixture_for("perl")
    adapter = ML50::Adapters
    expr = spec.fetch(:expr)
    types = spec.fetch(:types)
    packet = adapter.parse_to_ir("perl", expr, types: types)
    assert_equal expr, adapter.emit_from_ir("perl", packet)
    [expr.delete("$"), expr.sub("100", "0100"), expr.sub("*", "/"),
     expr.sub("$qty", "$other"), expr + "; exit"].each do |bad|
      assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir("perl", bad, types: types) }
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir("perl", expr, types: {}) }
    env = { "unit" => -1, "qty" => 50 }
    assert_equal({ "status" => "ok", "value" => -50 }, adapter.execute_native("perl", expr, env, types: types))
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      adapter.execute_native("perl", expr, env.merge("qty" => "50"), types: types)
    end
    result = C.verify_language("perl", **spec)
    assert_equal "passed", result.fetch("status")
    assert_equal 100, result.dig("pbt", "valid_passed")
    assert_equal %w[branch operator], result.fetch("counterexamples").keys.sort
  end

  def test_corpus_contains_both_edges_and_independent_seeded_trials
    domains = fixture.fetch(:domains)
    boundary, trials = C.corpus(domains, 91, 100)
    assert_equal 37, boundary.size
    [99, 100, 101].product([49, 50, 51]).each do |unit, qty|
      assert_includes boundary, { "unit" => unit, "qty" => qty }
    end
    assert_equal 100, trials.size
    refute_empty trials - boundary
    assert_equal trials, C.corpus(domains, 91, 100).last
    refute_equal trials, C.corpus(domains, 92, 100).last
    [{}, domains.merge("qty" => []), domains.merge("unit" => [nil])].each do |bad|
      assert_raises(ArgumentError) { C.corpus(bad, 91, 100) }
    end
  end

  def test_real_timeout_crash_and_all_rejected
    rows = [{ "unit" => 10, "qty" => 2 }]
    { "sleep(30)" => "timeout", "exit(17)" => "error", "nil" => "error" }.each do |expr, status|
      actual = Batch.run("ruby", [expr, "0", "0", "0"], rows, timeout_ms: status == "timeout" ? 150 : 10_000)
      assert_equal status, actual["status"]
      refute actual.key?("values")
      assert_equal 17, actual["commands"].first["exit_code"] if expr == "exit(17)"
    end
    report = C.verify_language("ruby", **fixture.merge(expr: "unit / qty", mutant_expr: "unit / qty"))
    assert_equal "failed", report["status"]
    assert_equal "not_run", report["pbt"]["status"]
    assert_equal 0, report["pbt"]["trials"]
    assert_equal "not_run", report["mutation"]["status"]
  end

  def test_uncaught_mutation_blocks_success
    report = C.verify_language("ruby", **fixture.merge(mutant_expr: fixture[:expr]))
    assert_equal "failed", report["status"]
    assert_equal "survived", report["mutation"]["status"]
    refute report["counterexamples"].key?("operator")
    assert report.dig("counterexamples", "branch", "reproduced")
  end

  def test_replay_requires_the_same_mutant_value_and_fixture
    spec = C.prepare("ruby", fixture[:expr], fixture[:types], fixture[:mutant_expr])
    row = C.replay("ruby", "operator", 1, 1, **fixture).fetch("observation")
    assert C.witnessed?(row, "operator")
    digest = C.witness_digest("ruby", spec, "operator", row)
    reordered = row.merge("env" => row.fetch("env").to_a.reverse.to_h)
    assert_equal digest, C.witness_digest("ruby", spec, "operator", reordered)
    changed = row.merge("operator" => 99)
    assert C.witnessed?(changed, "operator")
    different = C.witness_digest("ruby", spec, "operator", changed)
    refute C.replay("ruby", "operator", 1, 1, **fixture, expected_digest: different).fetch("reproduced")
    alternate = fixture.merge(expr: fixture[:expr].sub("100", "101"), mutant_expr: fixture[:mutant_expr].sub("100", "101"))
    replay = C.replay("ruby", "operator", 1, 1, **alternate, expected_digest: digest)
    assert_equal row, replay.fetch("observation")
    refute replay.fetch("reproduced")
  end

  def test_independent_reruns_of_shrunk_inputs
    report = C.verify_language("ruby", **fixture)
    assert_equal "passed", report["status"]
    assert_equal 137, report["runs"].first["count"]
    %w[operator branch].each do |kind|
      witness = report["counterexamples"].fetch(kind)
      assert_operator witness["input"].values.sum(&:abs), :<, witness["original_input"].values.sum(&:abs)
      args = witness.fetch("command").split
      assert_equal %w[ruby tools/ml50_conformance.rb replay ruby] + [kind], args.first(5)
      output, status = Open3.capture2(RbConfig.ruby, *args.drop(1), chdir: File.expand_path("..", __dir__))
      assert status.success?
      replay = JSON.parse(output)
      assert replay["reproduced"]
      assert_equal witness["observation"], replay["observation"]
      assert_equal witness.fetch("shrunk_observation"), replay.fetch("observation")
      assert_equal witness.fetch("witness_sha256"), args.fetch(7)
      args[7] = "0" * 64
      output, status = Open3.capture2(RbConfig.ruby, *args.drop(1), chdir: File.expand_path("..", __dir__))
      refute status.success?
      rejected = JSON.parse(output)
      refute rejected.fetch("reproduced")
      assert_equal witness.fetch("observation"), rejected.fetch("observation")
    end
    refute C.replay("ruby", "branch", 0, 0, **fixture)["reproduced"]
  end

  def test_ecmascript_negative_zero_has_a_distinct_transport
    rows = [{ "unit" => -1, "qty" => 0 }]
    line = '[0,-1,0,"-0","-0",-1,"-0"]'
    assert_raises(ArgumentError) { Batch.decode(line, rows) }
    decoded = Batch.decode(line, rows, signed_zero: true).first
    assert_equal(-Float::INFINITY, 1.0 / decoded.first)
  end

  def test_mixed_boolean_integer_equality_follows_the_language
    adapter = ML50::Adapters
    %w[python c cpp ruby javascript typescript].each do |lang|
      eq = %w[javascript typescript].include?(lang) ? "===" : "=="
      coerces = %w[python c cpp].include?(lang)
      [[true, 1], [false, 0], [true, 2], [false, -1]].each do |boolean, number|
        token = lang == "python" ? boolean.to_s.capitalize : boolean.to_s
        expected = { "status" => "ok", "value" => coerces && number == (boolean ? 1 : 0) }
        [[token, number], [number, token]].each do |l, r|
          source = "#{l} #{eq} #{r}"
          packet = adapter.parse_to_ir(lang, source)
          emitted = adapter.emit_from_ir(lang, packet)
          assert_equal packet["ir"], adapter.parse_to_ir(lang, emitted)["ir"]
          observed = ML50::AdapterSDK.eval_ir(packet["ir"], {}, profile_id: packet["profile_id"])
          assert_equal expected, observed, "#{lang}: #{source}"
          native = adapter.execute_native(lang, emitted, {}, types: { "__return__" => "bool" })
          assert_equal expected, native, "#{lang}: #{emitted}"
        end
      end
    end
  end

  def test_ruby_and_python_preserve_selected_operands_and_skip_missing_names
    adapter = ML50::Adapters
    %w[ruby python].each do |lang|
      ruby = lang == "ruby"
      null = ruby ? "nil" : "None"
      { "0 and 7" => ruby ? 7 : 0, "0 or 7" => ruby ? 0 : 7,
        '"" or 9' => ruby ? "" : 9, '"" and 9' => ruby ? 9 : "",
        "1 and 2 and 3" => 3, "1 and #{null}" => nil, "#{null} and missing" => nil,
        '"猫" or missing' => "猫", "1 or 2 and 3" => ruby ? 3 : 1 }.each do |source, expected|
        types = source.include?("missing") ? { "missing" => "int" } : {}
        packet = adapter.parse_to_ir(lang, source, types: types)
        emitted = adapter.emit_from_ir(lang, packet)
        assert_equal packet["ir"], adapter.parse_to_ir(lang, emitted, types: types)["ir"]
        observed = ML50::AdapterSDK.eval_ir(packet["ir"], {}, profile_id: packet["profile_id"])
        assert_equal({ "status" => "ok", "value" => expected }, observed)
        [source, emitted].each do |expr|
          assert_equal observed, adapter.execute_native(lang, expr, {}), "#{lang}: #{expr}"
        end
      end
    end
  end

  def test_ecmascript_logical_operators_return_operands_through_round_trip
    adapter = ML50::Adapters
    %w[javascript typescript].each do |lang|
      { "0 && missing" => 0, "7 || missing" => 7, '"" || 9' => 9,
        '1 && "猫\n🙂"' => "猫\n🙂", "3 && 4 || 5" => 4, "0 || false" => false,
        '1 === "1"' => false, "0 / 0 || 2" => 2 }.each do |source, expected|
        types = source.include?("missing") ? { "missing" => "int" } : {}
        packet = adapter.parse_to_ir(lang, source, types: types)
        emitted = adapter.emit_from_ir(lang, packet)
        assert_equal packet["ir"], adapter.parse_to_ir(lang, emitted, types: types)["ir"]
        observed = ML50::AdapterSDK.eval_ir(packet["ir"], {}, profile_id: packet["profile_id"])
        assert_equal({ "status" => "ok", "value" => expected }, observed)
        [source, emitted].each do |expr|
          assert_equal observed, adapter.execute_native(lang, expr, {}), "#{lang}: #{expr}"
        end
      end
      ['1 == "1"', "1 and 2", "1 or 2", "010", "--1", '"\x41"'].each do |source|
        assert_raises(ML50::AdapterSDK::UnsupportedSyntax) { adapter.parse_to_ir(lang, source) }
      end
    end
  end

  def test_single_ecmascript_observations_preserve_zero_sign_and_reject_nonfinite
    %w[javascript typescript].each do |lang|
      spec = ML50::Assurance.default_fixture_for(lang)
      [[-1, 0, -1], [0, -1, -1], [0, 0, 1], [101, -1, 1]].each do |unit, qty, sign|
        env = { "unit" => unit, "qty" => qty }
        result = ML50::Adapters.execute_native(lang, spec.fetch(:expr), env, types: spec.fetch(:types))
        assert_equal "ok", result["status"], result.inspect
        assert_equal sign * Float::INFINITY, 1.0 / result.fetch("value")
      end
      %w[1/0 0/0].each do |expr|
        refute_equal "ok", ML50::Adapters.execute_native(lang, expr, {})["status"]
      end
    end
  end
end
