# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/ml50/adapter_sdk"
require_relative "../lib/ml50/sdk"

# Contract, fail-closed, sandbox, and cross-language negative tests for the
# ML50 adapter SDK.  Positive responses come from the real adapters; schema
# negatives are checked against checked-in fixtures and in-memory mutations.
class ML50SDKTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  S = ML50::SDK
  TOOL = File.join(ROOT, "tools/ml50_adapter_sdk.rb")
  FIXTURES = File.join(ROOT, "test/fixtures/ml50")
  LANGS = %w[ruby python typescript].freeze
  RESPONSE_CACHE = {}

  def host
    @host ||= S::Host.new(root: ROOT)
  end

  def positive_path(language)
    {
      "ruby" => "positive/arith.rb", "python" => "positive/arith.py",
      "typescript" => "positive/arith.ts", "rust" => "positive/arith.rs",
      "kotlin" => "positive/arith.kt"
    }.fetch(language)
  end

  def branch_path(language)
    {
      "ruby" => "positive/branch.rb", "python" => "positive/branch.py",
      "typescript" => "positive/branch.ts", "rust" => "positive/branch.rs",
      "kotlin" => "positive/branch.kt"
    }.fetch(language)
  end

  def response(language)
    cached = RESPONSE_CACHE[language]
    return Marshal.load(Marshal.dump(cached)) if cached

    result = host.run(language: language, source_path: File.join(FIXTURES, positive_path(language)), timeout_ms: 20_000)
    assert_equal "ok", result["outcome"], "#{language} positive failed: #{result['diagnostics'].inspect}"
    parsed = result.fetch("response")
    RESPONSE_CACHE[language] = Marshal.load(Marshal.dump(parsed))
    Marshal.load(Marshal.dump(parsed))
  end

  def test_ruby_positive_executes_and_validates
    result = host.run(language: "ruby", source_path: File.join(FIXTURES, "positive/arith.rb"))
    assert_equal "ok", result["outcome"]
    assert_equal 0, result["exit_code"]
    assert_equal true, result["success"]
    assert_equal false, result["failure"]
    assert_equal false, result["timed_out"]
    assert_equal 7, result.dig("response", "execution", "value")
    assert_empty result["diagnostics"]
  end

  def test_python_positive_executes_and_validates
    result = host.run(language: "python", source_path: File.join(FIXTURES, "positive/arith.py"))
    assert_equal "ok", result["outcome"]
    assert_equal 7, result.dig("response", "execution", "value")
  end

  def test_python_floor_division_preserves_operator_and_signs
    Dir.mktmpdir do |dir|
      path = File.join(dir, "division.py")
      { "-7 // 3" => -3, "7 // -3" => -3, "7 % -3" => -2,
        "-7 % 3" => 2, "123456789012345678901234567890 // 3" => 41152263004115226300411522630 }.each do |source, expected|
        File.write(path, source)
        result = host.run(language: "python", source_path: path)
        assert_equal "ok", result["outcome"], result["diagnostics"].inspect
        parsed = result.fetch("response")
        assert_equal expected, parsed.dig("execution", "value")
        assert_includes parsed.dig("artifacts", "emitted", "text"), source.split[1]
        instructions = parsed.dig("program", "lowered", "instructions")
        instructions.find { |ins| ins["op"] == "binary" }["operator"] = "/"
        assert_includes S::Schema.validate_response(parsed).codes, "E_LOWERED_OPERATOR"
      end
      { "7 / 2" => "unsupported", "7 // 0" => "rejected", "7 % 0" => "rejected" }.each do |source, status|
        File.write(path, source)
        result = host.run(language: "python", source_path: path)
        assert_equal status, result.dig("response", "status"), result["diagnostics"].inspect
        refute result["success"]
      end
    end
  end

  def test_typescript_positive_executes_and_validates
    result = host.run(language: "typescript", source_path: File.join(FIXTURES, "positive/arith.ts"))
    assert_equal "ok", result["outcome"]
    assert_equal 7, result.dig("response", "execution", "value")
  end

  def test_every_node_carries_span_type_symbol_and_hash
    LANGS.each do |language|
      parsed = response(language)
      nodes = parsed.dig("program", "nodes")
      refute_empty nodes
      nodes.each do |node|
        assert node.key?("span"), "#{language} #{node['id']} missing span"
        assert node.key?("type"), "#{language} #{node['id']} missing type"
        assert node.key?("symbol"), "#{language} #{node['id']} missing symbol"
        assert node.key?("content_hash"), "#{language} #{node['id']} missing content_hash"
        assert_equal 64, node["content_hash"].length
        assert_equal S::NodeHash.digest(node), node["content_hash"], "#{language} #{node['id']} hash mismatch"
        assert_equal parsed.dig("source", "content_sha256"), node.dig("span", "source_sha256")
      end
    end
  end

  def test_unknown_schema_version_fails_closed
    parsed = response("ruby")
    parsed["schema_version"] = "ml50.ir/999"
    result = S::Schema.validate_response(parsed)
    refute result.valid?
    assert_includes result.codes, "E_UNSUPPORTED_SCHEMA_VERSION"
  end

  def test_unknown_node_kind_fails_closed
    parsed = response("ruby")
    parsed.dig("program", "nodes").find { |node| node["kind"] != "program" }["kind"] = "mystery_node"
    result = S::Schema.validate_response(parsed)
    refute result.valid?
    assert_includes result.codes, "E_UNKNOWN_NODE"
  end

  def test_missing_mandatory_node_fields_fail_closed
    fixtures = {
      "missing_span.json" => "E_MISSING_SPAN",
      "missing_type.json" => "E_MISSING_TYPE",
      "missing_symbol.json" => "E_MISSING_SYMBOL",
      "missing_hash.json" => "E_MISSING_HASH"
    }
    fixtures.each do |name, code|
      parsed = JSON.parse(File.read(File.join(FIXTURES, "invalid", name)))
      result = S::Schema.validate_response(parsed)
      refute result.valid?, "#{name} should be invalid"
      assert_includes result.codes, code, "#{name} should report #{code}, got #{result.codes.inspect}"
    end
  end

  def test_unknown_node_and_version_fixtures_are_rejected
    checks = {
      "unknown_node.json" => "E_UNKNOWN_NODE",
      "unknown_version.json" => "E_UNSUPPORTED_SCHEMA_VERSION"
    }
    checks.each do |name, code|
      parsed = JSON.parse(File.read(File.join(FIXTURES, "invalid", name)))
      assert_includes S::Schema.validate_response(parsed).codes, code
    end
  end

  def test_tampered_node_hash_is_rejected
    parsed = response("ruby")
    node = parsed.dig("program", "nodes").find { |candidate| candidate["kind"] == "literal" }
    node["value"] = 99
    result = S::Schema.validate_response(parsed)
    assert_includes result.codes, "E_NODE_HASH_MISMATCH"
  end

  def test_source_hash_mismatch_is_rejected
    parsed = response("ruby")
    request = {
      "schema_version" => S::REQUEST_SCHEMA_VERSION,
      "protocol_version" => S::PROTOCOL_VERSION,
      "request_id" => parsed["request_id"],
      "language" => parsed["language"],
      "adapter_id" => parsed.dig("adapter", "id"),
      "source" => {
        "name" => parsed.dig("source", "name"),
        "content_sha256" => parsed.dig("source", "content_sha256")
      }
    }
    parsed["source"]["content_sha256"] = "0" * 64
    result = S::Schema.validate_response(parsed, request: request)
    assert_includes result.codes, "E_SOURCE_HASH_MISMATCH"
    assert_includes result.codes, "E_SPAN_HASH_MISMATCH"
  end

  def test_unresolved_symbol_is_rejected
    parsed = response("ruby")
    reference = parsed.dig("program", "nodes").find { |node| node.dig("symbol", "role") == "reference" }
    reference["symbol"]["id"] = "s999"
    assert_includes S::Schema.validate_response(parsed).codes, "E_UNRESOLVED_SYMBOL"
  end

  def test_unknown_type_is_rejected
    parsed = response("ruby")
    node = parsed.dig("program", "nodes").find { |candidate| candidate["kind"] == "literal" }
    node["type"]["id"] = "t_missing"
    assert_includes S::Schema.validate_response(parsed).codes, "E_UNKNOWN_TYPE"
  end

  def test_response_cannot_inflate_the_source_size_to_hide_a_forged_span
    parsed = response("ruby")
    request = parsed.slice("request_id", "language").merge("source" => parsed.fetch("source").dup)
    parsed["source"]["byte_size"] += 100
    node = parsed.dig("program", "nodes").first
    node["span"]["end_byte"] = parsed["source"]["byte_size"]
    node["content_hash"] = S::NodeHash.digest(node)
    result = S::Schema.validate_response(parsed, request: request)
    assert_includes result.codes, "E_SOURCE_SIZE"
    refute_includes result.codes, "E_NODE_HASH_MISMATCH"
  end

  def test_rehashed_invalid_span_is_rejected
    [{ "start_line" => 3, "end_line" => 2 },
     { "start_line" => 1, "end_line" => 1, "start_column" => 5, "end_column" => 4 },
     { "source_sha256" => 1 }].each do |change|
      parsed = response("ruby")
      node = parsed.dig("program", "nodes").first
      node["span"].merge!(change)
      node["content_hash"] = S::NodeHash.digest(node)
      codes = S::Schema.validate_response(parsed).codes
      assert_includes codes, change.key?("source_sha256") ? "E_MISSING_SPAN" : "E_SPAN_RANGE"
      refute_includes codes, "E_NODE_HASH_MISMATCH"
    end
  end

  def test_lowered_symbol_references_are_bound_to_the_original_node
    LANGS.product(%w[load store], %w[missing dangling swapped]).each do |lang, op, mutation|
      parsed = response(lang)
      instruction = parsed.dig("program", "lowered", "instructions").find { |i| i["op"] == op }
      case mutation
      when "missing" then instruction.delete("symbol_id")
      when "dangling" then instruction["symbol_id"] = "absent"
      when "swapped"
        other = parsed.dig("program", "symbols").find { |s| s["id"] != instruction["symbol_id"] }
        instruction["symbol_id"] = other.fetch("id")
        instruction["symbol_name"] = other.fetch("name")
      end
      assert_includes S::Schema.validate_response(parsed).codes, "E_UNRESOLVED_SYMBOL", [lang, op, mutation].inspect
    end
  end

  def test_lowered_operands_must_precede_their_uses
    %w[self duplicate missing return].each do |mutation|
      parsed = response("ruby")
      instructions = parsed.dig("program", "lowered", "instructions")
      binary = instructions.find { |i| i["op"] == "binary" }
      case mutation
      when "self" then binary["left"] = binary.fetch("dst")
      when "duplicate" then binary["dst"] = binary.fetch("right")
      when "missing" then binary.delete("dst")
      when "return" then instructions.pop
      end
      assert_includes S::Schema.validate_response(parsed).codes, mutation == "return" ? "E_LOWERED" : "E_LOWERED_REGISTER"
    end
  end

  def test_unknown_lir_op_fails_closed
    parsed = response("ruby")
    parsed.dig("program", "lowered", "instructions").first["op"] = "mystery_op"
    assert_includes S::Schema.validate_response(parsed).codes, "E_UNKNOWN_LIR_OP"
  end

  def test_response_diagnostics_are_deterministic
    first = host.run(language: "ruby", source_path: File.join(FIXTURES, "negative/type_error.rb"))
    second = host.run(language: "ruby", source_path: File.join(FIXTURES, "negative/type_error.rb"))
    assert_equal "rejected", first["outcome"]
    assert_equal first["response_sha256"], second["response_sha256"]
    assert_equal first["response"]["diagnostics"], second["response"]["diagnostics"]
    assert_equal first["response"]["diagnostics"], S::Diagnostics.sort(first["response"]["diagnostics"])
  end

  def test_emitted_artifact_hash_matches_text
    LANGS.each do |language|
      parsed = response(language)
      emitted = parsed.dig("artifacts", "emitted")
      assert emitted["text"].end_with?("\n"), "#{language} emitted source should end with a newline"
      assert_equal Digest::SHA256.hexdigest(emitted["text"].b), emitted["sha256"]
    end
  end

  def test_emitted_sources_round_trip_through_their_adapters
    LANGS.each do |language|
      emitted = response(language).dig("artifacts", "emitted", "text")
      Dir.mktmpdir("ml50-roundtrip-") do |dir|
        path = File.join(dir, File.basename(positive_path(language)))
        File.binwrite(path, emitted)
        result = host.run(language: language, source_path: path, timeout_ms: 20_000)
        assert_equal "ok", result["outcome"], "#{language} emitted source did not re-parse: #{result['diagnostics'].inspect}"
        assert_equal 7, result.dig("response", "execution", "value")
      end
    end
  end

  def test_diagnostics_stage_returns_typed_program_without_lowering
    LANGS.each do |language|
      result = host.run(language: language, source_path: File.join(FIXTURES, positive_path(language)), stage: "diagnostics")
      assert_equal "ok", result["outcome"], "#{language}: #{result['diagnostics'].inspect}"
      program = result.dig("response", "program")
      refute_nil program
      refute program.key?("lowered")
      refute result["response"].key?("execution")
      assert_empty result["response"]["diagnostics"]
    end
  end

  def test_stage_parse_omits_lowering_and_execution
    result = host.run(language: "ruby", source_path: File.join(FIXTURES, "positive/arith.rb"), stage: "parse")
    assert_equal "ok", result["outcome"]
    refute result["response"]["program"].key?("lowered")
    refute result["response"].key?("execution")
  end

  def test_adapter_rejects_unsupported_request_version
    Dir.mktmpdir("ml50-version-") do |dir|
      bytes = File.binread(File.join(FIXTURES, "positive/arith.rb"))
      request = {
        "schema_version" => "ml50.adapter-request/999",
        "protocol_version" => S::PROTOCOL_VERSION,
        "request_id" => "req-version",
        "language" => "ruby",
        "adapter_id" => "ml50-ruby",
        "source" => {
          "name" => "arith.rb",
          "text" => bytes.dup.force_encoding(Encoding::UTF_8),
          "content_sha256" => S::CanonicalJSON.sha256(bytes),
          "byte_size" => bytes.bytesize
        },
        "options" => { "stage" => "all", "max_steps" => 1000 }
      }
      request_path = File.join(dir, "request.json")
      response_path = File.join(dir, "response.json")
      File.binwrite(request_path, S::CanonicalJSON.dump(request))
      command = host.registry.fetch("ruby").command +
                ["--protocol-version", "1", "--request", request_path, "--response", response_path]
      runner = S::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
      result = runner.run(command, timeout_ms: 20_000, cwd: dir)
      assert_equal 3, result.exit_code
      response = JSON.parse(File.read(response_path))
      assert_equal "unsupported", response["status"]
      assert_includes response["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_UNSUPPORTED_SCHEMA_VERSION"
    end
  end

  def test_cross_language_source_extension_mismatch_is_rejected_without_spawning
    result = host.run(language: "ruby", source_path: File.join(FIXTURES, "positive/arith.py"))
    assert_equal "config_error", result["outcome"]
    assert_equal 2, result["exit_code"]
    assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_SOURCE_LANGUAGE_MISMATCH"
    refute result.key?("process")
  end

  def test_adapter_response_language_mismatch_is_rejected
    result = host_with_fake("wrong_language").run(
      language: "ruby", source_path: File.join(FIXTURES, "positive/arith.rb"), timeout_ms: 20_000
    )
    assert_equal "invalid_response", result["outcome"]
    assert_equal false, result["success"]
    assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_ADAPTER_MISROUTING"
  end

  def test_protocol_and_lir_version_mismatch_have_dedicated_exit
    { "unknown_lir" => "E_UNSUPPORTED_LIR_VERSION",
      "float_protocol" => "E_UNSUPPORTED_PROTOCOL_VERSION" }.each do |mode, code|
      result = host_with_fake(mode).run(language: "ruby",
        source_path: File.join(FIXTURES, "positive/arith.rb"), timeout_ms: 20_000)
      assert_equal "unsupported_version", result["outcome"], mode
      assert_equal 3, result["exit_code"]
      refute result["success"]
      assert_includes result["host_diagnostics"].map { |entry| entry["code"] }, code
    end
    invalid = S::Schema.validate_request({ "protocol_version" => 1.0 })
    assert_includes invalid.codes, "E_UNSUPPORTED_PROTOCOL_VERSION"
  end

  def test_timeout_is_neither_success_nor_failure
    result = host_with_fake("timeout").run(
      language: "ruby", source_path: File.join(FIXTURES, "positive/arith.rb"), timeout_ms: 600
    )
    assert_equal "timeout", result["outcome"]
    assert_equal 124, result["exit_code"]
    assert_equal true, result["timed_out"]
    assert_equal false, result["success"]
    assert_equal false, result["failure"]
    assert_nil result["response"]
  end

  def test_crash_is_classified_separately
    result = host_with_fake("crash").run(
      language: "ruby", source_path: File.join(FIXTURES, "positive/arith.rb"), timeout_ms: 20_000
    )
    assert_equal "crash", result["outcome"]
    assert_equal 70, result["exit_code"]
    assert_equal true, result["failure"]
    assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_ADAPTER_CRASH"
  end

  def test_partial_output_is_a_protocol_error
    result = host_with_fake("partial").run(
      language: "ruby", source_path: File.join(FIXTURES, "positive/arith.rb"), timeout_ms: 20_000
    )
    assert_equal "protocol_error", result["outcome"]
    assert_equal 65, result["exit_code"]
    assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_PARTIAL_OUTPUT"
  end

  def test_unknown_version_is_exit_3_and_not_success
    result = host_with_fake("unknown_version").run(
      language: "ruby", source_path: File.join(FIXTURES, "positive/arith.rb"), timeout_ms: 20_000
    )
    assert_equal "unsupported_version", result["outcome"]
    assert_equal 3, result["exit_code"]
    assert_equal false, result["success"]
    assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_UNSUPPORTED_SCHEMA_VERSION"
  end

  def test_no_shell_interpretation_of_arguments
    Dir.mktmpdir("ml50-injection-") do |dir|
      marker = File.join(dir, "pwned.txt")
      payload = "literal; touch #{marker} & echo pwned > #{marker} $(touch #{marker})"
      runner = S::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
      result = runner.run([RbConfig.ruby, "-e", "print ARGV[0]", payload], timeout_ms: 10_000, cwd: dir)
      assert_equal 0, result.exit_code
      assert_equal payload, result.stdout
      refute File.exist?(marker), "shell metacharacters must not create files"
      assert_equal payload, result.argv.last
    end
  end

  def test_sandbox_environment_is_scrubbed
    previous = ENV["ML50_LEAK_TEST"]
    ENV["ML50_LEAK_TEST"] = "leaked"
    Dir.mktmpdir("ml50-env-") do |dir|
      runner = S::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
      result = runner.run([RbConfig.ruby, "-e", 'print ENV.fetch("ML50_LEAK_TEST", "missing")'],
                          timeout_ms: 10_000, cwd: dir)
      assert_equal "missing", result.stdout
    end
  ensure
    previous.nil? ? ENV.delete("ML50_LEAK_TEST") : ENV["ML50_LEAK_TEST"] = previous
  end

  def test_go_reports_actual_availability
    adapter = host.registry.fetch("go")
    if adapter.available?
      result = host.run(language: "go", source_path: File.join(FIXTURES, "positive/arith.go"), timeout_ms: 120_000)
      assert_equal "ok", result["outcome"], result["diagnostics"].inspect
      assert_equal 7, result.dig("response", "execution", "value")
      negative = host.run(language: "go", source_path: File.join(FIXTURES, "negative/hello.go"))
      assert_equal "unsupported", negative["outcome"]
      return
    end
    result = host.run(language: "go", source_path: File.join(FIXTURES, "negative/hello.go"))
    assert_equal "blocked", result["outcome"]
    assert_equal 5, result["exit_code"]
    assert_equal false, result["success"]
    assert_equal "blocked", adapter.status
    refute_nil adapter.reason
    assert_nil adapter.command
  end

  def test_capabilities_do_not_claim_execution
    capabilities = host.registry.capabilities
    assert_equal S::CAPABILITIES_SCHEMA_VERSION, capabilities["schema_version"]
    go = capabilities["adapters"].find { |adapter| adapter["language"] == "go" }
    assert_equal host.registry.fetch("go").status, go["status"]
    assert(capabilities["notes"].any? { |note| note.include?("not an execution claim") })
    LANGS.each do |language|
      adapter = capabilities["adapters"].find { |candidate| candidate["language"] == language }
      assert_equal "available", adapter["status"] if host.registry.fetch(language).available?
    end
  end

  def test_unknown_language_fails_closed
    result = host.run(language: "cobol", source_path: File.join(FIXTURES, "positive/arith.rb"))
    assert_equal "config_error", result["outcome"]
    assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_UNKNOWN_LANGUAGE"
  end

  def test_request_requires_source_hash
    request = {
      "schema_version" => S::REQUEST_SCHEMA_VERSION,
      "protocol_version" => S::PROTOCOL_VERSION,
      "request_id" => "req-test",
      "language" => "ruby",
      "adapter_id" => "ml50-ruby",
      "source" => { "name" => "x.rb", "text" => "1\n", "byte_size" => 2 },
      "options" => { "stage" => "all", "max_steps" => 100 }
    }
    result = S::Schema.validate_request(request)
    refute result.valid?
    assert_includes result.codes, "E_MISSING_HASH"
  end

  def test_adapter_itself_rejects_cross_language_request
    skip "python toolchain unavailable" unless host.registry.fetch("python").available?

    Dir.mktmpdir("ml50-direct-") do |dir|
      source_path = File.join(FIXTURES, "positive/arith.rb")
      bytes = File.binread(source_path)
      request = {
        "schema_version" => S::REQUEST_SCHEMA_VERSION,
        "protocol_version" => S::PROTOCOL_VERSION,
        "request_id" => "req-misroute",
        "language" => "ruby",
        "adapter_id" => "ml50-python",
        "source" => {
          "name" => "arith.rb",
          "text" => bytes.dup.force_encoding(Encoding::UTF_8),
          "content_sha256" => S::CanonicalJSON.sha256(bytes),
          "byte_size" => bytes.bytesize
        },
        "options" => { "stage" => "all", "max_steps" => 1000 }
      }
      assert S::Schema.validate_request(request).valid?
      request_path = File.join(dir, "request.json")
      response_path = File.join(dir, "response.json")
      File.binwrite(request_path, S::CanonicalJSON.dump(request))
      command = host.registry.fetch("python").command + ["--protocol-version", "1", "--request", request_path, "--response", response_path]
      runner = S::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
      result = runner.run(command, timeout_ms: 20_000, cwd: dir)
      assert_equal 2, result.exit_code, result.stderr
      response = JSON.parse(File.read(response_path))
      assert_equal "rejected", response["status"]
      assert_includes response["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_ADAPTER_MISROUTING"
    end
  end

  def test_cli_run_writes_standalone_evidence_and_uses_common_flags
    Dir.mktmpdir("ml50-cli-") do |dir|
      out = File.join(dir, "result.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, TOOL, "run",
        "--language", "ruby",
        "--source", File.join(FIXTURES, "positive/arith.rb"),
        "--timeout-ms", "20000",
        "--out", out
      )
      assert status.success?, "stdout=#{stdout} stderr=#{stderr}"
      result = JSON.parse(stdout)
      assert_equal "ok", result["outcome"]
      assert_equal 0, result["exit_code"]
      evidence = JSON.parse(File.read(out))
      assert_equal result["response_sha256"], evidence["response_sha256"]
      assert_equal S::SDK_VERSION, evidence["sdk_version"]
      refute_nil evidence.dig("toolchain", "ruby", "version")
      refute_nil evidence.dig("request", "sha256")
    end
  end

  def test_cli_validate_exit_codes
    Dir.mktmpdir("ml50-validate-") do |dir|
      valid = File.join(FIXTURES, "valid/one.json")
      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "validate", "--response", valid)
      assert status.success?

      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "validate", "--response", File.join(FIXTURES, "invalid/unknown_node.json"))
      assert_equal 2, status.exitstatus

      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "validate", "--response", File.join(FIXTURES, "invalid/unknown_version.json"))
      assert_equal 3, status.exitstatus

      truncated = File.join(dir, "truncated.json")
      File.write(truncated, "{\"schema_version\":\"ml50.ir/1\"")
      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "validate", "--response", truncated)
      assert_equal 2, status.exitstatus
    end
  end

  def test_selftest_evidence_records_executed_and_blocked_adapters
    Dir.mktmpdir("ml50-selftest-") do |dir|
      selftest = S::SelfTest.new(root: ROOT, out_dir: dir, timeout_ms: 20_000)
      report = selftest.run
      manifest = report["manifest"]
      summary = manifest["summary"]
      assert_equal true, summary["all_matched"], summary["failed"].inspect
      assert_equal !host.registry.fetch("go").available?, summary["blocked_languages"].include?("go")
      expected_executed = (LANGS + ["go"]).select { |language| host.registry.fetch(language).available? }.sort
      assert_equal expected_executed, summary["executed_languages"]
      %w[ML50-04-SCHEMA ML50-04-FAILCLOSED ML50-04-CLI ML50-04-SANDBOX ML50-04-NEGATIVE ML50-04-DOCS].each do |criterion|
        assert manifest["criteria"].key?(criterion)
      end
      assert_match(/\A[0-9a-f]{7,40}\z/, manifest["base_commit"])
      assert_kind_of Integer, manifest["seed"]

      timeout_case = manifest["cases"].find { |entry| entry["id"] == "negative_timeout" }
      assert_equal "timeout", timeout_case["outcome"]
      assert_equal true, timeout_case["timed_out"]
      assert_equal false, timeout_case["success"]
      assert_equal false, timeout_case["failure"]

      manifest["cases"].each do |entry|
        assert entry.key?("matched"), entry["id"]
        assert entry.key?("criterion_ids"), entry["id"]
        next unless %w[positive negative preflight].include?(entry["kind"])

        refute_nil entry["source_sha256"], entry["id"]
        next if entry["outcome"] == "config_error" && entry["command"].nil?

        refute_nil entry["command"], entry["id"]
        assert_equal 64, entry["request_sha256"].length, entry["id"]
      end
      assert File.file?(File.join(dir, "evidence.json"))
    end
  end

  def test_sandbox_env_disables_dotnet_global_tools_path_mutation
    Dir.mktmpdir do |dir|
      runner = S::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
      env = runner.sandbox_env("DOTNET_CLI_HOME" => dir)
      assert_equal "0", env["DOTNET_ADD_GLOBAL_TOOLS_TO_PATH"]
      assert_equal dir, env["DOTNET_CLI_HOME"]
    end
  end

  def test_registry_registers_rust_and_kotlin_and_distinguishes_unknown
    assert_nil host.registry.fetch("unknown_lang")
    %w[rust kotlin].each do |language|
      adapter = host.registry.fetch(language)
      refute_nil adapter, "#{language} must be a known language"
      assert_instance_of S::Registry::Adapter, adapter
      assert_equal "ml50-#{language}", adapter.adapter_id
      assert_includes %w[available blocked], adapter.status
      assert File.file?(adapter.adapter_path), "#{language} adapter file must exist"
      if adapter.available?
        refute_nil adapter.command
        assert_equal "detection", adapter.origin
        assert_equal language, adapter.runtime["name"]
      else
        assert_equal "blocked", adapter.status
        assert_nil adapter.command
        refute_nil adapter.reason
      end
    end
    capabilities = host.registry.capabilities
    %w[rust kotlin].each do |language|
      entry = capabilities["adapters"].find { |candidate| candidate["language"] == language }
      refute_nil entry
      assert_equal host.registry.fetch(language).status, entry["status"]
    end
  end

  def test_missing_toolchain_override_blocks_known_language_but_unknown_is_nil
    missing_rustc = File.join(Dir.tmpdir, "ml50-missing-rustc-#{Process.pid}")
    missing_kotlinc = File.join(Dir.tmpdir, "ml50-missing-kotlinc-#{Process.pid}")
    with_env("ML50_RUSTC" => missing_rustc, "ML50_KOTLINC" => missing_kotlinc) do
      registry = S::Registry.new(root: ROOT)
      assert_nil registry.fetch("unknown_lang")
      %w[rust kotlin].each do |language|
        adapter = registry.fetch(language)
        refute_nil adapter
        assert_equal "blocked", adapter.status, "#{language} should be blocked"
        assert_equal false, adapter.available?
        assert_nil adapter.command
        refute_nil adapter.reason
        assert_match(/no usable|env:/, adapter.reason)
        refute_match(/adapter file is missing/, adapter.reason)
      end
      result = S::Host.new(root: ROOT, registry: registry).run(
        language: "kotlin", source_path: File.join(FIXTURES, "positive/arith.kt"), timeout_ms: 20_000
      )
      assert_equal "blocked", result["outcome"]
      assert_equal 5, result["exit_code"]
      assert_equal false, result["success"]
      assert_equal false, result["failure"]
      assert_nil result["response"]
      refute result.key?("process")
    end
  end

  def test_public_cli_branch_and_constant_mutations_for_ruby_python_rust
    %w[ruby python rust].each do |language|
      adapter = host.registry.fetch(language)
      refute_nil adapter
      assert_equal "available", adapter.status, "#{language} toolchain is required for GAP.89.2: #{adapter.reason}"
      assert_language_variation(language)
    end
  end

  def test_public_cli_kotlin_executes_when_kotlinc_available_or_reports_blocked
    adapter = host.registry.fetch("kotlin")
    refute_nil adapter
    if adapter.available?
      assert_language_variation("kotlin")
    else
      assert_equal "blocked", adapter.status
      assert_nil adapter.command
      result = host.run(
        language: "kotlin", source_path: File.join(FIXTURES, "positive/arith.kt"), timeout_ms: 20_000
      )
      assert_equal "blocked", result["outcome"]
      assert_equal 5, result["exit_code"]
      assert_equal false, result["success"]
      assert_equal false, result["failure"]
      assert_nil result["response"]
      refute result.key?("process")
    end
  end

  def test_type_mismatch_is_rejected_by_real_adapters
    {
      "ruby" => "negative/type_error.rb",
      "python" => "negative/type_error.py",
      "rust" => "negative/type_error.rs",
      "kotlin" => "negative/type_error.kt"
    }.each do |language, relative|
      adapter = host.registry.fetch(language)
      next if language == "kotlin" && !adapter.available?

      assert_equal "available", adapter.status, "#{language} unavailable: #{adapter.reason}"
      result = host.run(language: language, source_path: File.join(FIXTURES, relative), timeout_ms: 120_000)
      assert_equal "rejected", result["outcome"], "#{language}: #{result['diagnostics'].inspect}"
      assert_equal 2, result["exit_code"]
      assert_equal false, result["success"]
      assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, "E_TYPE_MISMATCH", language
      assert_nil result.dig("response", "program")
    end
  end

  def test_unresolved_symbol_is_rejected_by_real_adapters
    {
      "ruby" => ["negative/unresolved.rb", "E_UNDEFINED_SYMBOL"],
      "python" => ["negative/unresolved.py", "E_UNDEFINED_SYMBOL"],
      "rust" => ["negative/unresolved.rs", "E_UNRESOLVED_SYMBOL"],
      "kotlin" => ["negative/unresolved.kt", "E_UNRESOLVED_SYMBOL"]
    }.each do |language, (relative, expected_code)|
      adapter = host.registry.fetch(language)
      next if language == "kotlin" && !adapter.available?

      assert_equal "available", adapter.status, "#{language} unavailable: #{adapter.reason}"
      result = host.run(language: language, source_path: File.join(FIXTURES, relative), timeout_ms: 120_000)
      assert_equal "rejected", result["outcome"], "#{language}: #{result['diagnostics'].inspect}"
      assert_equal 2, result["exit_code"]
      assert_equal false, result["success"]
      assert_includes result["diagnostics"].map { |diagnostic| diagnostic["code"] }, expected_code, language
      assert_nil result.dig("response", "program")
    end
  end

  def test_wrong_profile_is_rejected
    fields = {
      language: "ruby",
      source_span: { "start_line" => 1, "end_line" => 1 },
      types: {},
      symbol_resolution: {},
      ir: { "kind" => "lit", "value" => 1 }
    }
    packet = ML50::AdapterSDK.build_ir_packet(**fields, profile_id: "ruby_4")
    assert_equal true, ML50::AdapterSDK.validate_ir_packet!(packet, expected_profile_id: "ruby_4")
    assert_raises(ML50::AdapterSDK::ProfileMismatch) do
      ML50::AdapterSDK.build_ir_packet(**fields, profile_id: "python_3_12")
    end
    assert_raises(ML50::AdapterSDK::ProfileMismatch) do
      ML50::AdapterSDK.validate_ir_packet!(packet, expected_profile_id: "python_3_12")
    end
    assert_raises(ML50::AdapterSDK::ProfileMismatch) do
      ML50::AdapterSDK.build_ir_packet(**fields, profile_id: "unknown_profile")
    end
  end

  def test_external_temp_consumer_uses_only_sdk_without_reverse_dependencies
    Dir.mktmpdir("ml50-external-consumer-") do |dir|
      FileUtils.mkdir_p(File.join(dir, "lib/ml50"))
      FileUtils.cp(File.join(ROOT, "lib/ml50/sdk.rb"), File.join(dir, "lib/ml50/sdk.rb"))
      FileUtils.cp_r(File.join(ROOT, "lib/ml50/sdk"), File.join(dir, "lib/ml50/sdk"))
      FileUtils.mkdir_p(File.join(dir, "adapters/ml50"))
      %w[ruby python typescript go rust kotlin].each do |language|
        FileUtils.cp_r(File.join(ROOT, "adapters/ml50", language), File.join(dir, "adapters/ml50", language))
      end
      FileUtils.mkdir_p(File.join(dir, "tools"))
      FileUtils.cp(File.join(ROOT, "tools/ml50_adapter_sdk.rb"), File.join(dir, "tools/ml50_adapter_sdk.rb"))
      FileUtils.mkdir_p(File.join(dir, "test/fixtures/ml50/positive"))
      %w[arith.rb arith.py arith.ts arith.go arith.rs arith.kt branch.rb branch.py branch.rs branch.kt].each do |name|
        source = File.join(ROOT, "test/fixtures/ml50/positive", name)
        FileUtils.cp(source, File.join(dir, "test/fixtures/ml50/positive", name)) if File.file?(source)
      end

      sdk_files = [File.join(dir, "lib/ml50/sdk.rb")] + Dir.glob(File.join(dir, "lib/ml50/sdk/*.rb"))
      allowed_requires = %w[digest fileutils json open3 optparse rbconfig time tmpdir]
      sdk_files.each do |path|
        contents = File.read(path)
        refute_match(/rails_formal|rails_example|\bRails\b|openai|gemini|github|octokit|\bLLM\b/i, contents,
                     "unexpected reverse dependency text in #{File.basename(path)}")
        contents.scan(/^\s*require\s+["']([^"']+)["']/).flatten.each do |requirement|
          next if requirement.start_with?(".")
          next if requirement == "fileutils" && File.basename(path) == "evidence.rb"

          assert_includes allowed_requires, requirement,
                          "#{File.basename(path)} requires non-SDK/stdlib #{requirement}"
        end
      end

      consumer = File.join(dir, "consumer.rb")
      File.write(consumer, <<~RUBY)
        require_relative "lib/ml50/sdk"
        require "json"
        root = File.expand_path(__dir__)
        host = ML50::SDK::Host.new(root: root)
        source = File.join(root, "test/fixtures/ml50/positive/arith.rb")
        result = host.run(language: "ruby", source_path: source, timeout_ms: 20_000)
        forbidden = $LOADED_FEATURES.grep(/rails_formal|rails_example|openai|gemini|github|octokit|llm/i)
        sdk_features = $LOADED_FEATURES.grep(/ml50.*sdk/)
        abort "loaded forbidden dependency: \#{forbidden.inspect}" unless forbidden.empty?
        abort "SDK feature escaped temp root: \#{sdk_features.inspect}" unless sdk_features.all? { |feature| File.expand_path(feature).start_with?(root) }
        puts JSON.generate({
          "outcome" => result["outcome"],
          "value" => result.dig("response", "execution", "value"),
          "root" => root,
          "sdk_features" => sdk_features.length,
          "forbidden" => forbidden
        })
      RUBY
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, consumer, chdir: dir)
      assert status.success?, "consumer failed: stdout=#{stdout} stderr=#{stderr}"
      result = JSON.parse(stdout)
      assert_equal "ok", result["outcome"]
      assert_equal 7, result["value"]
      refute_equal File.expand_path(ROOT), File.expand_path(result["root"])
      assert_operator result["sdk_features"], :>, 0
      assert_empty result["forbidden"]

      caps_out, caps_err, caps_status = Open3.capture3(
        RbConfig.ruby, File.join(dir, "tools/ml50_adapter_sdk.rb"), "capabilities", chdir: dir
      )
      assert caps_status.success?, caps_err
      capabilities = JSON.parse(caps_out)
      assert_equal S::CAPABILITIES_SCHEMA_VERSION, capabilities["schema_version"]
      %w[rust kotlin].each do |language|
        refute_nil capabilities["adapters"].find { |adapter| adapter["language"] == language }
      end
    end
  end

  private

  def with_env(changes)
    previous = {}
    changes.each do |key, value|
      previous[key] = ENV[key]
      value.nil? ? ENV.delete(key) : ENV[key] = value
    end
    yield
  ensure
    previous.each do |key, value|
      value.nil? ? ENV.delete(key) : ENV[key] = value
    end
  end

  def cli_run(language, path, timeout_ms: 120_000)
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, TOOL, "run",
      "--language", language,
      "--source", path,
      "--stage", "all",
      "--timeout-ms", timeout_ms.to_s
    )
    result = JSON.parse(stdout)
    assert_equal result["exit_code"], status.exitstatus,
                 "#{language} CLI exit mismatch: stdout=#{stdout} stderr=#{stderr}"
    result
  end

  def assert_valid_nodes(language, parsed)
    validation = S::Schema.validate_response(parsed)
    assert validation.valid?, "#{language} response invalid: #{validation.errors.inspect}"
    nodes = parsed.dig("program", "nodes")
    refute_empty nodes
    nodes.each do |node|
      assert node.key?("span"), "#{language} #{node['id']} missing span"
      assert node.key?("type"), "#{language} #{node['id']} missing type"
      assert node.key?("symbol"), "#{language} #{node['id']} missing symbol"
      assert_equal S::NodeHash.digest(node), node["content_hash"], "#{language} #{node['id']} hash mismatch"
      assert_equal parsed.dig("source", "content_sha256"), node.dig("span", "source_sha256")
    end
  end

  def actual_digest(language, parsed)
    case language
    when "rust"
      mir = parsed.dig("artifacts", "mir")
      refute_nil mir
      assert_equal Digest::SHA256.hexdigest(mir.fetch("text").b), mir["sha256"]
      mir["sha256"]
    when "kotlin"
      classes = parsed.dig("artifacts", "classes")
      refute_nil classes
      files = classes.fetch("files")
      refute_empty files
      files.each { |entry| assert_match(/\A[0-9a-f]{64}\z/, entry.fetch("sha256")) }
      expected = Digest::SHA256.hexdigest(files.map { |entry| "#{entry['name']}:#{entry['sha256']}" }.join("\n"))
      assert_equal expected, classes["sha256"]
      classes["sha256"]
    else
      parsed.dig("artifacts", "emitted", "sha256")
    end
  end

  def source_slice(source, span)
    source.byteslice(span.fetch("start_byte")...span.fetch("end_byte")).to_s.force_encoding(Encoding::UTF_8)
  end

  def assert_language_variation(language)
    arith = File.join(FIXTURES, positive_path(language))
    branch = File.join(FIXTURES, branch_path(language))
    base = cli_run(language, arith)
    assert_equal "ok", base["outcome"], "#{language}: #{base['diagnostics'].inspect}"
    assert_equal 0, base["exit_code"]
    assert_equal true, base["success"]
    base_response = base.fetch("response")
    assert_equal 7, base_response.dig("execution", "value")
    assert_equal "integer", base_response.dig("execution", "value_kind")
    assert_equal "t_integer", base_response.dig("program", "result_type")
    assert_valid_nodes(language, base_response)
    assert_equal %w[x y z], base_response.dig("program", "symbols").map { |symbol| symbol["name"] }.sort
    base_hashes = base_response.dig("program", "nodes").map { |node| node["content_hash"] }
    base_emitted_sha = base_response.dig("artifacts", "emitted", "sha256")
    refute_nil base_emitted_sha
    assert_equal Digest::SHA256.hexdigest(base_response.dig("artifacts", "emitted", "text").b), base_emitted_sha
    base_actual_digest = actual_digest(language, base_response)
    refute_nil base_actual_digest

    Dir.mktmpdir("ml50-gap89-#{language}-") do |dir|
      source = File.read(arith)
      mutated = source.sub(/\b2\b/, "5")
      refute_equal source, mutated
      constant_path = File.join(dir, File.basename(arith))
      File.binwrite(constant_path, mutated)
      constant_result = cli_run(language, constant_path)
      assert_equal "ok", constant_result["outcome"], "#{language} constant: #{constant_result['diagnostics'].inspect}"
      constant_response = constant_result.fetch("response")
      assert_equal 16, constant_response.dig("execution", "value")
      assert_equal "t_integer", constant_response.dig("program", "result_type")
      assert_valid_nodes(language, constant_response)
      literal_five = constant_response.dig("program", "nodes").find { |node| node["kind"] == "literal" && node["value"] == 5 }
      refute_nil literal_five
      assert_equal "5", source_slice(mutated, literal_five.fetch("span"))
      refute_equal base["response_sha256"], constant_result["response_sha256"]
      refute_equal base_hashes, constant_response.dig("program", "nodes").map { |node| node["content_hash"] }
      constant_values = constant_response.dig("program", "lowered", "instructions")
                                         .select { |instruction| instruction["op"] == "const" }
                                         .map { |instruction| instruction["value"] }
      assert_includes constant_values, 5
      refute_includes constant_values, 2
      emitted = constant_response.dig("artifacts", "emitted")
      assert_equal Digest::SHA256.hexdigest(emitted.fetch("text").b), emitted["sha256"]
      refute_equal base_emitted_sha, emitted["sha256"]
      constant_actual_digest = actual_digest(language, constant_response)
      refute_nil constant_actual_digest
      refute_equal base_actual_digest, constant_actual_digest,
                   "#{language} real compiler artifact digest must change with the constant"

      renamed = source.gsub(/\bx\b/, "total")
      refute_equal source, renamed
      rename_path = File.join(dir, "rename_#{File.basename(arith)}")
      File.binwrite(rename_path, renamed)
      rename_result = cli_run(language, rename_path)
      assert_equal "ok", rename_result["outcome"], "#{language} rename: #{rename_result['diagnostics'].inspect}"
      rename_response = rename_result.fetch("response")
      assert_equal 7, rename_response.dig("execution", "value")
      assert_valid_nodes(language, rename_response)
      rename_symbols = rename_response.dig("program", "symbols").map { |symbol| symbol["name"] }
      assert_includes rename_symbols, "total"
      refute_includes rename_symbols, "x"
      base_literal = base_response.dig("program", "nodes").find { |node| node["kind"] == "literal" && node["value"] == 2 }
      rename_literal = rename_response.dig("program", "nodes").find { |node| node["kind"] == "literal" && node["value"] == 2 }
      assert_operator rename_literal.dig("span", "start_byte"), :>, base_literal.dig("span", "start_byte")
      assert_equal "2", source_slice(renamed, rename_literal.fetch("span"))
      refute_equal base["response_sha256"], rename_result["response_sha256"]
      refute_equal base_emitted_sha, rename_response.dig("artifacts", "emitted", "sha256")
    end

    branch_base = cli_run(language, branch)
    assert_equal "ok", branch_base["outcome"], "#{language} branch: #{branch_base['diagnostics'].inspect}"
    branch_response = branch_base.fetch("response")
    assert_equal true, branch_response.dig("execution", "value")
    assert_equal "boolean", branch_response.dig("execution", "value_kind")
    assert_equal "t_boolean", branch_response.dig("program", "result_type")
    assert_valid_nodes(language, branch_response)
    binary = branch_response.dig("program", "nodes").find { |node| node["kind"] == "binary" }
    assert_equal "<", binary["operator"]
    assert_equal "t_boolean", binary.dig("type", "id")
    branch_text = File.read(branch)
    assert_includes source_slice(branch_text, binary.fetch("span")), "<"
    assert_equal "<", branch_response.dig("program", "lowered", "instructions").find { |instruction| instruction["op"] == "binary" }["operator"]
    branch_actual_digest = actual_digest(language, branch_response)
    refute_nil branch_actual_digest

    Dir.mktmpdir("ml50-gap89-branch-#{language}-") do |dir|
      mutated = branch_text.sub("<", ">")
      refute_equal branch_text, mutated
      branch_file = File.join(dir, File.basename(branch))
      File.binwrite(branch_file, mutated)
      flipped = cli_run(language, branch_file)
      assert_equal "ok", flipped["outcome"], "#{language} branch flip: #{flipped['diagnostics'].inspect}"
      flipped_response = flipped.fetch("response")
      assert_equal false, flipped_response.dig("execution", "value")
      assert_equal "t_boolean", flipped_response.dig("program", "result_type")
      assert_valid_nodes(language, flipped_response)
      flipped_binary = flipped_response.dig("program", "nodes").find { |node| node["kind"] == "binary" }
      assert_equal ">", flipped_binary["operator"]
      assert_includes source_slice(mutated, flipped_binary.fetch("span")), ">"
      refute_equal binary["content_hash"], flipped_binary["content_hash"]
      assert_equal ">", flipped_response.dig("program", "lowered", "instructions").find { |instruction| instruction["op"] == "binary" }["operator"]
      refute_equal branch_base["response_sha256"], flipped["response_sha256"]
      refute_equal branch_response.dig("artifacts", "emitted", "sha256"), flipped_response.dig("artifacts", "emitted", "sha256")
      flipped_actual_digest = actual_digest(language, flipped_response)
      refute_nil flipped_actual_digest
      refute_equal branch_actual_digest, flipped_actual_digest,
                   "#{language} real compiler artifact digest must change with the branch operator"
    end
  end

  def host_with_fake(mode)
    fake = File.join(FIXTURES, "fake_adapter.rb")
    registry = S::Registry.new(
      root: ROOT,
      toolchain: host.registry.toolchain,
      overrides: { "ruby" => [RbConfig.ruby, "-W0", fake, mode] }
    )
    S::Host.new(root: ROOT, registry: registry)
  end
end
