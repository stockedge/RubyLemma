# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/sdk"

# This suite requires Go. A missing compiler must fail the Go CI gate.
class ML50GoTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test/fixtures/ml50/positive/arith.go")

  def setup
    @host = ML50::SDK::Host.new(root: ROOT)
    adapter = @host.registry.fetch("go")
    assert_equal "available", adapter.status, adapter.reason
    assert_equal "detection", adapter.origin
    @go = adapter.command.first
  end

  def adapt(path, stage = "all", expected = "ok")
    result = @host.run(language: "go", source_path: path, stage: stage, timeout_ms: 120_000)
    assert_equal expected, result["outcome"], result["diagnostics"].inspect
    assert_equal 0, result.dig("build", "exit_code")
    result.fetch("response")
  end

  def test_stages
    ML50::SDK::STAGES.each do |stage|
      response = adapt(FIXTURE, stage)
      assert_equal stage, response["stage"]
      assert_equal %w[lower emit execute all].include?(stage), response["program"].key?("lowered")
      assert_equal %w[emit all].include?(stage), response["artifacts"].key?("emitted")
      assert_equal %w[execute all].include?(stage), response.key?("execution")
    end
  end

  def test_native_and_emitted_results
    # Only these fixed test inputs and the corresponding emitted code are compiled.
    { File.read(FIXTURE) => 7,
      "package fixture\nfunc Eval() int64 { var x int64 = 9223372036854775807; return x + 1 }" => -(2**63),
      "package fixture\nfunc Eval() int64 { var 数 int64 = 5; return (数 - 8) * 2 }" => -6 }.each do |source, expected|
      Dir.mktmpdir do |dir|
        path = File.join(dir, "value.go")
        File.write(path, source)
        result = adapt(path)
        assert_equal expected, result.dig("execution", "value")
        File.write(File.join(dir, "value_test.go"), <<~GO)
          package fixture
          import "testing"
          func TestValue(t *testing.T) {
            if Eval() != #{expected} { t.Fatal(Eval()) }
          }
        GO
        [source, result.dig("artifacts", "emitted", "text")].each do |text|
          File.write(path, text)
          out, status = Open3.capture2e({ "GOPROXY" => "off", "GOWORK" => "off", "GOTOOLCHAIN" => "local" },
                                       @go, "test", "-count=1", "value.go", "value_test.go", chdir: dir)
          assert status.success?, out
        end
        assert_equal expected, adapt(path).dig("execution", "value")
      end
    end
  end

  def test_negative_cases
    { "return" => "E_TYPE_ERROR", "return x" => "E_TYPE_ERROR", "return 3 / 2" => "E_UNSUPPORTED_SYNTAX",
      "return (" => "E_PARSE_ERROR", "return 9223372036854775808" => "E_TYPE_ERROR" }.each do |body, code|
      Dir.mktmpdir do |dir|
        path = File.join(dir, "invalid.go")
        File.write(path, "package fixture\nfunc Eval() int64 { #{body} }")
        response = adapt(path, "all", code == "E_UNSUPPORTED_SYNTAX" ? "unsupported" : "rejected")
        assert_equal code, response.dig("diagnostics", 0, "code")
        refute response.key?("execution")
      end
    end
    timed = @host.run(language: "go", source_path: FIXTURE, timeout_ms: 1)
    assert_equal "timeout", timed["outcome"]
    assert_equal 124, timed["exit_code"]
    refute timed["success"]
  end
end
