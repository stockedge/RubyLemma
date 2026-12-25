# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/assurance_gate_matrix"

class GGateExecutionBindingTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  MATRIX = AssuranceGateMatrix

  def test_paths_and_current_versions_cannot_fill_historical_gaps
    record = { "toolchain" => { "ruby" => "3.4.13" },
               "tool_versions" => { "kani" => " ", "cbmc" => nil },
               "environment" => { "Z3_BIN" => "z3", "QUINT_BIN" => "quint", "QUINT_CLI_WSL" => "quint" } }
    assert_equal({ "ruby" => "3.4.13" }, MATRIX.recorded_tool_versions(record))
  end

  def test_execution_must_be_the_exact_ledger_projection
    dir = File.join(ROOT, "rails_formal/assurance")
    entry = JSON.parse(File.read(File.join(dir, "resolution.json"))).fetch("issues").fetch("21")
    contract = JSON.parse(File.read(File.join(dir, "criterion_contracts.json"))).fetch("criteria").fetch("21.C1")
    source = entry.fetch("evidence").find { |item| item["id"] == "E21-1" }
    row = MATRIX.evidence_row(source, root: ROOT)
    verify = ->(evidence) { MATRIX.verify_evidence!({ "number" => 21 }, "21.C1", evidence, contract, entry, root: ROOT) }
    assert verify.call(row)
    execution = row.fetch("execution")
    changes = {
      "path" => "../other.json", "sha256" => "0" * 64, "exit_code" => "0",
      "tool_versions" => execution["tool_versions"].merge("kani" => "invented"),
      "structured_result" => {}, "stdout_sha256" => "1" * 64, "dependencies_sha256" => "2" * 64
    }
    changes.each do |field, value|
      error = assert_raises(RuntimeError) { verify.call(row.merge("execution" => execution.merge(field => value))) }
      assert_match(/differs from (ledger|artifact)/, error.message)
    end
  end
end
