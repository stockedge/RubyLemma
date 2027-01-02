# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "fileutils"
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

  def test_only_matching_probes_can_supply_external_tool_versions
    declared = %w[kani cbmc z3 quint quint_wsl].to_h { |name| [name, "1.2.3"] }
    record = { "tool_versions" => declared }
    assert_empty MATRIX.recorded_tool_versions(record)
    record["probed_tool_versions"] = declared.transform_values { "2.3.4" }
    assert_empty MATRIX.recorded_tool_versions(record)
    record["probed_tool_versions"] = declared.dup
    assert_equal declared, MATRIX.recorded_tool_versions(record)
    declared["kani"] = record["probed_tool_versions"]["kani"] = "invented"
    refute MATRIX.recorded_tool_versions(record).key?("kani")
  end

  def test_execution_must_be_the_exact_ledger_projection
    dir = File.join(ROOT, "rails_formal/assurance")
    entry = JSON.parse(File.read(File.join(dir, "resolution.json"))).fetch("issues").fetch("21")
    contract = JSON.parse(File.read(File.join(dir, "criterion_contracts.json"))).fetch("criteria").fetch("21.C1")
    source = entry.fetch("evidence").find { |item| item["id"] == "E21-1" }
    # Exercise the historical ledger against its own bytes, then change the run.
    path = source.fetch("execution").fetch("path")
    bytes, err, status = Open3.capture3("git", "show", "ace67e6f73f80f89caa5959f5ac55b923db31173:#{path}",
                                      chdir: ROOT, binmode: true)
    assert status.success?, err
    assert_equal source.dig("execution", "sha256"), Digest::SHA256.hexdigest(bytes)
    Dir.mktmpdir do |root|
      artifact = File.join(root, path)
      FileUtils.mkdir_p(File.dirname(artifact))
      File.binwrite(artifact, bytes)
      row = MATRIX.evidence_row(source, root: root)
      verify = ->(evidence) { MATRIX.verify_evidence!({ "number" => 21 }, "21.C1", evidence, contract, entry, root: root) }
      assert verify.call(row)
      expected = contract.fetch("expected_executions").fetch(0)
      unpinned = contract.merge("expected_executions" => [expected.slice("input", "command")])
      assert MATRIX.verify_evidence!({ "number" => 21 }, "21.C1", row, unpinned, entry, root: root)
      { "kind" => "proof", "artifact_path" => "rails_formal/assurance/runs/clean/dependency_registry.json",
        "artifact_sha256" => "0" * 64 }.each do |field, value|
        changed = contract.merge("expected_executions" => [expected.merge(field => value)])
        error = assert_raises(RuntimeError) do
          MATRIX.verify_evidence!({ "number" => 21 }, "21.C1", row, changed, entry, root: root)
        end
        assert_match(/contract #{field} mismatch/, error.message)
      end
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
      File.binwrite(artifact, bytes + " ")
      error = assert_raises(RuntimeError) { verify.call(row) }
      assert_match(/artifact digest is stale/, error.message)
    end
  end
end
